// The FPGA top level with its clock divider, driven only through the board pins.
// The debugger side is checked against what OpenOCD would see over JTAG
module board_tb;
bit sysclk, sysrst_n = 1, tclk, tdi, tms, trst = 1;
wire tdo;
wire [7:0] gpio;
initial forever #18 sysclk = !sysclk; // 27MHz

top board(.sysclk, .sysrst_n, .gpio, .tdi, .tms, .tclk, .trst, .tdo_tristate(tdo));

int errors = 0;
task check(input string what, input logic [31:0] got, want);
    if (got !== want) begin errors++; $display("FAIL %s: got %08x, want %08x", what, got, want); end
endtask

// ------------ JTAG, 1MHz. tdi and tms change on the falling edge, tdo is read on the rising one
task tick(input bit m, i, output bit o);
    tms = m; tdi = i; #500 o = tdo; tclk = 1; #500 tclk = 0;
endtask

task shift(input bit is_ir, input int n, input logic [63:0] in, output logic [63:0] out);
    bit o;
    out = 0;
    tick(1, 0, o); if (is_ir) tick(1, 0, o);
    tick(0, 0, o); tick(0, 0, o);
    for (int k = 0; k < n; k++) begin tick(k == n-1, in[k], o); out[k] = o; end
    tick(1, 0, o); tick(0, 0, o);
    repeat (7) tick(0, 0, o); // what dtmcs.idle asks for
endtask

logic [63:0] x;
task dmi(input logic [1:0] op, input logic [6:0] a, input logic [31:0] d);
    shift(0, 41, {a, d, op}, x);
endtask
task write(input logic [6:0] a, input logic [31:0] d); dmi(2, a, d); endtask
task read(input logic [6:0] a, output logic [31:0] d);
    dmi(1, a, 0); dmi(0, 0, 0); d = x[33:2];
    check("DMI status", x[1:0], 0);
endtask

logic [31:0] r;
task halt();
    write(7'h10, 32'h80000001);
    read(7'h11, r); check("halted", r[9:8], 3);
    write(7'h10, 32'h00000001);
endtask
task resume(); write(7'h10, 32'h40000001); read(7'h11, r); check("resumeack", r[17:16], 3); endtask
task reg_write(input logic [15:0] n, input logic [31:0] d); write(7'h04, d); write(7'h17, 32'h00230000 | n); endtask
task reg_read(input logic [15:0] n, output logic [31:0] d); write(7'h17, 32'h00220000 | n); read(7'h04, d); endtask
task cmderr(input string what, input logic [2:0] want);
    read(7'h16, r); check(what, r[10:8], want); write(7'h16, 32'h700);
endtask
task sberror(input string what, input logic [2:0] want);
    read(7'h38, r); check(what, r[14:12], want); check("no sbbusyerror", r[22], 0); write(7'h38, r | 32'h7000);
endtask
task mem_write(input logic [2:0] size, input logic [31:0] a, d);
    write(7'h38, {12'b0, size, 17'b0}); write(7'h39, a); write(7'h3C, d);
endtask
task mem_read(input logic [2:0] size, input logic [31:0] a, output logic [31:0] d);
    write(7'h38, {11'b0, 1'b1, size, 17'b0}); write(7'h39, a); read(7'h3C, d);
endtask

initial begin
    // 20000000: addi x5,x5,1 / addi x6,x0,7 / jal x0,-8     counts forever
    for (int i = 0; i < 1024; i++) board.soc.rom0.wrapped_mem.mem[i] = 0;
    board.soc.rom0.wrapped_mem.mem[0] = 32'h00128293;
    board.soc.rom0.wrapped_mem.mem[1] = 32'h00700313;
    board.soc.rom0.wrapped_mem.mem[2] = 32'hff9ff06f;
    #100 sysrst_n = 0; trst = 0; // not at time 0, there would be no falling edge to see
    #1000 sysrst_n = 1; trst = 1;
    begin bit o; repeat (6) tick(1, 0, o); tick(0, 0, o); end

    shift(0, 32, 0, x); check("IDCODE", x[31:0], 32'h1BEEF001);
    shift(1, 6, 6'h3F, x); shift(0, 8, 8'hA5, x); check("BYPASS is one bit of delay", x[7:0], 8'h4A);
    shift(1, 6, 6'h2A, x); shift(0, 8, 8'hA5, x); check("unknown instruction bypasses", x[7:0], 8'h4A);
    shift(1, 6, 6'h10, x); shift(0, 32, 0, x); check("dtmcs", x[31:0], 32'h00007071);
    shift(1, 6, 6'h11, x);

    write(7'h10, 1);
    read(7'h11, r); check("running", r[11:10], 3);
    halt();

    // registers
    reg_write(16'h1005, 32'hCAFE0005); reg_read(16'h1005, r); check("x5", r, 32'hCAFE0005);
    reg_read(16'h1000, r); check("x0", r, 0);
    reg_read(16'h0301, r); check("misa", r, 32'h40000100);
    cmderr("registers that exist", 0);
    reg_read(16'h1020, r); cmderr("f0 does not exist", 3);
    reg_read(16'h0180, r); cmderr("satp does not exist", 3);
    write(7'h17, 32'h00320301); cmderr("64-bit register access", 2);

    // single step from the start: every step runs one instruction, a jump is followed
    reg_write(16'h07b1, 32'h20000000); reg_write(16'h1005, 10);
    reg_read(16'h07b0, r); reg_write(16'h07b0, r | 4);
    for (int i = 1; i <= 6; i++) begin
        resume();
        reg_read(16'h07b1, r); check("dpc after step", r, 32'h20000000 + 4*(i % 3));
    end
    reg_read(16'h1005, r); check("x5 after two loops", r, 12);
    reg_read(16'h07b0, r); check("dcsr.cause step", r[8:6], 4);
    reg_write(16'h07b0, r & ~4);

    // system bus
    mem_write(2, 32'hF0000100, 32'h11223344);
    mem_write(0, 32'hF0000101, 32'hAA); mem_write(1, 32'hF0000102, 32'hBEEF);
    mem_read(2, 32'hF0000100, r); check("byte and halfword writes", r, 32'hBEEFAA44);
    mem_read(0, 32'hF0000103, r); check("byte read", r, 32'hBE);
    sberror("good accesses", 0);
    mem_read(2, 32'hF0000102, r); sberror("alignment", 3);
    mem_read(3, 32'hF0000100, r); sberror("size", 4);
    mem_read(2, 32'h50000000, r); sberror("unmapped", 2);
    mem_read(2, 32'hF0004000, r); sberror("end of RAM", 2);
    // autoincrement goes up by the size of the access, also on GPIO that answers at once
    write(7'h38, {12'b0, 3'd1, 1'b1, 16'b0}); write(7'h39, 32'hF0000200);
    write(7'h3C, 1); write(7'h3C, 2); write(7'h3C, 3);
    read(7'h39, r); check("sbaddress0 after 3 halfwords", r, 32'hF0000206);
    mem_read(2, 32'hF0000200, r); check("block of halfwords", r, 32'h00020001);
    write(7'h38, {12'b0, 3'd2, 1'b1, 16'b0}); write(7'h39, 32'h3000000C); write(7'h3C, 8'h5A);
    read(7'h39, r); check("autoincrement on GPIO", r, 32'h30000010);
    mem_write(2, 32'h30000008, 8'hFF); mem_read(2, 32'h30000000, r); check("GPIO pins", r, 8'h5A);
    // setting an address must not write anything
    mem_write(2, 32'hE2004000, 32'h12345678); write(7'h3C, 32'h0); write(7'h39, 32'hE2004004);
    mem_read(2, 32'hE2004004, r);
    check("mtimecmp high untouched", r, 32'hFFFFFFFF);

    // memory access while the core runs
    resume(); mem_write(2, 32'hF0000300, 32'h600DF00D); mem_read(2, 32'hF0000300, r);
    check("memory while running", r, 32'h600DF00D);
    read(7'h11, r); check("still running", r[11:10], 3);

    // ndmreset: the core restarts and the debug module stays alive to release it
    write(7'h10, 32'h00000003); read(7'h10, r); check("dmcontrol in ndmreset", r, 3);
    read(7'h11, r); check("not running in reset", r[11:8], 0);
    write(7'h10, 32'h80000001); // release and catch it at the first instruction
    read(7'h11, r); check("halted out of reset", r[9:8], 3); check("havereset", r[19:18], 3);
    write(7'h10, 32'h10000001); read(7'h11, r); check("ackhavereset", r[19:18], 0);
    reg_read(16'h07b1, r); check("dpc out of reset", r, 32'h20000000);
    resume(); read(7'h11, r); check("runs again", r[11:10], 3);

    if (errors == 0) $display("PASS"); else $display("FAILED %0d checks", errors);
    $finish;
end
initial #200ms begin $display("HANG"); $finish; end
endmodule
