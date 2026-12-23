// Runs a program from RAM until it writes to tohost: 1 is a pass, anything else is a failure
module program_tb;
bit clk, sysrst_n = 1, rst_n, ndmreset;
assign rst_n = !ndmreset & sysrst_n;
logic tdo, tdo_en;
bit tclk, tdi, tms, trst = 1;
wire [7:0] gpio;

soc soc(.*);
initial forever #5 clk = !clk;

string hex;
logic [31:0] tohost, result = 0;
initial begin
    void'($value$plusargs("hex=%s", hex));
    void'($value$plusargs("tohost=%h", tohost));
    $readmemh(hex, soc.mem0.wrapped_mem.mem);
    soc.rom0.wrapped_mem.mem[0] = 32'hF00002B7; // lui t0, 0xF0000
    soc.rom0.wrapped_mem.mem[1] = 32'h00028067; // jr t0
    trst = 0; sysrst_n = 0;
    #11 trst = 1; sysrst_n = 1;

    for (int i = 0; i < 100000 && result == 0; i++) begin
        @(posedge clk);
        result = soc.mem0.wrapped_mem.mem[tohost[13:2]];
    end
    case(result)
        0: $display("HANG pc=%08x", soc.core0.ibus.addr);
        1: $display("PASS");
        default: $display("FAIL test %0d", result >> 1);
    endcase
    $finish;
end
endmodule
