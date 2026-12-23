module top;

import jtag::*;

// simulation clock period and timeout
localparam PERIOD = 5;
localparam JTAG_PERIOD = PERIOD * 3.375; // simulates 1MHz to 18MHz for example
localparam TIMEOUT = 60000;

// master clk and master rst_n
bit clk, sysrst_n,rst_n, ndmreset;
assign rst_n = !ndmreset & sysrst_n;
// Debugging
bit tdo, tdo_en, tclk, tdi, tms, trst, tclk_en, tclk_gen;

logic [33+7:0] drscan = 0;
logic [33:2] drscan_word;

always_comb drscan_word = drscan[33:2];

wire [7:0] gpio;
always tclk = tclk_en ? tclk_gen : 0;
initial #2 forever #JTAG_PERIOD tclk_gen = ~tclk_gen;

soc soc(.*); // The SoC

// assertions and coverage
// Every access gets an answer. Unmapped addresses answer with berror, so waiting this long is always a bug
int dbus_wait = 0, ibus_wait = 0;
always @(posedge clk) begin
    dbus_wait <= (rst_n && soc.dbus_if_core0.breq && !soc.dbus_if_core0.bdone && !soc.dbus_if_core0.berror) ? dbus_wait + 1 : 0;
    ibus_wait <= (rst_n && !soc.ibus_if_core0.bdone && !soc.ibus_if_core0.berror) ? ibus_wait + 1 : 0;
    assert(dbus_wait < 40) else $error("D-bus hangs at address %h", soc.dbus_if_core0.addr);
    assert(ibus_wait < 40) else $error("I-bus hangs at address %h", soc.ibus_if_core0.addr);
    assert(!rst_n || soc.core0.ibus.addr[1:0] == 0) else $error("PC not aligned %h", soc.core0.ibus.addr);
end

initial forever #PERIOD clk = !clk;
initial #TIMEOUT $finish();

initial begin
    sysrst_n = 1;

    // reset
    #1;
    sysrst_n = 0;
    # 1;
    sysrst_n = 1;

    // JTAG
    // Release reset
    trst = 1;
    #1 trst = 0;
    #1 trst = 1;

    @(negedge clk);
    tclk_en = 1; // enable test clock always (not like real world but after CDC-ing inside the DTM this is no problem)

    // read IDCODE initially
    jtag_run_test_idle();
    read_dr32(32'hDEADBEEF, drscan[31:0]);
    assert(drscan[31:0] === 32'h1BEEF001);

    // HALT the processor
    update_ir(6'h11); // access DMI
    read_dr41({7'h10, 32'h80000001, 2'b10}, drscan);
    #1000;
    assert(soc.halted);


    // Read dmstatus
    jtag_run_test_idle();
    update_ir(6'h11); // access DMI
    read_dr41({7'h11, 32'h00000000, 2'b1}, drscan);
    #100;
    read_dr41(41'b0, drscan); // JTAG to spit out read data
    #1000;


    // Write garbage to data0
    read_dr41({7'h04, 32'hDEADBEEF, 2'b10}, drscan);
    #50;
    assert(soc.debug_module.data0 == 32'hDEADBEEF);
    // Read garbage to data0
    read_dr41({7'h04, 32'h0, 2'b01}, drscan);
    #5;
    read_dr41(41'h0, drscan);
    assert(drscan[33:2] == 32'hDEADBEEF);
    

    #200;
    // Read debug pc into data 0
    read_dr41({7'h17, {8'h0, 1'b0, 3'd2, 1'b0, 1'b0, 1'b1, 1'b0, 16'h07b1}, 2'd2}, drscan);
    #100;
    // read data0
    read_dr41({7'h04, 32'h00000000, 2'b1}, drscan);
    #100;
    read_dr41(41'b0, drscan); // JTAG to spit out read data of last transaction
    assert(drscan[33:2] == soc.core0.dpc); // should be the PC that is stuck now


    // Read misa into data 0
    read_dr41({7'h17, {8'h0, 1'b0, 3'd2, 1'b0, 1'b0, 1'b1, 1'b0, 16'h0301}, 2'd2}, drscan);
    #100;
    // read data0
    read_dr41({7'h04, 32'h00000000, 2'b1}, drscan);
    #100;
    read_dr41(41'b0, drscan); // JTAG to spit out read data of last transaction
    assert(drscan[33:2] == 32'h40000100); // should be the PC that is stuck now

    #50;
    // Let's read gpio
    read_dr41({7'h38, {3'b0, 6'b0, 1'b0, 1'b0, 1'b1, 3'd2, 1'b0, 1'b0, 3'b0, 7'b0, 5'b0}, 2'd2}, drscan); // set read on address
    read_dr41({7'h39, 32'h3000000C, 2'd2}, drscan); // put address, this triggers read
    read_dr41({7'h3C, 32'h00000000, 2'd1}, drscan); // read data
    
    #50;
    read_dr41(41'b0, drscan); // JTAG to spit out read data of last transaction
    assert(drscan[9:2] == soc.gpio0.output_val); // should be the gpio output vals


    #50;
    // Let's write to memory (should be OK as long as code does not need memory)
    read_dr41({7'h39, 32'hF0000000, 2'd2}, drscan); // put address, this triggers read
    read_dr41({7'h3C, 32'hDEADBEEF, 2'd2}, drscan); // write data
    read_dr41({7'h39, 32'hF0000000, 2'd2}, drscan); // put address, this triggers read
    read_dr41({7'h3C, 32'h00000000, 2'd1}, drscan); // read data
    #50;
    read_dr41(41'b0, drscan); // JTAG to spit out read data of last transaction
    assert(drscan[33:2] == 32'hDEADBEEF); // should be the gpio output vals
    // TODO:

    // Resume processor
    jtag_run_test_idle();
    update_ir(6'h11); // access DMI
    read_dr41({7'h10, 32'h40000001, 2'b10}, drscan);
    #1000;
    assert(soc.running);

    #50;

    // let's reset the whole system
    read_dr41({7'h10, 32'h00000003, 2'b10}, drscan); // ndmreset 1==0 => 1to0 so should PC become default.
    #50;
    assert(soc.ibus_if_core0.addr == 32'h2000_0000);
    read_dr41({7'h10, 32'h0000001, 2'b10}, drscan); // ndmreset 0==1 => 0to1 should be back to normal.
    #50;
    assert(soc.ibus_if_core0.addr != 32'h2000_0000); // TODO: maybe code flashed coincidently makes it go back to this addree, I assume not
    $display("All directed checks done at %0t", $time); // must appear before TIMEOUT
end

task jtag_run_test_idle();
    tms = 1; // consecutive for 5 times
    repeat(5) @(posedge tclk);
    assert(state == TEST_LOGIC_RESET);

    @(negedge tclk);
    tms = 0; // got to RUN_TEST_IDLE
    @(posedge tclk);
    #1;
endtask

// JTAG
jtag_state_t state;
always_comb state = soc.debug_transport.state;

task read_dr32(input logic [31:0] write_data, output logic [31:0] output_data); // 32 bit read
    assert(state == RUN_TEST_IDLE);

    @(negedge tclk);
    tms = 1;
    @(posedge tclk); #1 assert(state == SELECT_DR_SCAN);

    @(negedge tclk);
    tms = 0;
    @(posedge tclk); #1 assert(state == CAPTURE_DR);

    @(negedge tclk);
    tms = 0;
    @(posedge tclk) #1 assert(state == SHIFT_DR);

    output_data = 0; // initialize to 0
    repeat(31) begin
        @(negedge tclk);
        tdi = write_data[0];
        write_data = write_data >> 1;
        tms = 0;

        @(posedge tclk) #1 assert(state == SHIFT_DR);
        output_data = {tdo, output_data[31:1]};
    end
    @(negedge tclk);
    tdi = write_data[0];
    write_data = write_data >> 1;
    tms = 1;

    output_data = {tdo, output_data[31:1]};
    @(posedge tclk); #1 assert(state == EXIT1_DR);

    @(negedge tclk);
    tms = 1;
    @(posedge tclk); #1 assert(state == UPDATE_DR);

    @(negedge tclk);
    tms = 0; // hold it at RUN_TEST_IDLE
    @(posedge tclk); #1 assert(state == RUN_TEST_IDLE);
    #1;
endtask

task read_dr41(input logic [40:0] write_data, output logic [40:0] output_data); // 41 bit read
    assert(state == RUN_TEST_IDLE);

    @(negedge tclk);
    tms = 1;
    @(posedge tclk); #1 assert(state == SELECT_DR_SCAN);

    @(negedge tclk);
    tms = 0;
    @(posedge tclk); #1 assert(state == CAPTURE_DR);

    @(negedge tclk);
    tms = 0;
    @(posedge tclk) #1 assert(state == SHIFT_DR);

    output_data = 0; // initialize to 0
    repeat(40) begin
        @(negedge tclk);
        tdi = write_data[0];
        write_data = write_data >> 1;
        tms = 0;

        @(posedge tclk) #1 assert(state == SHIFT_DR);
        output_data = {tdo, output_data[40:1]};
    end
    @(negedge tclk);
    tdi = write_data[0];
    write_data = write_data >> 1;
    tms = 1;

    output_data = {tdo, output_data[40:1]};
    @(posedge tclk); #1 assert(state == EXIT1_DR);

    @(negedge tclk);
    tms = 1;
    @(posedge tclk); #1 assert(state == UPDATE_DR);

    @(negedge tclk);
    tms = 0; // hold it at RUN_TEST_IDLE
    @(posedge tclk); #1 assert(state == RUN_TEST_IDLE);
    repeat(7) @(posedge tclk); // what dtmcs.idle asks for, the transaction needs this long
    #1;
endtask

task update_ir(logic [5:0] ir); // 32 bit read
    assert(state == RUN_TEST_IDLE);

    @(negedge tclk);
    tms = 1;
    @(posedge tclk); #1 assert(state == SELECT_DR_SCAN);

    @(negedge tclk);
    tms = 1;
    @(posedge tclk); #1 assert(state == SELECT_IR_SCAN);

    @(negedge tclk);
    tms = 0;
    @(posedge tclk); #1 assert(state == CAPTURE_IR);

    @(negedge tclk);
    tms = 0;
    @(posedge tclk); #1 assert(state == SHIFT_IR);

    // shift instruction
    for (int i = 0; i < 5; i++) begin
        @(negedge tclk);
        tdi = ir[i];
        tms = 0;
        @(posedge tclk); #1 assert(state == SHIFT_IR);
    end
    @(negedge tclk);
    tdi = ir[5];
    tms = 1;
    @(posedge tclk); #1 assert(state == EXIT1_IR);

    @(negedge tclk);
    tms = 1;
    @(posedge tclk); #1 assert(state == UPDATE_IR);

    @(negedge tclk);
    tms = 0; // hold it at RUN_TEST_IDLE
    @(posedge tclk); #1 assert(state == RUN_TEST_IDLE);
    #1;
endtask


initial begin
    // dump everything
    $dumpfile("dumpfile.fst");
    $dumpvars(0, top);

    // initialize ROM memory
    $readmemh("rom.mi", soc.rom0.wrapped_mem.mem,0,250);

    // initialize RAM memory
    //$readmemh("memory.hex", mem0.wrapped_mem.mem,0,1000);
    soc.mem0.wrapped_mem.mem[12'h10] = 32'hDEAD0000; 
    soc.mem0.wrapped_mem.mem[12'h14] = 32'hDEAD0001; 
    soc.mem0.wrapped_mem.mem[12'h18] = 32'hDEAD0002; 
    soc.mem0.wrapped_mem.mem[12'h1C] = 32'hDEAD0003; 
    soc.mem0.wrapped_mem.mem[12'h20] = 32'hDEAD0004; 
    soc.mem0.wrapped_mem.mem[12'h24] = 32'hDEAD0005; 
    soc.mem0.wrapped_mem.mem[12'h28] = 32'hDEAD0006; 
    soc.mem0.wrapped_mem.mem[12'h2C] = 32'hDEAD0007; 
    soc.mem0.wrapped_mem.mem[12'h30] = 32'hDEAD0008; 
    soc.mem0.wrapped_mem.mem[12'h34] = 32'hDEAD0009; 
    soc.mem0.wrapped_mem.mem[12'h38] = 32'hDEAD0010; 
end

endmodule