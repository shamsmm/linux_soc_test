// Simulation models of the Gowin primitives and IP that the SoC uses.
// Everything else in the simulation is the same RTL as on the FPGA
module Gowin_pROM (output logic [31:0] dout, input clk, oce, ce, reset, input [9:0] ad);
logic [31:0] mem [1024];
always_ff @(posedge clk)
    if (ce) dout <= mem[ad];
endmodule

module IOBUF (output O, inout IO, input I, OEN);
assign IO = OEN ? 1'bz : I;
assign O = IO;
endmodule

module TBUF (output O, input I, OEN);
assign O = OEN ? 1'bz : I;
endmodule

// Divides by 8 and stops while in reset, like the real one
module Gowin_CLKDIV (output logic clkout, input hclkin, resetn);
logic [1:0] count;
always_ff @(posedge hclkin, negedge resetn)
    if (!resetn) {clkout, count} <= 0;
    else begin
        count <= count + 1;
        if (count == 3) clkout <= !clkout;
    end
endmodule
