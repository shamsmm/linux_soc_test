// Simulation model of src/ram_dpb.sv with a memory that a testbench can load
module ram_dpb (
    input clk,
    input cea, input [3:0] wrea, input [11:0] ada, input [31:0] dina, output logic [31:0] douta,
    input ceb, input [11:0] adb, output logic [31:0] doutb
);
logic [31:0] mem [4096];

// "normal" write mode: the output of a byte keeps its value while that byte is written
always_ff @(posedge clk)
    if (cea) begin
        for (int i = 0; i < 4; i++)
            if (wrea[i]) mem[ada][8*i+:8] <= dina[8*i+:8];
            else douta[8*i+:8] <= mem[ada][8*i+:8];
    end

always_ff @(posedge clk)
    if (ceb) doutb <= mem[adb];
endmodule
