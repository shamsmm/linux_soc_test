#!/usr/bin/env bash
# build_sim.sh TOP OUTDIR FILES...   builds OUTDIR/sim from the FPGA RTL, the Gowin models and FILES
# RAM=<files> replaces the RAM model, for example with src/ram_dpb.sv on Gowin's own prim_sim.v
set -euo pipefail
T=$(cd "$(dirname "$0")" && pwd); S=$T/../src; C=$S/rv_core; top=$1; out=$2; shift 2
mkdir -p "$out"
verilator --binary --timing -j 4 --assert -Wno-fatal -Wno-lint -Wno-style --timescale 1ns/1ns "+incdir+$C" ${VFLAGS:-} \
  --top-module "$top" --Mdir "$out" -o sim "$C/bus_if_types_pkg.sv" "$C/instructions.sv" "$S/jtag.sv" \
  "$C"/{alu,bus_if,clint,csr,rf,rv_core}.sv "$S"/{dm,dtm_jtag,gpio_wrapped,memory_wrapped,rom_wrapped,soc}.sv \
  "$S"/interconnect/{d,i}bus_interconnect.sv "$T/models/gowin.sv" ${RAM:-"$T/models/ram_dpb.sv"} "$@" \
  > "$out/build.log" 2>&1 || { grep -A6 '%Error' "$out/build.log" | head -40; exit 2; }
