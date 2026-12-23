#!/usr/bin/env bash
# Official riscv-tests (rv32ui, rv32mi) and our own programs in test/isa, on the real RTL.
#   ./run_riscv_tests.sh [name...]     e.g. rv32ui/add traps
# Output stays in build/isa. riscv-tests is downloaded into build/ once, it is not part of this repo.
set -euo pipefail
T=$(cd "$(dirname "$0")" && pwd); R=$(cd "$T/.." && pwd); J=${J:-4}
W=$R/build/isa; RT=$R/build/riscv-tests; REV=d11abcf43810c3f3abcb3e033d4b7de165cd07e7
# Not implemented yet: counters (zicntr, instret_overflow), triggers (breakpoint), PMP, and
# misaligned accesses in hardware (ma_data), which the ISA allows to trap instead
SKIP="rv32ui/ma_data rv32mi/zicntr rv32mi/instret_overflow rv32mi/breakpoint rv32mi/pmpaddr"
if [ ! -d "$RT" ]; then
  git clone -q https://github.com/riscv-software-src/riscv-tests "$RT"
  git -C "$RT" checkout -q "$REV"; git -C "$RT" submodule update -q --init
fi
mkdir -p "$W"
"$T/build_sim.sh" program_tb "$W/obj" "$T/program_tb.sv"
if [ $# -gt 0 ]; then tests="$*"; SKIP=; else
  tests="$(cd "$RT/isa"; ls rv32ui/*.S rv32mi/*.S | sed 's/\.S$//') traps"
fi
run(){
  t=$1; o=$W/${t//\//-}; s=$RT/isa/$t.S; [ -f "$s" ] || s=$T/isa/$t.S
  riscv64-unknown-elf-gcc -march=rv32g -mabi=ilp32 -static -mcmodel=medany -nostdlib -nostartfiles \
    -I"$RT/env/p" -I"$RT/isa/macros/scalar" -T"$T/isa/link.ld" "$s" -o "$o.elf" 2>"$o.log" || { echo "$t BUILD FAILED"; return; }
  riscv64-unknown-elf-objcopy -O binary "$o.elf" "$o.bin"
  python3 "$R/docs/linux_guide/repro/hex.py" "$o.bin" "$o.hex"
  h=$(riscv64-unknown-elf-nm "$o.elf" | awk '$3=="tohost"{print $1}')
  echo "$t $(timeout 60 "$W/obj/sim" "+hex=$o.hex" "+tohost=${h: -8}" 2>&1 | tee -a "$o.log" | grep -E '^(PASS|FAIL|HANG)' || echo 'NO RESULT')"
}
export -f run; export W RT T R
for t in $tests; do
  if [[ " $SKIP " == *" $t "* ]]; then echo "$t skipped" >&2; else echo "$t"; fi
done | xargs -P"$J" -I{} bash -c 'run {}' | sort | tee "$W/results"
n=$(wc -l < "$W/results"); p=$(grep -c ' PASS$' "$W/results" || true)
echo "$p of $n passed"; [ "$n" -gt 0 ] && [ "$p" = "$n" ]
