RVCORE_SOURCE = ../src/rv_core
IC_SOURCE = ../src/interconnect
FILES = ../src/rv_core/bus_if_types_pkg.sv
FILES += ../src/rv_core/instructions.sv
FILES += ../src/jtag.sv
FILES += ../src/dm.sv
FILES += ../src/dtm_jtag.sv
FILES += $(filter-out %/instructions.sv %/bus_if_types_pkg.sv %/funct3.sv %/cu.sv, $(wildcard $(RVCORE_SOURCE)/*.sv))
FILES += $(filter-out %/plic.sv, $(wildcard $(IC_SOURCE)/*.sv))
FILES += ../src/soc.sv
# The wrappers of the FPGA, only the Gowin primitives below them are models
FILES += ../src/memory_wrapped.sv ../src/rom_wrapped.sv ../src/gpio_wrapped.sv
FILES += models/gowin.sv models/ram_dpb.sv

FILES_DPI = ./jtag-dpi/dpi/jtag_dpi_remote_bit_bang.sv tb_dpi.sv
DPI_C_FILES = ./jtag-dpi/dpi/jtag_dpi_remote_bit_bang.c

#TOP_MODULE=top
#ASM_TO_COMPILE=test2.asm
#C_SRC =
#AS_SRC = test6.asm
include Makefile.local # if it is not present then override TOP_MODULE directly and comment this line

# skip warning if needed
VERILATOR_OPTIONS=-Wno-CASEINCOMPLETE

# Assemble, Compile and Link
CC = riscv64-unknown-elf-
OBJS_DIR = test_code_build
TEST_CODE_NAME = test
# simulate starts from ROM, for the servers GDB loads test.elf into RAM
LINKER = rom_boot.ld
server opt-server: LINKER = minimal_soc.ld
COBJ := $(addprefix $(OBJS_DIR)/, $(notdir $(C_SRC:.c=.o)))
ASOBJ := $(addprefix $(OBJS_DIR)/, $(notdir $(AS_SRC:.asm=.o)))

all: visualize

visualize: simulate
	gtkwave dumpfile.fst

simulate: compile
	./obj_dir/test

coverage: simulate
	verilator_coverage -write-info coverage.info coverage.dat
	genhtml coverage.info --output-directory html_coverage_report

compile: gcc
	verilator --binary -j 0 -o test --top-module $(TOP_MODULE) +incdir+$(RVCORE_SOURCE) +incdir+$(IC_SOURCE) $(FILES) top.sv jtag_test.sv $(VERILATOR_OPTIONS) --trace-fst --trace-structs --trace-params --assert --timescale 1ns/1ns --coverage -Wno-UNOPTFLAT --report-unoptflat

server: gdb_image
	verilator --binary -exe -build $(FILES) $(FILES_DPI) $(DPI_C_FILES) -j 0 -o test_server --top-module tb_dpi \
	    +incdir+$(RVCORE_SOURCE) +incdir+$(IC_SOURCE) \
	    --trace-fst --trace-structs --trace-params \
	    --assert --timescale 1ns/1ns --coverage \
	    -Wno-UNOPTFLAT -Wno-CASEINCOMPLETE --report-unoptflat
	./obj_dir/test_server

opt-server: gdb_image
	verilator -DJTAG_BB_TEST_FRAMEWORK=0 -O3 --x-assign fast --x-initial fast --binary -exe -build $(FILES) $(FILES_DPI) $(DPI_C_FILES) -j 0 -o test_server --top-module tb_dpi \
	    +incdir+$(RVCORE_SOURCE) +incdir+$(IC_SOURCE) \
	    --timescale 1ns/1ns \
	    -Wno-UNOPTFLAT -Wno-CASEINCOMPLETE --report-unoptflat\
		-CFLAGS -DJTAG_BB_TEST_FRAMEWORK=0
	./obj_dir/test_server


# Single file asm, no linking or c code
generate:
	riscv64-unknown-elf-as -march=rv32i_zicsr -mabi=ilp32 -mlittle-endian -o test.elf $(ASM_TO_COMPILE)
	riscv64-unknown-elf-objcopy -O binary --pad-to=1024 --gap-fill=0x00 test.elf test.bin
	xxd -p -c 1 test.bin > rom.hex
	echo -e "#File_format=Hex\n#Address_depth=1024\n#Data_width=32" > rom.mi
	xxd -e test.bin | xxd -r > test_be.bin
	xxd -p -c 4 test_be.bin >> rom.mi

gcc: build_dir rom.mi

# The core waits in ROM (j .) until GDB loads test.elf
gdb_image: build_dir $(TEST_CODE_NAME).elf
	echo 0000006f > rom.mi

rom.mi: $(TEST_CODE_NAME).elf
	riscv64-unknown-elf-objcopy -O binary -j .text $< temp.bin
	test $$(stat -c %s temp.bin) -le 4096 # must fit in the ROM
	dd if=temp.bin of=test.bin bs=4096 count=1 conv=sync status=none
	echo -e "#File_format=Hex\n#Address_depth=1024\n#Data_width=32" > $@
	xxd -e test.bin | xxd -r > test_be.bin
	xxd -p -c 4 test_be.bin >> $@

# always linked again, simulate and server use different linker scripts
.PHONY: $(TEST_CODE_NAME).elf
$(TEST_CODE_NAME).elf: $(COBJ) $(ASOBJ) rom_boot.ld minimal_soc.ld
	$(CC)gcc -march=rv32i -mabi=ilp32 -O0 -ggdb -nostdlib -T$(LINKER) $(COBJ) $(ASOBJ) -o $@

$(OBJS_DIR)/%.o: %.c
	$(CC)gcc -march=rv32i -mabi=ilp32 $< -c -nostdlib $(INCS) -o $@  $(CFLAGS)

$(OBJS_DIR)/%.o: %.asm
	$(CC)as -march=rv32i -mabi=ilp32 $< -o $@

build_dir:
	mkdir -p $(OBJS_DIR)

clean:
	rm -f test.fst test.vvp test.elf irom.bin rom.mi $(TEST_CODE_NAME).elf