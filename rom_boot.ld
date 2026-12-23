/* For programs that start from ROM. minimal_soc.ld is for the ones that GDB loads into RAM */
OUTPUT_ARCH(riscv)
ENTRY(_start) /* Set the entry point of your program */

_Min_Heap_Size = 0x100;      /* required amount of heap  */
_Min_Stack_Size = 0x100; /* required amount of stack */

MEMORY
{
  ROM (rx)  : ORIGIN = 0x20000000, LENGTH = 4K   /* Read-Only, Executable - For fixed boot code if needed */
  RAM (rwx) : ORIGIN = 0xF0000000, LENGTH = 16K  /* Read/Write/Execute - For loading GDB programs */
}

SECTIONS
{
  /* Program code, the core starts at the first address of the ROM */
  .text :
  {
    . = ALIGN(4); /* Ensure alignment for instructions */
    *(.text)           /* All .text sections from input files */
    *(.text.*)         /* All .text.xxx sections */
    . = ALIGN(4);
  } > ROM

  /* Place initialized data (.data section) in RAM */
  .data :
  {
    . = ALIGN(4);
    *(.rodata)
    *(.rodata.*)
    *(.data)           /* All .data sections */
    *(.data.*)
    . = ALIGN(4);
  } > RAM

  /* Place uninitialized data (.bss section) in RAM */
  .bss :
  {
    . = ALIGN(4);
    _bss_start = .;    /* Symbol marking the start of BSS */
    *(.bss)            /* All .bss sections */
    *(.bss.*)
    . = ALIGN(4);
    _bss_end = .;      /* Symbol marking the end of BSS */
  } > RAM

  /* Allocate space for heap and stack in RAM */
  ._user_heap_stack :
  {
    . = ALIGN(8);
    PROVIDE ( end = . );
    PROVIDE ( _end = . );
    . = . + _Min_Heap_Size;
    . = . + _Min_Stack_Size;
    . = ALIGN(8);
  } > RAM

  /* Loads can't read the ROM (it is only on the I-bus), so there is nowhere to copy initial values from */
  ASSERT(SIZEOF(.data) == 0, "constants and initialized globals need minimal_soc.ld, set them in code when booting from ROM")

  _stack_top = ORIGIN(RAM) + LENGTH(RAM);
}