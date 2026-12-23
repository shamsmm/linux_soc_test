/* For programs that GDB loads into RAM. rom_boot.ld is for the ones that start from ROM */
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
  /* * Program code (.text section) is placed in RAM.
   * GDB will load the program here and execute it.
   */
  .text :
  {
    . = ALIGN(4); /* Ensure alignment for instructions */
    *(.text)           /* All .text sections from input files */
    *(.text.*)         /* All .text.xxx sections */
    . = ALIGN(4);
  } > RAM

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

  _stack_top = ORIGIN(RAM) + LENGTH(RAM);
}