/* Everything in the 16KB RAM */
OUTPUT_ARCH( "riscv" )
ENTRY(_start)
SECTIONS
{
  . = 0xF0000000;
  .text.init : { *(.text.init) }
  . = ALIGN(64);
  .tohost : { *(.tohost) }
  . = ALIGN(64);
  .text : { *(.text) }
  .data : { *(.data) *(.data.*) }
  .bss : { *(.bss) }
  _end = .;
  ASSERT(. <= 0xF0004000, "program does not fit in RAM")
}
