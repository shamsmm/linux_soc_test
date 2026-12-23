# Traps, interrupts and bus errors that riscv-tests does not cover. gp holds the test number
#define CLINT 0xE2000000
.section .text.init
.globl _start
_start:
    li gp, 0
    la t0, handler
    csrw mtvec, t0
    j main

# Saves what happened, then continues at s0
.align 2
handler:
    csrr s2, mcause
    csrr s3, mepc
    csrr s4, mtval
    csrr s5, mstatus
    addi s1, s1, 1
    # silence every interrupt source
    li t0, CLINT
    sw zero, 0(t0)
    li t1, -1
    li t0, CLINT + 0x4000
    sw t1, 4(t0)
    csrw mepc, s0
    mret

fail:
    slli gp, gp, 1
    ori gp, gp, 1
    j out
pass:
    li gp, 1
out:
    la t0, tohost
    sw gp, 0(t0)
1:  j 1b

# run one instruction that must trap: number, cause, mtval, instruction
.macro TRAP n, cause, tval, insn:vararg
    li gp, \n
    li s1, 0
    la s0, 2f
    li s6, \tval
1:  \insn
    j fail
2:  li t1, 1
    bne s1, t1, fail
    li t1, \cause
    bne s2, t1, fail
    la t1, 1b
    bne s3, t1, fail
    bne s4, s6, fail
.endm

main:
    li a0, 0x50000000
    li a1, 0xF0004000
    la a2, data
    TRAP 2, 5, 0x50000000, lw t0, 0(a0)
    TRAP 3, 7, 0x50000004, sw t0, 4(a0)
    TRAP 4, 5, 0xF0004000, lw t0, 0(a1)
    TRAP 5, 11, 0, ecall
    TRAP 6, 2, 0x10200073, .word 0x10200073     # sret, no S mode
    TRAP 7, 2, 0x02b50533, .word 0x02b50533     # mul, no M extension
    TRAP 8, 2, 0, .word 0
    TRAP 9, 2, 0xf1101073, .word 0xf1101073     # write to mvendorid
    TRAP 10, 2, 0x18002073, .word 0x18002073    # satp does not exist

    # a faulting load does not change its rd
    li gp, 11
    li t2, 0x123
    la s0, 1f
    lw t2, 0(a0)
1:  li t1, 0x123
    bne t2, t1, fail

    # jump to nowhere: instruction access fault at the target
    li gp, 12
    li s1, 0
    la s0, 1f
    jr a0
    j fail
1:  li t1, 1
    bne s2, t1, fail
    bne s3, a0, fail
    bne s4, a0, fail

    # stores of every size next to each other
    li gp, 13
    li t0, 0x8899AABB
    sw t0, 0(a2)
    li t0, 0x55
    sb t0, 1(a2)
    li t0, 0x1234
    sh t0, 2(a2)
    lw t1, 0(a2)
    li t2, 0x123455BB
    bne t1, t2, fail

    # software interrupt pending but masked in mie: nothing happens
    li gp, 14
    li s1, 0
    li s7, CLINT
    csrw mie, zero
    li t1, 1
    sw t1, 0(s7)
    csrsi mstatus, 8
    nop
    nop
    bnez s1, fail
    csrr t1, mip
    andi t1, t1, 8
    beqz t1, fail

    # enabled now: exactly once, cause and MPIE right, MIE off in the handler and back on after
    li gp, 15
    la s0, 1f
    li t1, 8
    csrw mie, t1
    nop
    nop
    nop
    j fail
1:  li t1, 1
    bne s1, t1, fail
    li t1, 0x80000003
    bne s2, t1, fail
    li t1, 0x1880
    bne s5, t1, fail
    csrr t1, mstatus
    li t2, 0x1888
    bne t1, t2, fail

    # software and timer together: software goes first
    li gp, 16
    csrci mstatus, 8
    li s1, 0
    li s8, CLINT + 0x4000
    sw zero, 0(s8)
    sw zero, 4(s8)
    li t1, 1
    sw t1, 0(s7)
    li t1, 0x88
    csrw mie, t1
    la s0, 1f
    csrsi mstatus, 8
    nop
    nop
    j fail
1:  li t1, 0x80000003
    bne s2, t1, fail

    # 64-bit timer: a high word that is not reached keeps it quiet, wfi then waits for it
    li gp, 17
    csrci mstatus, 8
    li s1, 0
    li t1, 1
    sw zero, 0(s8)
    sw t1, 4(s8)
    csrr t1, mip
    andi t1, t1, 0x80
    bnez t1, fail
    li t0, CLINT + 0xBFF8
    lw t1, 0(t0)
    addi t1, t1, 200
    sw t1, 0(s8)
    sw zero, 4(s8)
    la s0, 2f
    csrsi mstatus, 8
1:  wfi
    j 1b
2:  li t1, 1
    bne s1, t1, fail
    li t1, 0x80000007
    bne s2, t1, fail

    # an exception works with interrupts off
    csrci mstatus, 8
    TRAP 18, 11, 0, ecall
    li gp, 19
    la s0, 2f
1:  ebreak
    j fail
2:  li t1, 3
    bne s2, t1, fail
    la t1, 1b
    bne s3, t1, fail
    j pass

.section .tohost, "aw"
.globl tohost
tohost: .word 0
.data
data: .word 0
