# con-agua-riscv – A RISC-V (RV64) backend for con-agua

This repository contains the standalone RISC-V (RV64) compiler backend and assembly checker for [`con-agua`](https://github.com/leanprover/con-agua) (see [`con-agua`'s README](https://github.com/leanprover/con-agua/blob/master/README.md) for what this means). This package depends on the target-independent parts of the [`ConAgua`](https://github.com/JoJoDeveloping/con-agua/tree/big-move) library (`lakefile.toml`).

All files in this repo are AI-generated, except this README.

For `RISC-V` we hand-roll [our own semantics](./ConAguaRISCV/RV64/README.md), which are part of the TCB.
Since `RISC-V` is a very compact architecture, this can be reviewed by a human in ~20 minutes.
We have not otherwise validated our semantics.

Well... we test the resulting RISC-V checker binary in qemu, where it seems to work. It actually exercises all instructions defined in the TCB. So remaining bugs are "in the details" and there are not really that many details to get wrong in the TCB.

## Architecture

The RISC-V backend tries to optimize the code a bit, by e.g. performing clever-ish register allocation. It helps keep the binary small (smaller than the x86 one) and fast in `qemu`. This of course makes the correctness proof more complicated. The agents do not seem to care.

The `main.c` file is generated from [the upstream one](https://github.com/leanprover/con-agua/blob/master/main.c). It is identical, but it can optionally be built with the [`nolibc_rv64.h`](./nolibc_rv64.h) header, which performs raw Linux syscalls. This is useful for testing (e.g. in `qemu`) or in case one is paranoid about bugs in `libc`.

## Usage

Fetch the `ConAgua` dependency (which also provides the shared C harness and prelude fixtures) and build with [`make`](./Makefile):

```sh
lake update
make check
```

Then run `./checker FILE.ndjson` (or `./checker --compare CHALLENGE.ndjson SOLUTION.ndjson`; note `--jobs > 1` is not supported on RV64). Use `make regen` (after `lake build`) to regenerate [`checker.s`](./checker.s) from Lean via `emit-checker`.
