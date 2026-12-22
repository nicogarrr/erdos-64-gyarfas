# Lean kernels (#64)

With the toolchain in `lean-toolchain` (Lean 4.37.1), run `lake build` from this directory. There are no Mathlib dependencies. `Cabina.lean` imports every checked module.

Dyadic, Contraction, EightClosures, DyadicBridge and CensusArithmetic are arithmetic and combinatorial kernels, not a formal proof of Erdős #64. Computed census data and graph geometry enter as hypotheses where stated. The arithmetic file also retains historical and cross-problem bookkeeping; equalities in that file do not certify the corresponding enumerations.
