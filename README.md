> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# OEIS A301375 (Lean 4.37.1)

Standalone, zero-import Lean `4.37.1` formalization targeting `google-deepmind/formal-conjectures#12825` (OEIS A301375: Zhi-Wei Sun's conjecture on representations `n = x^2 + y^2 + z^2 + w^2` with `w > 0`, `x*(y + 3*z)` a cube or half a cube, and `y <= z <= w` if `x = 0`).

Author: [@staccoverflow](https://x.com/staccoverflow)

## Contents

- `OEISA301375.lean` (`274` lines, `13,007` bytes, SHA256 `df228e31de270751d621daf09a51422b66f0539a77dd919b7cbf5ea94702cc1e`)
  - Zero imports (no Mathlib, no Std)
  - Zero `sorry`, zero `native_decide`, zero errors, zero warnings under `-DautoImplicit=false`

## Proved Theorems

1. `OeisA301375.valid_of_sum_three_squares`: Every positive `n` expressible as `a^2 + b^2 + c^2 = n` admits a valid `x = 0` quadruple.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
2. `OeisA301375.not_sum_three_squares_of_mod8_7`: No integer congruent to `7 (mod 8)` is a sum of three squares.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
3. `OeisA301375.not_sum_three_squares_of_four_pow_mul_8k7`: No integer of the form `4^a * (8*b + 7)` is a sum of three squares.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
4. `OeisA301375.forced_x_pos_of_four_pow_mul_8k7`: Every valid quadruple for `n = 4^a * (8*b + 7)` must satisfy `0 < x`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
5. `OeisA301375.half_cube_iff_four_mul_cube`: `(∃ k, 2 * v = k^3) <-> (∃ m, v = 4 * m^3)`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
6. `OeisA301375.scale_cube_to_four`: If `IsValidQuad n x y z w` holds with a cube `x*(y+3*z) = k^3`, then `IsValidQuad (4 * n) (2 * x) (2 * y) (2 * z) (2 * w)` holds with a half-cube.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
7. `OeisA301375.scale_pow6`: For any `c >= 1`, `IsValidQuad n x y z w` implies `IsValidQuad (c^6 * n) (c^3 * x) (c^3 * y) (c^3 * z) (c^3 * w)`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
8. `OeisA301375.witnesses_1_to_30_ok`: Kernel-verified valid quadruples for all `1 <= n <= 30`, including forced `x > 0` cases `n = 7, 15, 23, 28`.
   Axioms: none (`0` axioms).

## Honest Scope

This formalization proves the `x = 0` reduction to sums of three squares, forced `x > 0` for all `n = 4^a * (8*b + 7)`, the half-cube characterization `v = 4 * m^3`, exact scaling laws (`4 * n` from cubes and `c^6 * n` universally), and kernel-verified witnesses for `1 <= n <= 30`. Full positivity `a(n) > 0` for all `n >= 1` remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA301375.lean
shasum -a 256 -c SHA256SUMS.txt
```
