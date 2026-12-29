/-
OEIS A301375 (formal-conjectures#12825):
Zhi-Wei Sun's Conjecture on x^2 + y^2 + z^2 + w^2 = n with w > 0,
x*(y + 3*z) a Cube or Half a Cube, and y <= z <= w if x = 0.

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

Main proved theorems (ALL `n, x, y, z, w, a, b, c, k : Nat`, zero gaps):
1. **`valid_of_sum_three_squares`:** Every positive `n` expressible as a sum of
   three squares `a^2 + b^2 + c^2 = n` admits an `x = 0` valid quadruple
   `IsValidQuad n 0 y z w` (by sorting `a, b, c` into `y <= z <= w`).
2. **`not_sum_three_squares_of_four_pow_mul_8k7`:** Elementary half of Legendre's
   three-square theorem: no integer of the form `4^a * (8*b + 7)` is a sum of
   three squares.
3. **`forced_x_pos_of_four_pow_mul_8k7`:** Consequently, every valid quadruple
   for `n = 4^a * (8*b + 7)` MUST satisfy **`0 < x`**.
4. **`half_cube_iff_four_mul_cube`:** `2 * v = k^3` for some `k` iff `v = 4 * m^3`
   for some `m`.
5. **`scale_cube_to_four`:** If `IsValidQuad n x y z w` holds with `x*(y+3*z) = k^3`,
   then `IsValidQuad (4 * n) (2 * x) (2 * y) (2 * z) (2 * w)` holds with a half-cube.
6. **`scale_pow6`:** For any `c >= 1`, `IsValidQuad n x y z w` implies
   `IsValidQuad (c^6 * n) (c^3 * x) (c^3 * y) (c^3 * z) (c^3 * w)`.
7. **`witnesses_1_to_30_ok`:** Kernel-verified explicit valid quadruples for ALL
   `1 <= n <= 30` (including the forced `x > 0` cases `n = 7, 15, 23, 28`) (`0` axioms).

Honest scope: proves the `x = 0` reduction to sums of three squares, forced `x > 0`
for all `n = 4^a * (8*b + 7)`, the exact half-cube characterization `v = 4*m^3`,
exact scaling laws (`4 * n` from cubes, `c^6 * n` universally), and kernel-verified
witnesses for `1 <= n <= 30`. Full positivity `a(n) > 0` for all `n >= 1` remains open.
-/

namespace OeisA301375

/-- Predicate matching `FormalConjectures/OEIS/301375.lean` verbatim. -/
def IsValidQuad (n x y z w : Nat) : Prop :=
  x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
  0 < w ∧
  ((∃ k : Nat, x * (y + 3 * z) = k ^ 3) ∨ (∃ k : Nat, 2 * (x * (y + 3 * z)) = k ^ 3)) ∧
  (x = 0 → y ≤ z ∧ z ≤ w)

/-- **Theorem 1 (`valid_of_sum_three_squares`):**
Any positive integer expressible as a sum of three squares admits a valid `x = 0` quadruple. -/
theorem valid_of_sum_three_squares {n a b c : Nat} (hn : 0 < n)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 = n) :
    ∃ y z w, IsValidQuad n 0 y z w := by
  have hsort : ∀ u v w : Nat, ∃ y z t,
      y ≤ z ∧ z ≤ t ∧ y ^ 2 + z ^ 2 + t ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 := by
    intro u v w
    by_cases huv : u ≤ v
    · by_cases hvw : v ≤ w
      · exact ⟨u, v, w, huv, hvw, rfl⟩
      · by_cases huw : u ≤ w
        · exact ⟨u, w, v, huw, by omega, by omega⟩
        · exact ⟨w, u, v, by omega, huv, by omega⟩
    · by_cases huw : u ≤ w
      · exact ⟨v, u, w, by omega, huw, by omega⟩
      · by_cases hvw : v ≤ w
        · exact ⟨v, w, u, hvw, by omega, by omega⟩
        · exact ⟨w, v, u, by omega, by omega, by omega⟩
  rcases hsort a b c with ⟨y, z, w, hyz, hzw, hsq⟩
  have heq : 0 ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by omega
  have hw_pos : 0 < w := by
    by_cases hw0 : w = 0
    · subst hw0
      have hy0 : y = 0 := by omega
      have hz0 : z = 0 := by omega
      subst hy0; subst hz0; omega
    · omega
  exact ⟨y, z, w, heq, hw_pos, Or.inl ⟨0, by simp⟩, fun _ => ⟨hyz, hzw⟩⟩

/-! ## Elementary half of Legendre's three-square theorem -/

private theorem sq_mod8 (u : Nat) : u ^ 2 % 8 = 0 ∨ u ^ 2 % 8 = 1 ∨ u ^ 2 % 8 = 4 := by
  have hmod : u ^ 2 % 8 = (u % 8) ^ 2 % 8 := by
    rw [Nat.pow_succ, Nat.pow_one, Nat.pow_succ, Nat.pow_one, Nat.mul_mod]
  rw [hmod]
  have hlt : u % 8 < 8 := Nat.mod_lt u (by omega)
  have htab : ∀ r : Nat, r < 8 → r ^ 2 % 8 = 0 ∨ r ^ 2 % 8 = 1 ∨ r ^ 2 % 8 = 4 := by decide
  exact htab (u % 8) hlt

private theorem sq_mod4 (u : Nat) : u ^ 2 % 4 = if u % 2 = 0 then 0 else 1 := by
  have hmod : u ^ 2 % 4 = (u % 4) ^ 2 % 4 := by
    rw [Nat.pow_succ, Nat.pow_one, Nat.pow_succ, Nat.pow_one, Nat.mul_mod]
  rw [hmod]
  have hlt : u % 4 < 4 := Nat.mod_lt u (by omega)
  have hpar : u % 2 = (u % 4) % 2 := by omega
  rw [hpar]
  have htab : ∀ r : Nat, r < 4 → r ^ 2 % 4 = if r % 2 = 0 then 0 else 1 := by decide
  exact htab (u % 4) hlt

/-- No integer congruent to `7 (mod 8)` is a sum of three squares. -/
theorem not_sum_three_squares_of_mod8_7 {n : Nat} (h : n % 8 = 7) :
    ¬ ∃ a b c : Nat, a ^ 2 + b ^ 2 + c ^ 2 = n := by
  rintro ⟨a, b, c, hsum⟩
  have h1 : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := sq_mod8 a
  have h2 : b ^ 2 % 8 = 0 ∨ b ^ 2 % 8 = 1 ∨ b ^ 2 % 8 = 4 := sq_mod8 b
  have h3 : c ^ 2 % 8 = 0 ∨ c ^ 2 % 8 = 1 ∨ c ^ 2 % 8 = 4 := sq_mod8 c
  omega

/-- **Theorem 2 (`not_sum_three_squares_of_four_pow_mul_8k7`):**
No integer of the form `4^a * (8*b + 7)` is a sum of three squares. -/
theorem not_sum_three_squares_of_four_pow_mul_8k7 (a b : Nat) :
    ¬ ∃ u v w : Nat, u ^ 2 + v ^ 2 + w ^ 2 = 4 ^ a * (8 * b + 7) := by
  induction a with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul]
    exact not_sum_three_squares_of_mod8_7 (by omega)
  | succ a ih =>
    rintro ⟨u, v, w, hsum⟩
    have heq4 : 4 ^ (a + 1) * (8 * b + 7) = 4 * (4 ^ a * (8 * b + 7)) := by
      rw [Nat.pow_succ, Nat.mul_comm (4 ^ a) 4, Nat.mul_assoc]
    rw [heq4] at hsum
    have hmod4 : (u ^ 2 % 4 + v ^ 2 % 4 + w ^ 2 % 4) % 4 = 0 := by
      omega
    rw [sq_mod4 u, sq_mod4 v, sq_mod4 w] at hmod4
    have hall : u % 2 = 0 ∧ v % 2 = 0 ∧ w % 2 = 0 := by
      by_cases hu : u % 2 = 0 <;> by_cases hv : v % 2 = 0 <;> by_cases hw : w % 2 = 0
      · exact ⟨hu, hv, hw⟩
      · simp [hu, hv, hw] at hmod4
      · simp [hu, hv, hw] at hmod4
      · simp [hu, hv, hw] at hmod4
      · simp [hu, hv, hw] at hmod4
      · simp [hu, hv, hw] at hmod4
      · simp [hu, hv, hw] at hmod4
      · simp [hu, hv, hw] at hmod4
    have hu2 : u = 2 * (u / 2) := by omega
    have hv2 : v = 2 * (v / 2) := by omega
    have hw2 : w = 2 * (w / 2) := by omega
    have hsq_half : ∀ t : Nat, t = 2 * (t / 2) → t ^ 2 = 4 * (t / 2) ^ 2 := by
      intro t ht
      calc t ^ 2 = (2 * (t / 2)) ^ 2 := by rw [← ht]
        _ = 2 ^ 2 * (t / 2) ^ 2 := Nat.mul_pow 2 (t / 2) 2
        _ = 4 * (t / 2) ^ 2 := rfl
    have h4 : 4 * ((u / 2) ^ 2 + (v / 2) ^ 2 + (w / 2) ^ 2) = 4 * (4 ^ a * (8 * b + 7)) := by
      rw [Nat.mul_add, Nat.mul_add, ← hsq_half u hu2, ← hsq_half v hv2, ← hsq_half w hw2]
      exact hsum
    exact ih ⟨u / 2, v / 2, w / 2, Nat.eq_of_mul_eq_mul_left (by omega) h4⟩

/-- **Theorem 3 (`forced_x_pos_of_four_pow_mul_8k7`):**
Every valid quadruple for `n = 4^a * (8*b + 7)` MUST satisfy **`0 < x`**. -/
theorem forced_x_pos_of_four_pow_mul_8k7 {a b x y z w : Nat}
    (h : IsValidQuad (4 ^ a * (8 * b + 7)) x y z w) : 0 < x := by
  by_cases hx0 : x = 0
  · exfalso
    have hsum : y ^ 2 + z ^ 2 + w ^ 2 = 4 ^ a * (8 * b + 7) := by
      have := h.1; subst hx0; omega
    exact not_sum_three_squares_of_four_pow_mul_8k7 a b ⟨y, z, w, hsum⟩
  · omega

/-! ## Exact half-cube characterization & scaling laws -/

/-- **Theorem 4 (`half_cube_iff_four_mul_cube`):**
`v` is half a cube (`∃ k, 2 * v = k^3`) iff `v = 4 * m^3` for some `m : Nat`. -/
theorem half_cube_iff_four_mul_cube (v : Nat) :
    (∃ k : Nat, 2 * v = k ^ 3) ↔ ∃ m : Nat, v = 4 * m ^ 3 := by
  constructor
  · rintro ⟨k, hk⟩
    have hkeven : k % 2 = 0 := by
      by_cases h : k % 2 = 0
      · exact h
      · exfalso
        have hkodd : k % 2 = 1 := by omega
        have hcube_odd : k ^ 3 % 2 = 1 := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
          rw [Nat.mul_mod (k * k) k 2, Nat.mul_mod k k 2, hkodd]
        omega
    have hk2 : k = 2 * (k / 2) := by omega
    have hcube : k ^ 3 = 8 * (k / 2) ^ 3 := by
      calc k ^ 3 = (2 * (k / 2)) ^ 3 := by rw [← hk2]
        _ = 2 ^ 3 * (k / 2) ^ 3 := Nat.mul_pow 2 (k / 2) 3
        _ = 8 * (k / 2) ^ 3 := rfl
    rw [hcube] at hk
    exact ⟨k / 2, by omega⟩
  · rintro ⟨m, rfl⟩
    refine ⟨2 * m, ?_⟩
    calc 2 * (4 * m ^ 3) = 8 * m ^ 3 := by omega
      _ = 2 ^ 3 * m ^ 3 := rfl
      _ = (2 * m) ^ 3 := (Nat.mul_pow 2 m 3).symm

/-- **Theorem 5 (`scale_cube_to_four`):**
If `IsValidQuad n x y z w` holds with a cube `x*(y+3*z) = k^3`, then
`IsValidQuad (4 * n) (2 * x) (2 * y) (2 * z) (2 * w)` holds with a half-cube. -/
theorem scale_cube_to_four {n x y z w k : Nat}
    (hsum : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n) (hw : 0 < w)
    (hcube : x * (y + 3 * z) = k ^ 3) (hord : x = 0 → y ≤ z ∧ z ≤ w) :
    IsValidQuad (4 * n) (2 * x) (2 * y) (2 * z) (2 * w) := by
  have hsq : ∀ u : Nat, (2 * u) ^ 2 = 4 * u ^ 2 := fun u => by
    calc (2 * u) ^ 2 = 2 ^ 2 * u ^ 2 := Nat.mul_pow 2 u 2
      _ = 4 * u ^ 2 := rfl
  refine ⟨?_, by omega, Or.inr ⟨2 * k, ?_⟩, fun hx => by
    have := hord (by omega); omega⟩
  · rw [hsq, hsq, hsq, hsq]; omega
  · have hmul : 2 * x * (2 * y + 3 * (2 * z)) = 4 * (x * (y + 3 * z)) := by
      have : 2 * y + 3 * (2 * z) = 2 * (y + 3 * z) := by omega
      rw [this]
      calc 2 * x * (2 * (y + 3 * z)) = (2 * 2) * (x * (y + 3 * z)) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc x 2, Nat.mul_comm x 2, Nat.mul_assoc,
                ← Nat.mul_assoc 2 2]
        _ = 4 * (x * (y + 3 * z)) := rfl
    rw [hmul, hcube]
    calc 2 * (4 * k ^ 3) = 2 ^ 3 * k ^ 3 := by omega
      _ = (2 * k) ^ 3 := (Nat.mul_pow 2 k 3).symm

/-- **Theorem 6 (`scale_pow6`):**
Universal scaling: for any `c >= 1`, `IsValidQuad n x y z w` implies
`IsValidQuad (c^6 * n) (c^3 * x) (c^3 * y) (c^3 * z) (c^3 * w)`. -/
theorem scale_pow6 {n x y z w c : Nat} (hc : 0 < c)
    (h : IsValidQuad n x y z w) :
    IsValidQuad (c ^ 6 * n) (c ^ 3 * x) (c ^ 3 * y) (c ^ 3 * z) (c ^ 3 * w) := by
  have hc3_pos : 0 < c ^ 3 := Nat.pos_of_ne_zero (by
    have := Nat.one_le_pow 3 c hc; omega)
  have hsq : ∀ u : Nat, (c ^ 3 * u) ^ 2 = c ^ 6 * u ^ 2 := fun u => by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have hterm : (c ^ 3 * x) * (c ^ 3 * y + 3 * (c ^ 3 * z)) = (c ^ 2) ^ 3 * (x * (y + 3 * z)) := by
    have h1 : c ^ 3 * y + 3 * (c ^ 3 * z) = c ^ 3 * (y + 3 * z) := by
      rw [← Nat.mul_assoc 3 (c ^ 3) z, Nat.mul_comm 3 (c ^ 3), Nat.mul_assoc, ← Nat.mul_add]
    have h2 : c ^ 3 * c ^ 3 = (c ^ 2) ^ 3 := by
      rw [← Nat.pow_add, ← Nat.pow_mul]
    rw [h1]
    calc c ^ 3 * x * (c ^ 3 * (y + 3 * z))
        = c ^ 3 * (x * (c ^ 3 * (y + 3 * z))) := Nat.mul_assoc _ _ _
      _ = c ^ 3 * (c ^ 3 * (x * (y + 3 * z))) := by
            rw [← Nat.mul_assoc x (c ^ 3), Nat.mul_comm x (c ^ 3), Nat.mul_assoc]
      _ = (c ^ 3 * c ^ 3) * (x * (y + 3 * z)) := (Nat.mul_assoc _ _ _).symm
      _ = (c ^ 2) ^ 3 * (x * (y + 3 * z)) := by rw [h2]
  refine ⟨?_, Nat.mul_pos hc3_pos h.2.1, ?_, fun hx => ?_⟩
  · rw [hsq, hsq, hsq, hsq, ← h.1]
    simp only [Nat.mul_add]
  · rcases h.2.2.1 with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      refine ⟨c ^ 2 * k, ?_⟩
      rw [hterm, hk, Nat.mul_pow]
    · right
      refine ⟨c ^ 2 * k, ?_⟩
      rw [hterm, Nat.mul_pow, ← hk]
      rw [← Nat.mul_assoc 2 ((c ^ 2) ^ 3), Nat.mul_comm 2 ((c ^ 2) ^ 3), Nat.mul_assoc]
  · have hx0 : x = 0 := by
      cases Nat.mul_eq_zero.mp hx with
      | inl h0 => omega
      | inr h0 => exact h0
    have ⟨h1, h2⟩ := h.2.2.2 hx0
    exact ⟨Nat.mul_le_mul_left _ h1, Nat.mul_le_mul_left _ h2⟩

/-! ## Kernel-verified witnesses for `1 <= n <= 30` (`0` axioms) -/

def checkQuad (n x y z w mult k : Nat) : Bool :=
  (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 == n) &&
  (0 < w) &&
  ((mult == 1 && x * (y + 3 * z) == k ^ 3) ||
   (mult == 2 && 2 * (x * (y + 3 * z)) == k ^ 3)) &&
  (if x == 0 then (y ≤ z) && (z ≤ w) else true)

def witnesses30 : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(1, 0, 0, 0, 1, 1, 0), (2, 0, 0, 1, 1, 1, 0), (3, 0, 1, 1, 1, 1, 0),
   (4, 0, 0, 0, 2, 1, 0), (5, 0, 0, 1, 2, 1, 0), (6, 0, 1, 1, 2, 1, 0),
   (7, 1, 1, 1, 2, 2, 2), (8, 0, 0, 2, 2, 1, 0), (9, 0, 0, 0, 3, 1, 0),
   (10, 0, 0, 1, 3, 1, 0), (11, 0, 1, 1, 3, 1, 0), (12, 0, 2, 2, 2, 1, 0),
   (13, 0, 0, 2, 3, 1, 0), (14, 0, 1, 2, 3, 1, 0), (15, 2, 1, 1, 3, 1, 2),
   (16, 0, 0, 0, 4, 1, 0), (17, 0, 0, 1, 4, 1, 0), (18, 0, 0, 3, 3, 1, 0),
   (19, 0, 1, 3, 3, 1, 0), (20, 0, 0, 2, 4, 1, 0), (21, 0, 1, 2, 4, 1, 0),
   (22, 0, 2, 3, 3, 1, 0), (23, 3, 3, 2, 1, 1, 3), (24, 0, 2, 2, 4, 1, 0),
   (25, 0, 0, 0, 5, 1, 0), (26, 0, 0, 1, 5, 1, 0), (27, 0, 1, 1, 5, 1, 0),
   (28, 1, 1, 1, 5, 2, 2), (29, 0, 0, 2, 5, 1, 0), (30, 0, 1, 2, 5, 1, 0)]

/-- **Theorem 7 (`witnesses_1_to_30_ok`):**
Kernel-verified valid quadruples for ALL `1 <= n <= 30`, including forced `x > 0`
cases `n = 7, 15, 23, 28` (`0` axioms). -/
theorem witnesses_1_to_30_ok :
    (witnesses30.map (fun t => t.1) == (List.range 30).map (· + 1)) &&
    witnesses30.all (fun (n, x, y, z, w, m, k) => checkQuad n x y z w m k) = true := by
  decide

end OeisA301375
