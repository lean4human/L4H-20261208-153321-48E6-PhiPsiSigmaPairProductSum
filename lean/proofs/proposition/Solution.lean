import Target

/-!
Lower bound for the sum of powers of pairwise products of `φ`, `ψ` and `σ`.

Write `n = m * r` with `m = ∏ p ^ (e_p - 1)` and `r = ∏ p` over the prime factors of `n`.
Then `φ n = m * X` and `ψ n = m * Y` with `X = ∏ (p - 1)` and `Y = ∏ (p + 1)`.
An induction over the prime factors gives `3 r ^ 2 + 2 r - 1 ≤ 2 X Y + Y ^ 2` and
`r + 1 ≤ Y`. Together with `ψ n ≤ σ n` this yields the exponent-one bound
`φψ + φσ + ψσ ≥ 2 (n ^ 2 - 1) + (n + 1) ^ 2` and `ψσ ≥ (n + 1) ^ 2`.
The tangent-line inequality for `t ↦ t ^ k` lifts these to every exponent `k ≥ 1`.
-/

open Finset

/-- Tangent-line inequality for `t ↦ t ^ (j + 1)` on the nonnegative reals. -/
theorem pps_tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) :
    y ^ (j + 1) + ((j : ℝ) + 1) * y ^ j * (x - y) ≤ x ^ (j + 1) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h1 : 0 ≤ x * (x ^ (j + 1) - (y ^ (j + 1) + ((j : ℝ) + 1) * y ^ j * (x - y))) :=
      mul_nonneg hx (by linarith)
    have h2 : 0 ≤ ((j : ℝ) + 1) * y ^ j * (x - y) ^ 2 := by positivity
    have e : x ^ (j + 1 + 1) - (y ^ (j + 1 + 1) + (((j + 1 : ℕ) : ℝ) + 1) * y ^ (j + 1) * (x - y))
        = x * (x ^ (j + 1) - (y ^ (j + 1) + ((j : ℝ) + 1) * y ^ j * (x - y)))
          + ((j : ℝ) + 1) * y ^ j * (x - y) ^ 2 := by
      push_cast; ring
    linarith

/-- A majorization step: the exponent-one bounds imply the bound for every exponent. -/
theorem pps_key (x1 x2 x3 u v : ℝ) (j : ℕ) (hu : 0 ≤ u) (huv : u ≤ v) (h1 : v ≤ x1)
    (hs : v + 2 * u ≤ x1 + x2 + x3) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) :
    2 * u ^ (j + 1) + v ^ (j + 1) ≤ x1 ^ (j + 1) + x2 ^ (j + 1) + x3 ^ (j + 1) := by
  have hv : 0 ≤ v := le_trans hu huv
  have hx1 : 0 ≤ x1 := le_trans hv h1
  have t1 := pps_tangent x1 v hx1 hv j
  have t2 := pps_tangent x2 u hx2 hu j
  have t3 := pps_tangent x3 u hx3 hu j
  have hp : u ^ j ≤ v ^ j := pow_le_pow_left₀ hu huv j
  have p1 : 0 ≤ ((j : ℝ) + 1) * ((v ^ j - u ^ j) * (x1 - v)) :=
    mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  have p2 : 0 ≤ ((j : ℝ) + 1) * (u ^ j * (x1 + x2 + x3 - v - 2 * u)) :=
    mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hu j) (by linarith))
  nlinarith [t1, t2, t3, p1, p2]

/-- The squarefree core, by induction over a nonempty set of integers at least two. -/
theorem pps_core (s : Finset ℕ) (hs : s.Nonempty) :
    (∀ p ∈ s, 2 ≤ p) →
    3 * (∏ p ∈ s, (p : ℝ)) ^ 2 + 2 * (∏ p ∈ s, (p : ℝ)) - 1 ≤
      2 * (∏ p ∈ s, ((p : ℝ) - 1)) * (∏ p ∈ s, ((p : ℝ) + 1)) + (∏ p ∈ s, ((p : ℝ) + 1)) ^ 2 ∧
    (∏ p ∈ s, (p : ℝ)) + 1 ≤ ∏ p ∈ s, ((p : ℝ) + 1) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton q =>
    intro _
    simp only [prod_singleton]
    constructor
    · nlinarith
    · exact le_rfl
  | cons q s hq hs ih =>
    intro h2
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast h2 q (mem_cons_self q s)
    have hs2 : ∀ p ∈ s, 2 ≤ p := fun p hp => h2 p (mem_cons_of_mem hp)
    have hs2' : ∀ p ∈ s, (2 : ℝ) ≤ p := fun p hp => by exact_mod_cast hs2 p hp
    obtain ⟨ih1, ih2⟩ := ih hs2
    have hX : 0 ≤ ∏ p ∈ s, ((p : ℝ) - 1) :=
      prod_nonneg fun p hp => by linarith [hs2' p hp]
    have hXY : ∏ p ∈ s, ((p : ℝ) - 1) ≤ ∏ p ∈ s, ((p : ℝ) + 1) :=
      prod_le_prod₀ (fun p hp => by linarith [hs2' p hp]) (fun p _ => by linarith)
    have hr : 1 ≤ ∏ p ∈ s, (p : ℝ) := one_le_prod₀ fun p hp => by linarith [hs2' p hp]
    rw [prod_cons, prod_cons, prod_cons]
    generalize ∏ p ∈ s, ((p : ℝ) - 1) = X at *
    generalize ∏ p ∈ s, ((p : ℝ) + 1) = Y at *
    generalize ∏ p ∈ s, (p : ℝ) = r at *
    have hY : 0 ≤ Y := by linarith
    constructor
    · have e1 := mul_le_mul_of_nonneg_left ih1 (sq_nonneg (q : ℝ))
      have e2 : 0 ≤ Y * (Y - X) := mul_nonneg hY (by linarith)
      have e3 : 0 ≤ (2 * (q : ℝ) - 1) * Y ^ 2 := mul_nonneg (by linarith) (sq_nonneg Y)
      have e4 : 0 ≤ ((q : ℝ) - 1) * (2 * q * r - q - 1) := mul_nonneg (by linarith) (by nlinarith)
      nlinarith [e1, e2, e3, e4]
    · have e1 := mul_le_mul_of_nonneg_left ih2 (by linarith : (0 : ℝ) ≤ q + 1)
      nlinarith [e1]

/-- The real-number inequality once `φ`, `ψ`, `n` are written through the prime factors. -/
theorem pps_real (a b c N m X Y r : ℝ) (j : ℕ) (ha : a = m * X) (hb : b = m * Y)
    (hN : N = m * r) (hX : 0 ≤ X) (hm : 1 ≤ m) (hr : 1 ≤ r) (hbc : b ≤ c)
    (h1 : 3 * r ^ 2 + 2 * r - 1 ≤ 2 * X * Y + Y ^ 2) (h2 : r + 1 ≤ Y) :
    a ^ (j + 1) * b ^ (j + 1) + a ^ (j + 1) * c ^ (j + 1) + b ^ (j + 1) * c ^ (j + 1) ≥
      2 * (N ^ 2 - 1) ^ (j + 1) + (N + 1) ^ (2 * (j + 1)) := by
  subst ha hb hN
  have hm0 : 0 ≤ m := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hmr : 1 ≤ m * r := one_le_mul_of_one_le_of_one_le hm hr
  have hb1 : m * r + 1 ≤ m * Y := by nlinarith [mul_le_mul_of_nonneg_left h2 hm0]
  have hc1 : m * r + 1 ≤ c := le_trans hb1 hbc
  have hx1 : (m * r + 1) ^ 2 ≤ (m * Y) * c := by
    nlinarith [mul_le_mul hb1 hc1 (by linarith) (mul_nonneg hm0 hY0)]
  have hS : (m * r + 1) ^ 2 + 2 * ((m * r) ^ 2 - 1) ≤ (m * Y) * c + (m * X) * c + (m * X) * (m * Y) := by
    have e1 : (m * X) * (m * Y) ≤ (m * X) * c := mul_le_mul_of_nonneg_left hbc (mul_nonneg hm0 hX)
    have e2 : (m * Y) * (m * Y) ≤ (m * Y) * c := mul_le_mul_of_nonneg_left hbc (mul_nonneg hm0 hY0)
    have e3 : m ^ 2 * (3 * r ^ 2 + 2 * r - 1) ≤ m ^ 2 * (2 * X * Y + Y ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg m)
    have e4 : 0 ≤ (m - 1) * (2 * m * r - m - 1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith [e1, e2, e3, e4]
  have key := pps_key ((m * Y) * c) ((m * X) * c) ((m * X) * (m * Y)) ((m * r) ^ 2 - 1)
    ((m * r + 1) ^ 2) j (by nlinarith) (by nlinarith) hx1 (by linarith)
    (mul_nonneg (mul_nonneg hm0 hX) (by linarith)) (mul_nonneg (mul_nonneg hm0 hX) (mul_nonneg hm0 hY0))
  rw [← mul_pow, ← mul_pow, ← mul_pow, pow_mul]
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn k hk
  dsimp only
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hn0 : n ≠ 0 := by omega
  have hP2 : ∀ p ∈ n.primeFactors, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hpos : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
  have core := pps_core n.primeFactors (Nat.nonempty_primeFactors.mpr (by omega)) hP2
  apply pps_real _ _ _ _ (∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p - 1))
    (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) (∏ p ∈ n.primeFactors, ((p : ℝ) + 1))
    (∏ p ∈ n.primeFactors, (p : ℝ)) j
  · rw [Nat.totient_eq_prod_factorization hn0, Nat.prod_factorization_eq_prod_primeFactors,
      Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have h1 : 1 ≤ p := by have := hP2 p hp; omega
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1, Nat.cast_one]
  · rw [Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    push_cast
    ring
  · have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Nat.prod_factorization_eq_prod_primeFactors] at h
    conv_lhs => rw [← h]
    rw [Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel (hpos p hp)]
  · exact prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hP2 p hp
      linarith
  · refine one_le_prod₀ fun p hp => one_le_pow₀ ?_
    have : (2 : ℝ) ≤ p := by exact_mod_cast hP2 p hp
    linarith
  · exact one_le_prod₀ fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hP2 p hp
      linarith
  · have hle : (∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p + 1)) ≤
        ArithmeticFunction.sigma 1 n := by
      rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
        ArithmeticFunction.isMultiplicative_sigma hn0, Nat.prod_factorization_eq_prod_primeFactors]
      refine prod_le_prod fun p hp => ?_
      rw [ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
      obtain ⟨d, hd⟩ : ∃ d, n.factorization p = d + 1 := ⟨n.factorization p - 1, by
        have := hpos p hp; omega⟩
      rw [hd, Nat.add_sub_cancel, sum_range_succ, sum_range_succ, pow_succ p d]
      nlinarith [Nat.zero_le (∑ x ∈ range d, p ^ x)]
    exact_mod_cast hle
  · exact core.1
  · exact core.2
