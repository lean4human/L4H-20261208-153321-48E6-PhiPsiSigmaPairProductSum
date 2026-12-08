import Mathlib

def wishpool_target_prop : Prop := (
∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, 1 ≤ k →
  let a : ℝ := Nat.totient n
  let b : ℝ := (n.primeFactors.prod (fun p => p ^ (n.factorization p - 1) * (p + 1)) : ℕ)
  let c : ℝ := ArithmeticFunction.sigma 1 n
  let N : ℝ := n
  a ^ k * b ^ k + a ^ k * c ^ k + b ^ k * c ^ k ≥ 2 * (N ^ 2 - 1) ^ k + (N + 1) ^ (2 * k)
)
