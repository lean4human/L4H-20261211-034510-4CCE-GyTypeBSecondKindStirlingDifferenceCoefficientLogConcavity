import Mathlib

def wishpool_target_prop : Prop :=
  let x : ℕ → Polynomial ℝ := fun i =>
    Finset.sum (Finset.range (i + 1))
      (fun d => (Polynomial.X : Polynomial ℝ) ^ (2 * d))
  let h : ℕ → ℕ → Polynomial ℝ := fun m r =>
    MvPolynomial.eval (fun i : Fin m => x (i.val + 1))
      (MvPolynomial.hsymm (Fin m) (Polynomial ℝ) r)
  ∀ n p j : ℕ, 1 ≤ j → j ≤ p → p ≤ n →
    let f := h p (n - p) * h j (p - j) * h (j + 1) (n - j) -
      h (p + 1) (n - p) * h (j + 1) (p - j) * h j (n - j)
    ∀ k : ℕ, 1 ≤ k → k < f.natDegree →
      f.coeff (k - 1) * f.coeff (k + 1) ≤ f.coeff k ^ 2
