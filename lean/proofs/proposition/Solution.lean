import Target

open Polynomial

theorem GyH.ev (m r : ℕ) (g : Fin m → ℝ[X]) :
    MvPolynomial.eval g (MvPolynomial.hsymm (Fin m) ℝ[X] r) =
      ∑ s : Sym (Fin m) r, ((s : Multiset (Fin m)).map g).prod := by
  simp [MvPolynomial.hsymm, map_sum, map_multiset_prod, Multiset.map_map]

theorem GyH.s11 (g : Fin 1 → ℝ[X]) :
    ∑ s : Sym (Fin 1) 1, ((s : Multiset (Fin 1)).map g).prod = g 0 := by
  rw [show (Finset.univ : Finset (Sym (Fin 1) 1)) = {Sym.mk {0} (by simp)} by decide, Finset.sum_singleton]
  simp

theorem GyH.s12 (g : Fin 1 → ℝ[X]) :
    ∑ s : Sym (Fin 1) 2, ((s : Multiset (Fin 1)).map g).prod = g 0 * g 0 := by
  rw [show (Finset.univ : Finset (Sym (Fin 1) 2)) = {Sym.mk {0, 0} (by simp)} by decide, Finset.sum_singleton]
  simp

theorem GyH.s21 (g : Fin 2 → ℝ[X]) :
    ∑ s : Sym (Fin 2) 1, ((s : Multiset (Fin 2)).map g).prod = g 0 + g 1 := by
  rw [show (Finset.univ : Finset (Sym (Fin 2) 1)) = {Sym.mk {0} (by simp), Sym.mk {1} (by simp)} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp

theorem GyH.s22 (g : Fin 2 → ℝ[X]) :
    ∑ s : Sym (Fin 2) 2, ((s : Multiset (Fin 2)).map g).prod = g 0 * g 0 + g 0 * g 1 + g 1 * g 1 := by
  rw [show (Finset.univ : Finset (Sym (Fin 2) 2)) =
      {Sym.mk {0, 0} (by simp), Sym.mk {0, 1} (by simp), Sym.mk {1, 1} (by simp)} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [add_assoc]

theorem GyH.s31 (g : Fin 3 → ℝ[X]) :
    ∑ s : Sym (Fin 3) 1, ((s : Multiset (Fin 3)).map g).prod = g 0 + g 1 + g 2 := by
  rw [show (Finset.univ : Finset (Sym (Fin 3) 1)) = {Sym.mk {0} (by simp), Sym.mk {1} (by simp), Sym.mk {2} (by simp)} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [add_assoc]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro H
  have h := H 3 2 1 (by norm_num) (by norm_num) (by norm_num)
  dsimp only [Nat.reduceSub, Nat.reduceAdd] at h
  simp only [GyH.ev, GyH.s11, GyH.s12, GyH.s21, GyH.s22, GyH.s31] at h
  have key : ∃ F : ℝ[X], F = 2 * X ^ 4 + 4 * X ^ 6 + 3 * X ^ 8 + X ^ 10 ∧
      ∀ k : ℕ, 1 ≤ k → k < F.natDegree → F.coeff (k - 1) * F.coeff (k + 1) ≤ F.coeff k ^ 2 := by
    refine ⟨_, ?_, h⟩
    simp [Finset.sum_range_succ]
    ring
  obtain ⟨F, rfl, hF⟩ := key
  have c4 : (2 * X ^ 4 + 4 * X ^ 6 + 3 * X ^ 8 + X ^ 10 : ℝ[X]).coeff 4 = 2 := by
    simp [coeff_X_pow, coeff_ofNat_mul]
  have c5 : (2 * X ^ 4 + 4 * X ^ 6 + 3 * X ^ 8 + X ^ 10 : ℝ[X]).coeff 5 = 0 := by
    simp [coeff_X_pow, coeff_ofNat_mul]
  have c6 : (2 * X ^ 4 + 4 * X ^ 6 + 3 * X ^ 8 + X ^ 10 : ℝ[X]).coeff 6 = 4 := by
    simp [coeff_X_pow, coeff_ofNat_mul]
  have c10 : (2 * X ^ 4 + 4 * X ^ 6 + 3 * X ^ 8 + X ^ 10 : ℝ[X]).coeff 10 = 1 := by
    simp [coeff_X_pow, coeff_ofNat_mul]
  have hdeg : 10 ≤ (2 * X ^ 4 + 4 * X ^ 6 + 3 * X ^ 8 + X ^ 10 : ℝ[X]).natDegree :=
    le_natDegree_of_ne_zero (by rw [c10]; norm_num)
  have := hF 5 (by norm_num) (by omega)
  rw [show 5 - 1 = 4 from rfl, show 5 + 1 = 6 from rfl, c4, c5, c6] at this
  norm_num at this
