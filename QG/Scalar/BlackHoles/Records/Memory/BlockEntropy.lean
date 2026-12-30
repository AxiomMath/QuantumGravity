import QG.Scalar.BlackHoles.Records.Memory.Mixture

/-! The binary entropy upper bound is attained when a projection distinguishes the branches. -/

noncomputable section
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Records
open QG.ScalarModel QG.Recognition

variable {H : Hilbert}

theorem projectionEv {P : Op H} (hP : IsStarProjection P) (x : H.E) :
    ev x P = ((‖P x‖ ^ 2 : ℝ) : ℂ) := by
  have hP₂ : P (P x) = P x := DFunLike.congr_fun hP.isIdempotentElem.eq x
  calc
    ev x P = ⟪x, P (P x)⟫_ℂ := by rw [hP₂]; rfl
    _ = ⟪P x, P x⟫_ℂ := (hP.isSelfAdjoint.isSymmetric x (P x)).symm
    _ = _ := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]

private theorem projection_zero_of_square_sum {ι : Type} [Fintype ι] {P : Op H}
    (hP : IsStarProjection P) (w : ι → H.E) (h : (∑ i, ev (w i) P) = 0) (i : ι) :
    P (w i) = 0 := by
  simp only [projectionEv hP] at h
  have hm := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hm
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖P (w j)‖)).mp hm
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hz i (Finset.mem_univ i)))

/-- A projection that reads zero on one branch and one on the other makes the mixture entropy exact. -/
theorem entropy_mixture_orthogonal [FiniteDimensional ℂ H.E] {ρ σ τ : State H} {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ T, τ.read T = ((1 - p : ℝ) : ℂ) * ρ.read T + (p : ℂ) * σ.read T)
    (P : Op H) (hP : IsStarProjection P) (hρ : ρ.read P = 0) (hσ : σ.read P = 1) :
    entropy τ = p * entropy σ + (1 - p) * entropy ρ + (entropyWeight p + entropyWeight (1 - p)) := by
  obtain ⟨w, hm, hw, he, hbranches, hwithin⟩ := finiteBinarySquares ρ σ hp
  have hker := projection_zero_of_square_sum hP (fun i => w (.inl i)) (by
    rw [(hbranches P).1, hρ, mul_zero])
  have hσ' : σ.read (1 - P) = 0 := by
    change readFunctional σ (1 - P) = 0
    rw [map_sub]
    change σ.read 1 - σ.read P = 0
    rw [readOne, hσ, sub_self]
  have hcomp := projection_zero_of_square_sum hP.one_sub (fun i => w (.inr i)) (by
    rw [(hbranches (1 - P)).2, hσ', mul_zero])
  have hrange (j : Fin (Module.finrank ℂ H.E)) : P (w (.inr j)) = w (.inr j) := by
    have hj := hcomp j
    change w (.inr j) - P (w (.inr j)) = 0 at hj
    exact (sub_eq_zero.mp hj).symm
  have hcross (i j : Fin (Module.finrank ℂ H.E)) : ⟪w (.inl i), w (.inr j)⟫_ℂ = 0 := by
    calc
      _ = ⟪w (.inl i), P (w (.inr j))⟫_ℂ := by rw [hrange j]
      _ = ⟪P (w (.inl i)), w (.inr j)⟫_ℂ := (hP.isSelfAdjoint.isSymmetric _ _).symm
      _ = 0 := by rw [hker i, inner_zero_left]
  have hortho (i j) (hij : i ≠ j) : ⟪w i, w j⟫_ℂ = 0 := by
    rcases i with i | i <;> rcases j with j | j
    · exact (hwithin i j (fun hij' => hij (congrArg Sum.inl hij'))).1
    · exact hcross i j
    · exact inner_eq_zero_symm.mp (hcross j i)
    · exact (hwithin i j (fun hij' => hij (congrArg Sum.inr hij'))).2
  let e := (Fintype.equivFin (Sum (Fin (Module.finrank ℂ H.E)) (Fin (Module.finrank ℂ H.E)))).symm
  have hlo := entropy_lower_of_orthogonal_squares τ (w ∘ e)
    (fun i j hij => hortho (e i) (e j) (fun h' => hij (e.injective h')))
    ((e.sum_comp (fun i => ‖w i‖ ^ 2)).trans hm)
    (fun T => ((h T).trans (hw T).symm).trans (e.sum_comp (fun i => ev (w i) T)).symm)
  change ENNReal.ofReal (∑ i, entropyWeight (‖w (e i)‖ ^ 2)) ≤ vonNeumann τ at hlo
  rw [e.sum_comp (fun i => entropyWeight (‖w i‖ ^ 2)), he, (finiteEntropy τ).2.2] at hlo
  exact le_antisymm (entropy_mixture hp h).2
    ((ENNReal.ofReal_le_ofReal_iff (finiteEntropy τ).2.1).mp hlo)

end QG.Scalar.Records
