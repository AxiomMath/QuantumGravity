import QG.Scalar.BlackHoles.Records.Memory.JoinMountedMean
import QG.Scalar.BlackHoles.Records.Memory.Roots

/-! Removing a prompt subspace from a transported positive heat form. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel Witness Recognition

variable {H : Hilbert} [FiniteDimensional ℂ H.E]

private def promptImage (P : Submodule ℂ H.E) (S : Op H) : Submodule ℂ H.E :=
  P.map S.toLinearMap

/-- Remove the component along the image of the prompt under the heat factor. -/
def promptResidual (P : Submodule ℂ H.E) (S : Op H) : Op H :=
  (promptImage P S)ᗮ.starProjection.comp S

/-- The positive Schur complement of the prompt directions in the heat
form with square root `S`. -/
def promptSchurPrice (P : Submodule ℂ H.E) (S : Op H) : Op H :=
  (promptResidual P S).adjoint.comp (promptResidual P S)

theorem promptSchurPrice_nonneg (P : Submodule ℂ H.E) (S : Op H) :
    0 ≤ promptSchurPrice P S :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self _)

theorem promptSchurPrice_form (P : Submodule ℂ H.E) (S : Op H) (v : H.E) :
    (⟪v, promptSchurPrice P S v⟫_ℂ).re = ‖promptResidual P S v‖ ^ 2 := by
  rw [promptSchurPrice, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (promptResidual P S v)

/-- The prompt price vanishes on the full common prompt subspace. -/
theorem promptSchurPrice_eq_zero (P : Submodule ℂ H.E) (S : Op H) {v : H.E} (hv : v ∈ P) :
    promptSchurPrice P S v = 0 := by
  have hs : S v ∈ promptImage P S := ⟨v, hv, rfl⟩
  have he : promptResidual P S v = 0 := by
    change (promptImage P S)ᗮ.starProjection (S v) = 0
    rw [Submodule.starProjection_apply_eq_zero_iff]
    exact (promptImage P S).le_orthogonal_orthogonal hs
  rw [promptSchurPrice, ContinuousLinearMap.comp_apply, he, map_zero]

private theorem promptSchurPrice_adjoint_apply (P : Submodule ℂ H.E) (S : Op H) (v : H.E) :
    promptSchurPrice P S v = S.adjoint (promptResidual P S v) := by
  let Q := (promptImage P S)ᗮ
  have hQ : Q.starProjection.adjoint = Q.starProjection :=
    isSelfAdjoint_starProjection _
  change (Q.starProjection.comp S).adjoint (Q.starProjection (S v)) = _
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, hQ,
    Q.starProjection_mem_subspace_eq_self ⟨_, Q.starProjection_apply_mem _⟩]
  rfl

/-- Removing the prompt lowers the transported heat operator in positive
order on the whole one-particle space. -/
theorem promptSchurPrice_le (P : Submodule ℂ H.E) (S : Op H) :
    promptSchurPrice P S ≤ S.adjoint.comp S := by
  let Q := promptImage P S
  let D := Q.starProjection.comp S
  have hQ : Q.starProjection.adjoint = Q.starProjection := isSelfAdjoint_starProjection _
  have hD : S.adjoint.comp S - promptSchurPrice P S = D.adjoint.comp D := by
    apply ContinuousLinearMap.ext
    intro v
    rw [sub_apply, ContinuousLinearMap.comp_apply, promptSchurPrice_adjoint_apply,
      ← map_sub]
    change S.adjoint (S v - Qᗮ.starProjection (S v)) =
      (Q.starProjection.comp S).adjoint (Q.starProjection (S v))
    rw [Q.starProjection_orthogonal_val, sub_sub_cancel, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply, hQ,
      Q.starProjection_mem_subspace_eq_self ⟨_, Q.starProjection_apply_mem _⟩]
  rw [← sub_nonneg, hD]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self _)

/-- The quadratic form of the prompt-free price is bounded by the full
supplied heat form on every vector. -/
theorem promptSchurPrice_form_le (P : Submodule ℂ H.E) (S : Op H) (v : H.E) :
    (⟪v, promptSchurPrice P S v⟫_ℂ).re ≤ (⟪v, S.adjoint (S v)⟫_ℂ).re := by
  rw [promptSchurPrice_form, ContinuousLinearMap.adjoint_inner_right]
  change _ ≤ RCLike.re ⟪S v, S v⟫_ℂ
  rw [inner_self_eq_norm_sq]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact (promptImage P S)ᗮ.norm_starProjection_apply_le (S v)

private theorem exists_promptResidual_preimage (P : Submodule ℂ H.E) (S : Op H) (v : H.E) :
    ∃ p ∈ P, promptResidual P S v = S (v - p) := by
  let Q := promptImage P S
  have hmem : Q.starProjection (S v) ∈ Q := Q.starProjection_apply_mem _
  obtain ⟨p, hp, hSp⟩ := hmem
  change S p = Q.starProjection (S v) at hSp
  exact ⟨p, hp, by
    change Qᗮ.starProjection (S v) = _
    rw [Q.starProjection_orthogonal_val, ← hSp, map_sub]⟩

/-- The pricing complement has a unit gap when the original heat form
does. This applies on the orthogonal complement of the same prompt space. -/
theorem promptSchurPrice_form_ge (P : Submodule ℂ H.E) (S : Op H)
    (hS : ∀ v, ‖v‖ ≤ ‖S v‖) {v : H.E} (hv : v ∈ Pᗮ) :
    ‖v‖ ^ 2 ≤ (⟪v, promptSchurPrice P S v⟫_ℂ).re := by
  obtain ⟨p, hp, he⟩ := exists_promptResidual_preimage P S v
  have hproj : Pᗮ.starProjection (v - p) = v := by
    have hzero : Pᗮ.starProjection p = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff]
      exact P.le_orthogonal_orthogonal hp
    rw [map_sub, Pᗮ.starProjection_mem_subspace_eq_self ⟨v, hv⟩, hzero, sub_zero]
  have hvnorm : ‖v‖ ≤ ‖v - p‖ := by
    calc
      ‖v‖ = ‖Pᗮ.starProjection (v - p)‖ := congrArg norm hproj.symm
      _ ≤ _ := Pᗮ.norm_starProjection_apply_le _
  rw [promptSchurPrice_form, he]
  exact pow_le_pow_left₀ (norm_nonneg _) (hvnorm.trans (hS _)) 2

/-- For a coercive heat factor the kernel is exactly the supplied prompt. -/
theorem promptSchurPrice_eq_zero_iff (P : Submodule ℂ H.E) (S : Op H)
    (hS : ∀ v, ‖v‖ ≤ ‖S v‖) (v : H.E) : promptSchurPrice P S v = 0 ↔ v ∈ P := by
  refine ⟨fun hv => ?_, promptSchurPrice_eq_zero P S⟩
  obtain ⟨p, hp, hr⟩ := exists_promptResidual_preimage P S v
  have hz := promptSchurPrice_form P S v
  rw [hv, inner_zero_right, Complex.zero_re, hr] at hz
  have hnorm : ‖S (v - p)‖ = 0 := by nlinarith [norm_nonneg (S (v - p))]
  have he : v = p := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ((hS _).trans_eq hnorm) (norm_nonneg _)))
  exact he ▸ hp

omit [FiniteDimensional ℂ H.E] in
/-- Use the positive square root of the full transported one-particle
heat operator as the Schur factor. -/
theorem promptHeatFactor (W : Op H) (hW : 1 ≤ W) :
    let S := CFC.sqrt W
    S.adjoint.comp S = W ∧ ∀ v, ‖v‖ ≤ ‖S v‖ := by
  let S := CFC.sqrt W
  have hWpos : 0 ≤ W := zero_le_one.trans hW
  have hS : S.adjoint = S := (CFC.sqrt_nonneg W).isSelfAdjoint.adjoint_eq
  have hs : S.adjoint.comp S = W := by
    rw [hS]
    change S * S = W
    exact CFC.sqrt_mul_sqrt_self W hWpos
  refine ⟨hs, fun v => ?_⟩
  have hv := (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hW)).inner_nonneg_right v
  have hv' := (Complex.nonneg_iff.mp hv).1
  have hsq : (⟪v, v⟫_ℂ).re ≤ (⟪v, W v⟫_ℂ).re := by
    rw [sub_apply, show (1 : Op H) v = v from rfl, inner_sub_right, Complex.sub_re] at hv'
    exact sub_nonneg.mp hv'
  have hbound : ‖v‖ ^ 2 ≤ ‖S v‖ ^ 2 := by
    rw [← hs, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right] at hsq
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm.le.trans
      (hsq.trans_eq (inner_self_eq_norm_sq (𝕜 := ℂ) (S v)))
  exact le_of_sq_le_sq hbound (norm_nonneg _)

/-- The inverse heat form on a unit priced eigenvector equals the inverse
of its Schur eigenvalue. The inverse is that of the full transported form. -/
theorem promptSchurPrice_inverse (P : Submodule ℂ H.E) (S W_inv : Op H)
    (hW : ∀ v, W_inv (S.adjoint (S v)) = v) {v : H.E} (hv : v ∈ Pᗮ)
    (hnorm : ‖v‖ = 1) {l : ℝ} (hl : 0 < l)
    (he : promptSchurPrice P S v = (l : ℂ) • v) :
    (⟪v, W_inv v⟫_ℂ).re = l⁻¹ := by
  obtain ⟨p, hp, hres⟩ := exists_promptResidual_preimage P S v
  have hWv := congrArg W_inv he
  rw [promptSchurPrice_adjoint_apply, hres, hW, map_smul] at hWv
  have hvp : ⟪v, p⟫_ℂ = 0 := (P.mem_orthogonal' v).mp hv p hp
  have hInner := congrArg (fun w => (⟪v, w⟫_ℂ).re) hWv
  have hn : (⟪v, v⟫_ℂ).re = 1 := by
    change RCLike.re ⟪v, v⟫_ℂ = 1
    rw [inner_self_eq_norm_sq, hnorm, one_pow]
  simp only [inner_sub_right, hvp, sub_zero, hn, inner_smul_right, Complex.re_ofReal_mul] at hInner
  rw [← one_div, eq_div_iff hl.ne', mul_comm]
  exact hInner.symm

/-- A heat trace comparison from inverse spectral overlaps. The factor four
comes from testing the overlap mass at one half of its inverse mean. -/
theorem inverseHeatTrace_four_le {I K : Type} [Fintype I] [Fintype K]
    (m : I → ℝ) (w : K → ℝ) (a : I → K → ℝ)
    (hm : ∀ i, 1 ≤ m i) (hw : ∀ j, 1 ≤ w j)
    (hnonneg : ∀ i j, 0 ≤ a i j) (hrow : ∀ i, ∑ j, a i j = 1)
    (hcol : ∀ j, ∑ i, a i j ≤ 1)
    (hinv : ∀ i, (∑ j, a i j / w j) = (m i)⁻¹)
    {β : ℝ} (hβ : 1 ≤ β) :
    (∑ i, Real.exp (-(4 * β * m i))) ≤ ∑ j, Real.exp (-(β * w j)) := by
  have hpoint (i : I) : Real.exp (-(4 * β * m i)) ≤
      ∑ j, a i j * Real.exp (-(β * w j)) := by
    let L := Finset.univ.filter (fun j => w j ≤ 2 * m i)
    let q := ∑ j ∈ L, a i j
    have hmpos : 0 < m i := zero_lt_one.trans_le (hm i)
    have hm2pos : 0 < 2 * m i := mul_pos (by norm_num) hmpos
    have hh : (m i)⁻¹ ≤ q + (2 * m i)⁻¹ := by
      rw [← hinv]
      calc
        _ ≤ ∑ j, ((if w j ≤ 2 * m i then a i j else 0) + a i j / (2 * m i)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hj : w j ≤ 2 * m i
          · rw [ite_eq_left hj]
            exact (div_le_self (hnonneg i j) (hw j)).trans
              (le_add_of_nonneg_right (div_nonneg (hnonneg i j) hm2pos.le))
          · rw [ite_eq_right hj, zero_add]
            exact div_le_div_of_nonneg_left (hnonneg i j) hm2pos (le_of_not_ge hj)
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_div, hrow, one_div]
    have hmass : (2 * m i)⁻¹ ≤ q := by
      have hs : (m i)⁻¹ = (2 * m i)⁻¹ + (2 * m i)⁻¹ := by
        field_simp
        norm_num
      linarith only [hh, hs]
    have hx : 2 * m i ≤ Real.exp (2 * β * m i) := by
      have hc : 2 * m i ≤ 2 * β * m i := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hβ) hmpos.le]
      exact hc.trans (by linarith [Real.add_one_le_exp (2 * β * m i)])
    have hsmall : Real.exp (-(2 * β * m i)) ≤ (2 * m i)⁻¹ := by
      rw [Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos _) hm2pos).mpr hx
    calc
      _ = Real.exp (-(2 * β * m i)) * Real.exp (-(2 * β * m i)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ q * Real.exp (-(2 * β * m i)) :=
        mul_le_mul_of_nonneg_right (hsmall.trans hmass) (Real.exp_nonneg _)
      _ ≤ ∑ j ∈ L, a i j * Real.exp (-(β * w j)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (Real.exp_monotone ?_) (hnonneg i j)
        have hj' := (Finset.mem_filter.mp hj).2
        nlinarith [mul_nonneg (sub_nonneg.mpr hj') (zero_le_one.trans hβ)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => mul_nonneg (hnonneg i j) (Real.exp_nonneg _))
  calc
    _ ≤ ∑ i, ∑ j, a i j * Real.exp (-(β * w j)) := Finset.sum_le_sum fun i _ => hpoint i
    _ = ∑ j, (∑ i, a i j) * Real.exp (-(β * w j)) := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcol j) (Real.exp_nonneg _)

/-- The orthonormal eigenvectors of the priced complement have a bounded
heat trace in terms of the original transported heat eigenvalues. -/
theorem promptSchurPrice_heatTrace {I K : Type} [Fintype I] [Fintype K]
    (P : Submodule ℂ H.E) (S W_inv : Op H) (hS : ∀ v, ‖v‖ ≤ ‖S v‖)
    (hW : ∀ v, W_inv (S.adjoint (S v)) = v)
    (u : I → H.E) (hu : Orthonormal ℂ u) (horth : ∀ i, u i ∈ Pᗮ)
    (b : OrthonormalBasis K ℂ H.E) (m : I → ℝ) (w : K → ℝ) (hw : ∀ j, 1 ≤ w j)
    (hSchur : ∀ i, promptSchurPrice P S (u i) = (m i : ℂ) • u i)
    (hSpectral : ∀ j, W_inv (b j) = ((w j)⁻¹ : ℂ) • b j)
    {β : ℝ} (hβ : 1 ≤ β) :
    (∑ i, Real.exp (-(4 * β * m i))) ≤ ∑ j, Real.exp (-(β * w j)) := by
  let a (i : I) (j : K) := ‖⟪b j, u i⟫_ℂ‖ ^ 2
  have huInner (i : I) : (⟪u i, u i⟫_ℂ).re = 1 := by
    change RCLike.re ⟪u i, u i⟫_ℂ = 1
    rw [inner_self_eq_norm_sq, hu.1, one_pow]
  have hm (i : I) : 1 ≤ m i := by
    have hq := promptSchurPrice_form_ge P S hS (horth i)
    rwa [hSchur, hu.1, one_pow, inner_smul_right, Complex.re_ofReal_mul, huInner, mul_one] at hq
  have hinv (i : I) : (∑ j, a i j / w j) = (m i)⁻¹ := by
    rw [← promptSchurPrice_inverse P S W_inv hW (horth i) (hu.1 i)
      (zero_lt_one.trans_le (hm i)) (hSchur i)]
    have he : W_inv (u i) = ∑ j, (⟪b j, u i⟫_ℂ * ((w j)⁻¹ : ℂ)) • b j := by
      calc
        _ = W_inv (∑ j, ⟪b j, u i⟫_ℂ • b j) := congrArg W_inv (b.sum_repr' (u i)).symm
        _ = _ := by simp only [map_sum, map_smul, hSpectral, smul_smul]
    rw [he, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, mul_right_comm, ← inner_conj_symm (u i) (b j),
      Complex.mul_conj', mul_comm, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    simp [a, div_eq_mul_inv, mul_comm]
  apply inverseHeatTrace_four_le m w a hm hw (fun _ _ => sq_nonneg _) ?_ ?_ hinv hβ
  · intro i
    change (∑ j, ‖⟪b j, u i⟫_ℂ‖ ^ 2) = 1
    rw [b.sum_sq_norm_inner_right, hu.1, one_pow]
  · intro j
    change (∑ i, ‖⟪b j, u i⟫_ℂ‖ ^ 2) ≤ 1
    simpa only [b.norm_eq_one, one_pow, norm_inner_symm (b j)] using
      hu.sum_inner_products_le (s := Finset.univ) (b j)

end QG.Scalar.Records
