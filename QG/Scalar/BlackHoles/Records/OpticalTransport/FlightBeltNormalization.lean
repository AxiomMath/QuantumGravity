import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPacketGram
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Normalize the simultaneous projected physical columns in their own span. -/

noncomputable section
open Filter Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.BH.Driven (Refinement)
open QG.Scalar.Geometry (amplitudeSpace)

private theorem normalizedFlightColumns {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (v : ι → E) {ε : ℝ} (hε : 0 ≤ ε)
    (hG : ∀ i j, ‖⟪v i, v j⟫_ℂ - (if i = j then 1 else 0)‖ ≤ ε)
    (hsmall : (Fintype.card ι : ℝ)^2 * ε < 1) :
    ∃ w : ι → E, Orthonormal ℂ w ∧
      (∀ i, w i ∈ Submodule.span ℂ (range v)) ∧
      (∀ i, ‖w i - v i‖ ≤ (Fintype.card ι : ℝ)^2 * ε) := by
  let b := EuclideanSpace.basisFun ι ℂ
  let V : EuclideanSpace ℂ ι →L[ℂ] E := (b.toBasis.constr ℂ v).toContinuousLinearMap
  let G := (V.adjoint.comp V).toLinearMap
  let D := (Fintype.card ι : ℝ)^2 * ε
  have hD : 0 ≤ D := by positivity
  have hDsmall : D < 1 := hsmall
  have hV (i : ι) : V (b i) = v i := b.toBasis.constr_basis ℂ _ i
  have hsym : G.IsSymmetric := by
    intro x y
    change ⟪V.adjoint (V x), y⟫_ℂ = ⟪x, V.adjoint (V y)⟫_ℂ
    rw [V.adjoint_inner_left, V.adjoint_inner_right]
  let a := hsym.eigenvectorBasis rfl
  let eigenvalue := hsym.eigenvalues rfl
  let s := fun i => Real.sqrt (eigenvalue i)
  have heig (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι))) : G (a i) = (eigenvalue i : ℂ) • a i :=
    hsym.apply_eigenvectorBasis rfl i
  have hform (x : EuclideanSpace ℂ ι) :
      ⟪V x, V x⟫_ℂ - ⟪x,x⟫_ℂ =
        ∑ i, ∑ j, conj (b.repr x i) * (b.repr x j) *
          (⟪v i, v j⟫_ℂ - (if i = j then 1 else 0)) := by
    have hv : V x = ∑ j, b.repr x j • v j := by
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]
      simp only [map_smul, hV]
    rw [hv]
    nth_rw 3 [← b.sum_repr x]
    nth_rw 4 [← b.sum_repr x]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Finset.mul_sum, ← Finset.sum_sub_distrib, orthonormal_iff_ite.mp b.orthonormal]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hform_le (x : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1) :
      ‖⟪V x,V x⟫_ℂ - ⟪x,x⟫_ℂ‖ ≤ D := by
    rw [hform]
    have hcoef (i : ι) : ‖b.repr x i‖ ≤ 1 := by
      have h := PiLp.norm_apply_le (b.repr x) i
      rwa [b.repr.norm_map, hx] at h
    calc
      _ ≤ ∑ i, ‖∑ j, conj (b.repr x i) * (b.repr x j) *
          (⟪v i, v j⟫_ℂ - (if i = j then 1 else 0))‖ := norm_sum_le _ _
      _ ≤ ∑ _ : ι, ∑ _ : ι, ε := by
        refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_conj]
        calc
          _ ≤ (1 * 1) * ε :=
            mul_le_mul (mul_le_mul (hcoef i) (hcoef j) (norm_nonneg _) zero_le_one) (hG i j)
              (norm_nonneg _) (by positivity)
          _ = _ := by ring
      _ = D := by simp only [D, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hinner (i j : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι))) :
      ⟪V (a i), V (a j)⟫_ℂ = (eigenvalue j : ℂ) * if i = j then 1 else 0 := by
    calc
      _ = ⟪a i, G (a j)⟫_ℂ := (V.adjoint_inner_right _ _).symm
      _ = _ := by rw [heig, inner_smul_right, orthonormal_iff_ite.mp a.orthonormal]
  have heigen_dev (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι))) : |eigenvalue i - 1| ≤ D := by
    have h := hform_le (a i) (a.orthonormal.norm_eq_one i)
    rw [hinner i i, ite_eq_left rfl, mul_one, orthonormal_iff_ite.mp a.orthonormal,
      ite_eq_left rfl, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real] at h
    exact h
  have hs (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι))) : 0 < s i :=
    Real.sqrt_pos_of_pos (by linarith [(abs_le.mp (heigen_dev i)).1])
  have hs_dev (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι))) : |1 - s i| ≤ D := by
    have hsq : s i ^ 2 = eigenvalue i :=
      Real.sq_sqrt (by linarith [(abs_le.mp (heigen_dev i)).1])
    calc
      _ ≤ |1 - s i| * (1 + s i) := by nlinarith [abs_nonneg (1 - s i), (hs i).le]
      _ = |eigenvalue i - 1| := by
        rw [← abs_of_nonneg (by positivity : 0 ≤ 1 + s i), ← abs_mul]
        rw [show (1 - s i) * (1 + s i) = -(eigenvalue i - 1) by nlinarith, abs_neg]
      _ ≤ D := heigen_dev i
  let z := fun i => (s i : ℂ)⁻¹ • V (a i)
  have hz : Orthonormal ℂ z := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst j
      have hsq : (s i : ℂ)^2 = (eigenvalue i : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith [(abs_le.mp (heigen_dev i)).1])]
      have hn : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs i).ne'
      simp only [z, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
        hinner, ← hsq]
      field_simp
    · simp only [z, inner_smul_left, inner_smul_right, hinner, ite_eq_right hij, mul_zero]
  let T := a.toBasis.constr ℂ z
  have hT (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι))) : T (a i) = z i :=
    a.toBasis.constr_basis ℂ _ i
  have hTb : T ∘ a.toBasis = z := funext hT
  let W := T.isometryOfOrthonormal (v := a.toBasis) a.orthonormal (hTb.symm ▸ hz)
  have hWT (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι))) : W (a i) = z i := hT i
  have hscale (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι))) : V (a i) = (s i : ℂ) • W (a i) := by
    rw [hWT, show z i = (s i : ℂ)⁻¹ • V (a i) from rfl, smul_inv_smul₀]
    exact Complex.ofReal_ne_zero.mpr (hs i).ne'
  have hmem (x : EuclideanSpace ℂ ι) : V x ∈ Submodule.span ℂ (range v) := by
    nth_rw 1 [← b.sum_repr x]
    rw [map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul, hV]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  refine ⟨W ∘ b, W.orthonormal_comp_iff.mpr b.orthonormal, ?_, ?_⟩
  · intro j
    change W (b j) ∈ _
    rw [← a.sum_repr (b j), map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul, hWT]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hmem (a i)))
  · intro j
    change ‖W (b j) - v j‖ ≤ D
    rw [← hV j]
    let x := b j
    let y : EuclideanSpace ℂ (Fin (Module.finrank ℂ (EuclideanSpace ℂ ι))) :=
      WithLp.toLp 2 (fun i => a.repr x i * ((1 - s i : ℝ) : ℂ))
    have hy (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι))) :
        y i = a.repr x i * ((1 - s i : ℝ) : ℂ) := rfl
    have he : W x - V x = W (a.repr.symm y) := by
      nth_rw 1 [← a.sum_repr x]
      nth_rw 2 [← a.sum_repr x]
      rw [← a.sum_repr_symm y, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_smul, hy, hscale, smul_smul, ← sub_smul, Complex.ofReal_sub,
        Complex.ofReal_one, mul_sub, mul_one]
    change ‖W x - V x‖ ≤ D
    rw [he, W.norm_map, a.repr.symm.norm_map]
    have hx : ‖a.repr x‖ = 1 := (a.repr.norm_map x).trans (b.orthonormal.norm_eq_one j)
    calc
      ‖y‖ ≤ ‖D • a.repr x‖ := by
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hy, PiLp.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hD]
        apply pow_le_pow_left₀ (by positivity)
        rw [mul_comm D, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hs_dev i) (norm_nonneg _)
      _ = D := by rw [norm_smul, Real.norm_of_nonneg hD, hx, mul_one]

/-- At every common eligible date, the same finite physical belt admits
an orthonormal repair in the span of its actual active columns. The cost
is quadratic in the number of selected ports and rapid in the scale. -/
theorem eventually_occupiedBelt_normalize (d : Mesh) (U : Refinement) (B M : ℝ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (O : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR O
        ∀ (c : Constants) (H : Harmonics) (S : Finset t.Port) (q : ℝ),
          (∀ u ∈ S, q ∈ Icc (relayLaunchFirst t u) (L.recv u)) →
          (S.card : ℝ)^2 * (C * R^(-M)) < 1 →
          let f := fun u : S => occupiedBeltLeg c H L hR u q
          ∃ w : S → amplitudeSpace, Orthonormal ℂ w ∧
            (∀ u, w u ∈ Submodule.span ℂ (range f)) ∧
            (∀ u, ‖w u - f u‖ ≤ (S.card : ℝ)^2 * (C * R^(-M))) := by
  obtain ⟨C, hC, h⟩ := eventually_occupiedBelt_column_gram d U B M
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with R h
  intro F s₀ t hR hgap O hmass
  dsimp only
  intro c H S q hS hsmall
  have hG (u v : S) :
      ‖⟪occupiedBeltLeg c H (drivenRoute t U hR O) hR u q,
          occupiedBeltLeg c H (drivenRoute t U hR O) hR v q⟫_ℂ -
        (if u = v then 1 else 0)‖ ≤ C * R^(-M) := by
    have hv := h t hR hgap O hmass c H u v q (hS u u.property) (hS v v.property)
    simpa only [Subtype.coe_inj] using hv
  have hsmall' : (Fintype.card S : ℝ)^2 * (C * R^(-M)) < 1 := by
    simpa only [Fintype.card_coe] using hsmall
  have hnormal := normalizedFlightColumns
    (fun u : S => occupiedBeltLeg c H (drivenRoute t U hR O) hR u q)
    (by positivity : 0 ≤ C * R^(-M)) (fun u v => by
      by_cases he : u = v <;> simpa only [he, ite_true, ite_false] using hG u v) hsmall'
  simpa only [Fintype.card_coe] using hnormal

end QG.Scalar.Records
