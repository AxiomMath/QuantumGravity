import QG.Scalar.Measurements.NullFaces.Operators.FaceCombinedCubic
import QG.Scalar.Measurements.NullFaces.Operators.FaceCubicGraphTransfer
import QG.Scalar.Measurements.NullFaces.Operators.FaceOccupationCut

/-! The replacing cubic bound on the actual copied carrier and combined
dyadic cut, with coefficient and Green-pairing hypotheses visible. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Recognition QG.Witness

variable {H Y : Hilbert} {hbar : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}
variable (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
variable (B : Spectrum (faceSelectedFock F u s)) (w : s → ℝ)
  (hB : ∀ t c, B.bounded (wave t) (faceSelectedExp F u s c) =
    faceSelectedExp F u s (faceStepCoordinates w t c))

include hu hOrtho hB in
private theorem faceCubicSelected_nonneg (hw : ∀ i, 0 < w i) (v : (faceSelectedFock F u s).E) :
    ∀ᵐ a ∂B.law v, 0 ≤ a := by
  apply (faceProjection_fixed_ae B measurableSet_Ici v).mp
  let b := faceAuxiliaryOccupationBasis (s := s) F hu hOrtho
  apply b.repr.injective
  apply lp.ext
  funext a
  change b.repr (B.P (Ici 0) v) a = b.repr v a
  rw [faceAuxiliaryOccupation_cut F hu hOrtho B hB measurableSet_Ici]
  exact ite_eq_left (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _)))

include hB in
private theorem faceCubicSelected_cut_zero (D : ℝ) (v : (faceSelectedFock F u s).E)
    (hv : B.P (Iic D) v = v) (a : s → ℕ) (ha : D < faceAuxiliaryLabel w a) :
    (faceAuxiliaryOccupationBasis F hu hOrtho).repr v a = 0 := by
  have hc := faceAuxiliaryOccupation_cut F hu hOrtho B hB (E := Iic D) measurableSet_Iic v a
  rw [hv] at hc
  exact hc.trans (ite_eq_right (not_le_of_gt ha))

include hB in
/-- The lowering coefficient on the original copied energy cut. -/
theorem faceCubicSelected_lower_coeff (hw : ∀ i, 0 < w i) (D : ℝ) (i : s)
    (v : (faceSelectedFock F u s).E) (hv : B.P (Iic D) v = v) (a : s → ℕ) :
    let b := faceAuxiliaryOccupationBasis (s := s) F hu hOrtho
    b.repr (faceAuxiliaryLower b w hw D i v) a =
      faceAuxiliaryLowerCoeff w i a * b.repr v (a + faceAuxiliaryStep i) := by
  dsimp only
  rw [faceAuxiliaryLower_coeff]
  by_cases h : faceAuxiliaryLabel w (a + faceAuxiliaryStep i) ≤ D
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, faceCubicSelected_cut_zero F hu hOrtho B w hB D v hv _ (lt_of_not_ge h), mul_zero]

include hB in
/-- The creation coefficient on the original copied energy cut. -/
theorem faceCubicSelected_create_coeff (hw : ∀ i, 0 < w i) (D R : ℝ) (i : s) (hi : w i ≤ R)
    (v : (faceSelectedFock F u s).E) (hv : B.P (Iic D) v = v) (a : s → ℕ) :
    let b := faceAuxiliaryOccupationBasis (s := s) F hu hOrtho
    b.repr ((faceAuxiliaryLower b w hw (D + R) i).adjoint v) (a + faceAuxiliaryStep i) =
      faceAuxiliaryLowerCoeff w i a * b.repr v a :=
  faceAuxiliaryCreation_cut_coeff _ w hw D R i hi v
    (faceCubicSelected_cut_zero F hu hOrtho B w hB D v hv) a

/-- Putting the third weight into a system slice preserves the bare
oscillator coefficient after pairing with the weighted auxiliary ladder. -/
theorem faceCubicSlice_ladder_coeff {d e : ℕ} (w : s → ℝ) (i : s) (a : s → ℕ)
    (L : Modes d × Modes e → ℂ) (p : Modes d × Modes e) :
    faceCubicSlice (w i) L p * faceAuxiliaryLowerCoeff w i a =
      L p * (Real.sqrt (a i + 1 : ℝ) : ℂ) := by
  have h : (1 + (Real.sqrt (w i))⁻¹ : ℝ) ≠ 0 := by positivity
  simp only [faceCubicSlice, faceAuxiliaryLowerCoeff, faceAuxiliaryLowerWeight,
    Complex.ofReal_mul, Complex.ofReal_inv]
  rw [mul_mul_mul_comm, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast h), one_mul]

private theorem faceCubicSelected_bound (F : Fock H hbar) {ω : Space3 → ℝ}
    (hω : ∀ k, 0 ≤ ω k) (hωPos : ∀ k ≠ 0, 0 < ω k) (hm : Measurable ω)
    (J : Split H (faceSelectedFock F u s) Y) (b : HilbertBasis (s → ℕ) ℂ (faceSelectedFock F u s).E)
    (w : s → ℝ) (hw : ∀ i, 0 < w i) {D R : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R)
    (C : Spectrum Y) {d e : ℕ} (hde : d + e ≤ 2) (L : Bool → s → Modes d × Modes e → ℂ)
    (hL : ∀ j i, AEStronglyMeasurable (L j i) ((dm d).prod (dm e)))
    (hLW : ∀ j i, MemLp (faceWickWeightedKernel ω (faceCubicSlice (w i) (L j i))) 2
      ((dm d).prod (dm e)))
    (g : Bool → s → ℝ) {Fibre Green : ℝ} (hF : 0 ≤ Fibre) (hG : 0 ≤ Green)
    (hFibre : ∀ j i, (∫ p, ‖faceWickWeightedKernel ω (L j i) p‖ ^ 2 ∂(dm d).prod (dm e)) ≤
      Fibre ^ 2 * (g j i) ^ 2)
    (hGreen : ∀ j, ∑ i, (1 + (Real.sqrt (w i))⁻¹) ^ 2 * (g j i) ^ 2 ≤ Green ^ 2) :
    ∃ T : Bool → s → Op H,
      (∀ j i v x, (faceStepEnergy F hm).P (Iic D) x = x →
        ⟪v,T j i x⟫_ℂ = Removal.form (faceFockSectors F)
          (fun _ p => faceCubicSlice (w i) (L j i) p.1) v x) ∧
      let A := fun i => faceAuxiliaryLower b w hw D i
      let Z := fun i => (faceAuxiliaryLower b w hw (D + R) i).adjoint
      let W := (∑ i, J.left.pull (T false i) * J.right.pull (A i)) +
        (∑ i, J.left.pull (T true i) * J.right.pull (Z i))
      ‖W * C.P (Iic D)‖ ≤ (Real.sqrt D + Real.sqrt (D + R)) * (9 * (1 + D) * (Fibre * Green)) := by
  have hs (j : Bool) := faceCombinedCubic_cut_exists F hω hωPos hm J b w hw hD hR C hde
    (L j) (hL j) (hLW j)
  choose T hForm hBound using hs
  refine ⟨T, hForm, ?_⟩
  dsimp only
  have hMass (j : Bool) : Real.sqrt (∑ i, faceCubicSliceMass ω (w i) (L j i)) ≤ Fibre * Green := by
    apply (Real.sqrt_le_sqrt (faceCubicSliceMass_sum_le ω w (L j) (g j) (hFibre j) (hGreen j))).trans_eq
    rw [← mul_pow, Real.sqrt_sq (mul_nonneg hF hG)]
  have hc : 0 ≤ 9 * (1 + D) := by positivity
  have hLow := (hBound false).1.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hMass false) hc) (Real.sqrt_nonneg D))
  have hUp := (hBound true).2.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hMass true) hc) (Real.sqrt_nonneg (D + R)))
  rw [add_mul, add_mul (Real.sqrt D)]
  exact (norm_add_le _ _).trans (add_le_add hLow hUp)

set_option maxHeartbeats 1000000 in
include hB in
/-- If a bounded physical correction has the normal-ordered pairings of
the two supplied cubic kernels on the separate cuts, its norm on the
whole combined cut is bounded by the weighted fibre and Green estimates. -/
theorem faceCubicSelected_cut_bound {ω : Space3 → ℝ}
    (hω : ∀ k, 0 ≤ ω k) (hωPos : ∀ k ≠ 0, 0 < ω k) (hm : Measurable ω)
    (J : Split H (faceSelectedFock F u s) Y)
    (hw : ∀ i, 0 < w i) {D R : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R)
    (C : Spectrum Y) (hC : ∀ x a, C.law (J.pair x a) = faceCombinedLaw (faceStepEnergy F hm) B x a)
    {d e : ℕ} (hde : d + e ≤ 2) (L : Bool → s → Modes d × Modes e → ℂ)
    (hL : ∀ j i, AEStronglyMeasurable (L j i) ((dm d).prod (dm e)))
    (hLW : ∀ j i, MemLp (faceWickWeightedKernel ω (faceCubicSlice (w i) (L j i))) 2
      ((dm d).prod (dm e)))
    (g : Bool → s → ℝ) {Fibre Green : ℝ} (hF : 0 ≤ Fibre) (hG : 0 ≤ Green)
    (hFibre : ∀ j i, (∫ p, ‖faceWickWeightedKernel ω (L j i) p‖ ^ 2 ∂(dm d).prod (dm e)) ≤
      Fibre ^ 2 * (g j i) ^ 2)
    (hGreen : ∀ j, ∑ i, (1 + (Real.sqrt (w i))⁻¹) ^ 2 * (g j i) ^ 2 ≤ Green ^ 2)
    (M : Op Y)
    (hIdentify : ∀ x a, (faceStepEnergy F hm).P (Iic D) x = x → B.P (Iic D) a = a →
      ∀ z v,
      let b := faceAuxiliaryOccupationBasis (s := s) F hu hOrtho
      let f := fun j i =>
        Removal.form (faceFockSectors F) (fun _ p => faceCubicSlice (w i) (L j i) p.1) z x
      ⟪J.pair z v,M (J.pair x a)⟫_ℂ =
        (∑ i, f false i * ⟪v,faceAuxiliaryLower b w hw D i a⟫_ℂ) +
        (∑ i, f true i * ⟪v,(faceAuxiliaryLower b w hw (D + R) i).adjoint a⟫_ℂ)) :
    ‖M * C.P (Iic D)‖ ≤ (Real.sqrt D + Real.sqrt (D + R)) * (9 * (1 + D) * (Fibre * Green)) := by
  let b := faceAuxiliaryOccupationBasis (s := s) F hu hOrtho
  obtain ⟨T, hForm, hW⟩ := faceCubicSelected_bound F hω hωPos hm J b w hw hD hR C hde L hL hLW
    g hF hG hFibre hGreen
  let W : Op Y := (∑ i, J.left.pull (T false i) * J.right.pull (faceAuxiliaryLower b w hw D i)) +
    (∑ i, J.left.pull (T true i) * J.right.pull ((faceAuxiliaryLower b w hw (D + R) i).adjoint))
  have hpair (x : H.E) (a : (faceSelectedFock F u s).E)
      (hx : (faceStepEnergy F hm).P (Iic D) x = x) (ha : B.P (Iic D) a = a)
      (z : H.E) (v : (faceSelectedFock F u s).E) :
      ⟪J.pair z v,M (J.pair x a)⟫_ℂ = ⟪J.pair z v,W (J.pair x a)⟫_ℂ := by
    rw [hIdentify x a hx ha z v]
    simp only [W, b, add_apply, sum_apply, mul_apply_eq_comp, J.second, J.first, inner_add_right,
      inner_sum, J.inner, hForm _ _ _ x hx]
  have he : M * C.P (Iic D) = W * C.P (Iic D) := by
    ext v
    exact faceCombined_cut_eq_of_pair J (faceStepEnergy F hm) B C hC (faceStepLaw_nonneg F hm hω)
      (faceCubicSelected_nonneg F hu hOrtho B w hB hw) D M W hpair _ (faceProjection_idem C measurableSet_Iic v)
  rw [he]
  exact hW


/-- The lowering and creation coefficients of the cubic correction to
(P_{sys}Q_{aux}-Q_{sys}P_{aux}), with the positive Stone sign. The kernel
values for the two white shifts already use the normalized physical (B_>). -/
theorem faceReplacingCubic_quadrature_coefficients (ℏ : ℝ) (BP BQ a aStar : ℂ) :
    (-BP / (2 * (ℏ : ℂ))) * ((a + aStar) / (Real.sqrt 2 : ℂ)) -
      (-BQ / (2 * (ℏ : ℂ))) * ((-Complex.I * (a - aStar)) / (Real.sqrt 2 : ℂ)) =
      (-(BP + Complex.I * BQ) / (2 * (ℏ : ℂ) * (Real.sqrt 2 : ℂ))) * a +
      (-(BP - Complex.I * BQ) / (2 * (ℏ : ℂ) * (Real.sqrt 2 : ℂ))) * aStar := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end QG.Scalar.Laboratory
