import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalSpeedCut
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.RecoilTransform

/-! Physical radial units and date modulation for the travelling cut. -/

noncomputable section

open MeasureTheory Filter QG.ScalarModel
open scoped InnerProductSpace ENNReal ComplexConjugate

namespace QG.Scalar.Microscopic

private abbrev dilatedWave (L : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun k => (Real.sqrt L : ℂ) * f (L * k)

private theorem dilatedWave_memLp {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) : MemLp (dilatedWave L f) 2 volume := by
  have hf' : MemLp f 2 (Measure.map (fun k : ℝ => L • k) volume) := by
    rw [Measure.map_addHaar_smul volume hL.ne']
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact (hf'.comp_of_map (measurable_const_smul L).aemeasurable).const_mul (Real.sqrt L : ℂ)

private def dilationValue {L : ℝ} (hL : 0 < L) (u : LineL2) : LineL2 :=
  (dilatedWave_memLp hL (Lp.memLp u)).toLp _

private theorem dilationValue_ae {L : ℝ} (hL : 0 < L) (u : LineL2) :
    dilationValue hL u =ᵐ[volume] dilatedWave L u :=
  MemLp.coeFn_toLp _

private theorem dilatedWave_congr {L : ℝ} (hL : 0 < L) {f g : ℝ → ℂ}
    (h : f =ᵐ[volume] g) : dilatedWave L f =ᵐ[volume] dilatedWave L g :=
  ((Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hL.ne').ae h).mono
    fun _ he => congrArg ((Real.sqrt L : ℂ) * ·) he

private theorem norm_line_squared (u : LineL2) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
  exact integral_congr_ae (ae_of_all _ fun x => (norm_sq_eq_re_inner (𝕜 := ℂ) (u x)).symm)

private def dilationIsometry {L : ℝ} (hL : 0 < L) : LineL2 →ₗᵢ[ℂ] LineL2 where
  toFun := dilationValue hL
  map_add' u v := by
    apply Lp.ext
    filter_upwards [dilationValue_ae hL (u + v), dilationValue_ae hL u, dilationValue_ae hL v,
      Lp.coeFn_add (dilationValue hL u) (dilationValue hL v), dilatedWave_congr hL (Lp.coeFn_add u v)]
      with k hsum hu hv h₁ h₂
    rw [hsum, h₁, Pi.add_apply, hu, hv, h₂]
    exact mul_add _ _ _
  map_smul' z u := by
    apply Lp.ext
    filter_upwards [dilationValue_ae hL (z • u), dilationValue_ae hL u,
      Lp.coeFn_smul z (dilationValue hL u), dilatedWave_congr hL (Lp.coeFn_smul z u)] with k hzu hu h₁ h₂
    change dilationValue hL (z • u) k = (z • dilationValue hL u) k
    rw [hzu, h₁, Pi.smul_apply, hu, h₂]
    exact mul_left_comm _ _ _
  norm_map' u := by
    change ‖dilationValue hL u‖ = ‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_line_squared, norm_line_squared]
    calc
      _ = ∫ k, ‖dilatedWave L u k‖ ^ 2 :=
        integral_congr_ae ((dilationValue_ae hL u).mono fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
      _ = _ := by
        simp only [dilatedWave, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt hL.le, integral_const_mul]
        change L * (∫ x, ‖u (L • x)‖ ^ 2) = _
        rw [Measure.integral_comp_smul_of_nonneg volume (fun p => ‖u p‖ ^ 2) L (hR := hL.le)]
        simp only [Module.finrank_self, pow_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

private theorem dilationValue_inverse {L : ℝ} (hL : 0 < L) (u : LineL2) :
    dilationValue hL (dilationValue (inv_pos.mpr hL) u) = u := by
  apply Lp.ext
  filter_upwards [dilationValue_ae hL (dilationValue (inv_pos.mpr hL) u),
    dilatedWave_congr hL (dilationValue_ae (inv_pos.mpr hL) u)] with k h₁ h₂
  rw [h₁, h₂]
  simp only [dilatedWave, ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul hL.le,
    mul_inv_cancel₀ hL.ne', Real.sqrt_one, Complex.ofReal_one, one_mul,
    inv_mul_cancel_left₀ hL.ne']

/-- Change from the comoving frequency to the actual Cartesian radius. -/
def lineDilation {L : ℝ} (hL : 0 < L) : Unitary lineHilbert lineHilbert :=
  LinearIsometryEquiv.ofSurjective (dilationIsometry hL) fun u =>
    ⟨dilationValue (inv_pos.mpr hL) u, dilationValue_inverse hL u⟩

theorem lineDilation_ae {L : ℝ} (hL : 0 < L) (u : LineL2) :
    lineDilation hL u =ᵐ[volume] fun k => (Real.sqrt L : ℂ) * u (L * k) :=
  dilationValue_ae hL u

theorem lineDilation_symm_ae {L : ℝ} (hL : 0 < L) (u : LineL2) :
    (lineDilation hL).symm u =ᵐ[volume] fun k => (Real.sqrt L⁻¹ : ℂ) * u (L⁻¹ * k) := by
  rw [show (lineDilation hL).symm u = dilationValue (inv_pos.mpr hL) u from
    (lineDilation hL).symm_apply_eq.mpr ((dilationValue_inverse hL u).symm)]
  exact dilationValue_ae (inv_pos.mpr hL) _

private theorem lineDate_measurable (b : ℝ) : Measurable (fun k : ℝ => cis (-b * k)) := by
  unfold cis
  fun_prop

private theorem lineDate_bound (b k : ℝ) : ‖cis (-b * k)‖ ≤ 1 :=
  (Complex.norm_exp_I_mul_ofReal _).le

/-- The outgoing modulation used on both travelling components. -/
def lineDate (b : ℝ) : Op lineHilbert :=
  lineTaper (lineDate_measurable b) (lineDate_bound b)

theorem lineDate_ae (b : ℝ) (u : LineL2) :
    lineDate b u =ᵐ[volume] fun k => cis (-b * k) * u k :=
  lineTaper_ae (lineDate_measurable b) (lineDate_bound b) u

theorem lineDate_inverse (b : ℝ) (u : LineL2) : lineDate b (lineDate (-b) u) = u := by
  apply Lp.ext
  filter_upwards [lineDate_ae b (lineDate (-b) u), lineDate_ae (-b) u] with k h₁ h₂
  rw [h₁, h₂, ← mul_assoc]
  simp only [cis, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, neg_neg,
    neg_mul, neg_add_cancel, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]

theorem lineDate_adjoint (b : ℝ) : (lineDate b).adjoint = lineDate (-b) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lineDate_ae b v, lineDate_ae (-b) u] with k hv hu
  rw [hv, hu, RCLike.inner_apply', RCLike.inner_apply']
  change conj (cis (-b * k) * v k) * u k = conj (v k) * (cis (-(-b) * k) * u k)
  rw [map_mul, mul_left_comm, mul_assoc]
  congr 2
  unfold cis
  rw [← Complex.exp_conj]
  simp


/-- A line operator whose range consists of zero extensions from the
positive frequencies. -/
def PositiveFrequencyRange (T : Op lineHilbert) : Prop :=
  ∀ u : LineL2, ∀ᵐ k ∂volume, k ≤ 0 → T u k = 0

private theorem date_times_opposite (b : ℝ) : lineDate b * lineDate (-b) = 1 :=
  ContinuousLinearMap.ext (lineDate_inverse b)

/-- Conjugate a line projection by the prescribed travelling phase. -/
def datedLineCut (Q : Op lineHilbert) (b : ℝ) : Op lineHilbert :=
  lineDate b * Q * lineDate (-b)

theorem datedLineCut_project {Q : Op lineHilbert} (hQ : IsStarProjection Q) (b : ℝ) :
    IsStarProjection (datedLineCut Q b) := by
  refine ⟨?_, ?_⟩
  · change datedLineCut Q b * datedLineCut Q b = datedLineCut Q b
    unfold datedLineCut
    have hi : lineDate (-b) * lineDate b = 1 := by simpa only [neg_neg] using date_times_opposite (-b)
    calc
      _ = lineDate b * (Q * ((lineDate (-b) * lineDate b) * Q)) * lineDate (-b) := by
        simp only [mul_assoc]
      _ = _ := by rw [hi, one_mul, hQ.isIdempotentElem.eq]
  · change star (datedLineCut Q b) = datedLineCut Q b
    rw [datedLineCut, star_mul, star_mul, hQ.isSelfAdjoint.star_eq]
    simp only [ContinuousLinearMap.star_eq_adjoint]
    rw [lineDate_adjoint, lineDate_adjoint, neg_neg, mul_assoc]

theorem datedLineCut_positiveFrequency {Q : Op lineHilbert} (hQ : PositiveFrequencyRange Q) (b : ℝ) :
    PositiveFrequencyRange (datedLineCut Q b) := by
  intro u
  let z := Q (lineDate (-b) u)
  filter_upwards [lineDate_ae b z, hQ (lineDate (-b) u)] with k hk hz h₀
  change lineDate b z k = 0
  rw [hk, hz h₀, mul_zero]

/-- The same sharp cut, transported to the actual Cartesian radius. -/
def scaledLineCut {L : ℝ} (hL : 0 < L) (Q : Op lineHilbert) : Op lineHilbert :=
  (lineDilation hL).toLinearIsometry.toContinuousLinearMap * Q * (lineDilation hL).symm.toLinearIsometry.toContinuousLinearMap

theorem scaledLineCut_project {L : ℝ} (hL : 0 < L) {Q : Op lineHilbert}
    (hQ : IsStarProjection Q) : IsStarProjection (scaledLineCut hL Q) := by
  let D := lineDilation hL
  refine ⟨?_, ?_⟩
  · change scaledLineCut hL Q * scaledLineCut hL Q = scaledLineCut hL Q
    have hi : D.symm.toLinearIsometry.toContinuousLinearMap * D.toLinearIsometry.toContinuousLinearMap = 1 :=
      ContinuousLinearMap.ext D.symm_apply_apply
    change (D.toLinearIsometry.toContinuousLinearMap * Q * D.symm.toLinearIsometry.toContinuousLinearMap) *
      (D.toLinearIsometry.toContinuousLinearMap * Q * D.symm.toLinearIsometry.toContinuousLinearMap) = _
    calc
      _ = D.toLinearIsometry.toContinuousLinearMap *
          (Q * ((D.symm.toLinearIsometry.toContinuousLinearMap * D.toLinearIsometry.toContinuousLinearMap) * Q)) *
            D.symm.toLinearIsometry.toContinuousLinearMap := by simp only [mul_assoc]
      _ = _ := by rw [hi, one_mul, hQ.isIdempotentElem.eq]; rfl
  · change (scaledLineCut hL Q).adjoint = scaledLineCut hL Q
    change star ((D : LineL2 →L[ℂ] LineL2) * Q * (D.symm : LineL2 →L[ℂ] LineL2)) =
      (D : LineL2 →L[ℂ] LineL2) * Q * (D.symm : LineL2 →L[ℂ] LineL2)
    simp only [star_mul, LinearIsometryEquiv.star_eq_symm, LinearIsometryEquiv.symm_symm,
      hQ.isSelfAdjoint.star_eq, mul_assoc]

theorem scaledLineCut_positiveFrequency {L : ℝ} (hL : 0 < L) {Q : Op lineHilbert}
    (hQ : PositiveFrequencyRange Q) : PositiveFrequencyRange (scaledLineCut hL Q) := by
  intro u
  let z := Q ((lineDilation hL).symm u)
  have hz := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hL.ne').ae
    (hQ ((lineDilation hL).symm u))
  filter_upwards [lineDilation_ae hL z, hz] with k hk h h₀
  change lineDilation hL z k = 0
  have he : z (L * k) = 0 := h (mul_nonpos_of_nonneg_of_nonpos hL.le h₀)
  rw [hk, he, mul_zero]

end QG.Scalar.Microscopic
