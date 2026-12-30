import QG.Scalar.Laboratory.Communication.WorkingSpace.FlightDifference
import QG.Scalar.Laboratory.Communication.Apertures.PacketRadial

/-! Initial right-difference bounds for the literal forty-leg packet. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Canonical.InstalledSupply Canonical.Timing
open private QG.Scalar.Laboratory.labPacket_memLp from QG.Scalar.Laboratory.Controls.LabCloseColumns
open private QG.Scalar.Laboratory.envelopeTransform_fourier from QG.Scalar.Laboratory.Controls.PacketEnvelopes
open private QG.Scalar.Laboratory.positionScale QG.Scalar.Laboratory.positionScale_pos QG.Scalar.Laboratory.positionLegRow QG.Scalar.Laboratory.positionRow_prod
  QG.Scalar.Laboratory.positionLeg_fourier_integrable from QG.Scalar.Laboratory.Controls.LabFrameSynthesis
open private frameRightDifference_norm from QG.Scalar.Laboratory.Communication.WorkingSpace.FlightDifference
open private frame_axis_sum from QG.Scalar.Laboratory.Communication.Controllers.FrameMoment
open private frameDisplacement frameDisplacement_coordinate from QG.Scalar.Laboratory.Communication.Controllers.FrameHighExit

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {j : ℕ}

private theorem packetAmp_scalar_integrable (E : Envelopes) (i : Fin 40) :
    Integrable (fun p => packetAmp c E j i p sc) := by
  let q := QG.Scalar.Laboratory.positionScale c j
  have hq : 0 < q := QG.Scalar.Laboratory.positionScale_pos c j
  have hInt := (QG.Scalar.Laboratory.positionLeg_fourier_integrable E j i).comp_smul hq.ne'
  have hArg : (2 * Real.pi)⁻¹ * (physicalS j * c.length) = q := by
    simp only [q, QG.Scalar.Laboratory.positionScale, div_eq_inv_mul]
  have hEq (p : Space3) : packetAmp c E j i p sc =
      ((q ^ (3 / 2 : ℝ) : ℝ) : ℂ) * 𝓕 (positionLeg E j i) (q • p) := by
    simp only [packetAmp, QG.Scalar.Laboratory.envelopeTransform_fourier, smul_smul, hArg]
    rfl
  simpa only [← hEq] using hInt.const_mul ((q ^ (3 / 2 : ℝ) : ℝ) : ℂ)

private def packetMomentum (c : Constants) (E : Envelopes) (j : ℕ) (p : Forty) : ℂ :=
  ∏ i, packetAmp c E j i (p i) sc

private theorem packetMomentum_memLp (E : Envelopes) :
    MemLp (packetMomentum c E j) 2 volume := by
  have hA (i : Fin 40) := (packetAmp_amplitude c E j i).1 sc
  have hI : Integrable (packetMomentum c E j) :=
    Integrable.fintype_prod fun i => packetAmp_scalar_integrable (c := c) (j := j) E i
  apply (memLp_two_iff_integrable_sq_norm hI.aestronglyMeasurable).2
  simp_rw [packetMomentum, norm_prod, ← Finset.prod_pow]
  exact Integrable.fintype_prod fun i =>
    (memLp_two_iff_integrable_sq_norm (hA i).aestronglyMeasurable).1 (hA i)

private theorem packetColumn_memLp (E : Envelopes) (v : x.H.E) :
    MemLp (fun X => packet E j X • v) 2 volume :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight v).comp_memLp' (QG.Scalar.Laboratory.labPacket_memLp E j)

private theorem packetColumn_fourier (E : Envelopes) (v : x.H.E) :
    ⇑(frameFourier x j ((packetColumn_memLp (j := j) E v).toLp (fun X => packet E j X • v))) =ᵐ[volume]
      fun p => packetMomentum c E j p • v := by
  let g := fun p => packetMomentum c E j p • v
  have hI : Integrable g := (Integrable.fintype_prod fun i =>
    packetAmp_scalar_integrable (c := c) (j := j) E i).smul_const v
  have hM : MemLp g 2 volume :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight v).comp_memLp' (packetMomentum_memLp E)
  have hRow (X : Forty) : (∫ p, positionRow c (physicalS j) p X • g p) = packet E j X • v := by
    let f (i : Fin 40) (p : Space3) := QG.Scalar.Laboratory.positionLegRow c j p (X i) * packetAmp c E j i p sc
    calc
      _ = ∫ p : Forty, (∏ i, f i (p i)) • v := by
        apply integral_congr_ae
        refine ae_of_all _ fun p => ?_
        dsimp only [g, f]
        rw [← mul_smul, QG.Scalar.Laboratory.positionRow_prod, packetMomentum, Finset.prod_mul_distrib]
      _ = (∏ i, ∫ p, f i p) • v := by
        rw [integral_smul_const, integral_fintype_prod_volume_eq_prod]
      _ = _ := by simp only [f, QG.Scalar.Laboratory.positionLegRow, QG.Scalar.Laboratory.positionScale, QG.Scalar.Laboratory.positionLeg_inverse, packet, positionLeg]
  have hInv := frameFourier_symm_toLp_ae (x := x) (j := j) hI hM
  simp_rw [hRow] at hInv
  have he : (frameFourier x j).symm (hM.toLp g) =
      (packetColumn_memLp (j := j) E v).toLp (fun X => packet E j X • v) :=
    Lp.ext (hInv.trans (packetColumn_memLp (j := j) E v).coeFn_toLp.symm)
  rw [← he, LinearIsometryEquiv.apply_symm_apply]
  exact hM.coeFn_toLp

private theorem packetFourier_phase_le (E : Envelopes) {R : ℝ}
    (hR : ∀ i, ∀ p ∈ tsupport (envelopeTransform (E.F i)), ‖p‖ ≤ R)
    (i : Fin 40) (k : Axis) (r : ℝ) (p : Forty) (hp : packetMomentum c E j p ≠ 0) :
    ‖cis (physicalS j * c.length * ∑ m, ⟪p m, frameRightShift i k r m⟫_ℝ) -
      frameRightPhase j i k r‖ ≤ |r| * (R / E.ξ) := by
  let a := physicalS j * c.length * ∑ m, ⟪p m, frameRightShift i k r m⟫_ℝ
  let b := physicalS j * side i * bandSlot j i * (r • axis k) 2
  let V := frameDisplacement c j p i
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  have hp₁ : p i ∈ tsupport (packetAmp c E j i) := by
    apply subset_closure
    intro hz
    exact (Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)) (congrFun hz sc)
  have hV : ‖V‖ ≤ R / (E.ξ * physicalS j) := QG.Scalar.Laboratory.packetAmp_vector_displacement E i (hR i) hp₁
  have hPhase : a - b = r * (physicalS j * V k) := by
    dsimp only [a, b, V, frameRightShift]
    rw [frame_axis_sum, frameDisplacement_coordinate, PiLp.smul_apply, smul_eq_mul]
    ring
  have hCis : cis a - cis b = cis b * (cis (a - b) - 1) := by
    have h : cis b * cis (a - b) = cis a := by
      rw [cis, cis, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, add_sub_cancel]
      rfl
    rw [mul_sub, h, mul_one]
  change ‖cis a - cis b‖ ≤ _
  have hz : ‖cis b‖ = 1 := Complex.norm_exp_I_mul_ofReal b
  rw [hCis, norm_mul, hz, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [hPhase, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hS]
  have hCoord : |V k| ≤ ‖V‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le V k
  calc
    _ ≤ |r| * (physicalS j * (R / (E.ξ * physicalS j))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hCoord.trans hV) hS.le) (abs_nonneg _)
    _ = _ := by field_simp [hS.ne', E.scale.ne']

private theorem packetColumn_difference_le (E : Envelopes) {R : ℝ}
    (hR : ∀ i, ∀ p ∈ tsupport (envelopeTransform (E.F i)), ‖p‖ ≤ R)
    (v : x.H.E) (i : Fin 40) (k : Axis) (r : ℝ) :
    sectionMass (frameRightDifference j i k r (fun X => packet E j X • v)) ≤
      ENNReal.ofReal (r ^ 2) * ENNReal.ofReal ((R / E.ξ) ^ 2) *
        sectionMass (fun X => packet E j X • v) := by
  let m := packetColumn_memLp (j := j) E v
  let V := m.toLp (fun X => packet E j X • v)
  let d := frameTranslate x (frameRightShift i k r) V - frameRightPhase j i k r • V
  let F := frameFourier x j
  let K := r ^ 2 * (R / E.ξ) ^ 2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hMass (z : Lp x.H.E 2 (volume : Measure Forty)) : sectionMass (F z) = ENNReal.ofReal (‖z‖ ^ 2) := by
    rw [sectionMass_eq (Lp.memLp (F z)), Lp.toLp_coeFn, LinearIsometryEquiv.norm_map]
  have hDiff : ⇑(F d) =ᵐ[volume] fun p =>
      (cis (physicalS j * c.length * ∑ a, ⟪p a, frameRightShift i k r a⟫_ℝ) - frameRightPhase j i k r) •
        F V p := by
    simp only [d, map_sub, map_smul]
    filter_upwards [Lp.coeFn_sub (F (frameTranslate x (frameRightShift i k r) V))
        (frameRightPhase j i k r • F V), Lp.coeFn_smul (frameRightPhase j i k r) (F V),
      frameFourier_translate (j := j) (frameRightShift i k r) V] with p h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, sub_smul]
  have hI : sectionMass (F d) ≤ ENNReal.ofReal K * sectionMass (F V) := by
    unfold sectionMass
    rw [← lintegral_const_mul'' _ (((Lp.aestronglyMeasurable (F V)).norm.aemeasurable.pow_const 2).ennreal_ofReal)]
    apply lintegral_mono_ae
    filter_upwards [hDiff, packetColumn_fourier (j := j) E v] with p hp hV
    rw [← ENNReal.ofReal_mul hK, hp, norm_smul, mul_pow]
    apply ENNReal.ofReal_le_ofReal
    by_cases h : packetMomentum c E j p = 0
    · change F V p = _ at hV
      simp only [hV, h, zero_smul, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, le_rfl]
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      refine (pow_le_pow_left₀ (norm_nonneg _) (packetFourier_phase_le E hR i k r p h) 2).trans_eq ?_
      dsimp only [K]
      rw [mul_pow, sq_abs]
  rw [frameRightDifference_norm (j := j) m i k r, sectionMass_eq m, ← ENNReal.ofReal_mul (sq_nonneg r)]
  simpa only [hMass] using hI

/-- The same normalized packet is used in each state column, so its total
position mass is one before any right difference is taken. -/
theorem packetColumn_mass (E : Envelopes) (τ : State x.H) :
    (∑' l, sectionMass (fun X => packet E j X • τ.vec l)) = 1 := by
  have hp : (∫⁻ X, ENNReal.ofReal (‖packet E j X‖ ^ 2)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (QG.Scalar.Laboratory.LabTriangle.PositionPacket.density_integrable E j)
      (ae_of_all _ fun _ => sq_nonneg _), QG.Scalar.Laboratory.LabTriangle.PositionPacket.normalized, ENNReal.ofReal_one]
  have hCol (l : ℕ) : sectionMass (fun X => packet E j X • τ.vec l) = ENNReal.ofReal (‖τ.vec l‖ ^ 2) := by
    have hMeas := ((QG.Scalar.Laboratory.labPacket_memLp E j).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
    simp only [sectionMass, norm_smul, mul_pow, mul_comm _ (‖τ.vec l‖ ^ 2), ENNReal.ofReal_mul (sq_nonneg ‖τ.vec l‖)]
    rw [lintegral_const_mul'' _ hMeas, hp, mul_one]
  simp_rw [hCol]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) τ.trace_one.summable,
    τ.trace_one.tsum_eq, ENNReal.ofReal_one]

/-- Each coordinate of the carrier-stripped position difference costs at most
the squared Fourier envelope radius divided by the squared position scale. -/
theorem packet_frameDifference (E : Envelopes) (τ : State x.H) {R : ℝ}
    (hR : confined E R) :
    FrameDifference j (fun l X => packet E j X • τ.vec l) (ENNReal.ofReal ((R / E.ξ) ^ 2)) := by
  have hSupport (i : Fin 40) (p : Space3) (hp : p ∈ tsupport (envelopeTransform (E.F i))) : ‖p‖ ≤ R :=
    (by simpa only [Metric.mem_ball, dist_zero_right] using (hR i).1 hp : ‖p‖ < R).le
  refine ⟨fun l => packetColumn_memLp E (τ.vec l), fun i k => Eventually.of_forall fun r => ?_⟩
  refine (ENNReal.tsum_le_tsum (fun l => packetColumn_difference_le E hSupport (τ.vec l) i k r)).trans_eq ?_
  rw [ENNReal.tsum_mul_left, packetColumn_mass, mul_one]

end QG.Scalar.Measurements.Laboratory
