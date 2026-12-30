import QG.Scalar.Geometry.Normalization.CalibrationPhysicalGaussianMean
import QG.Scalar.Geometry.Normalization.CalibrationRecenterConfiguration
import QG.Scalar.Geometry.Normalization.CalibrationWickRecentering
import QG.Scalar.Geometry.Normalization.CalibrationEntranceLaw

/-! Exact cancellation of the entrance Wick mean for the same prepared
physical control on every annular probe. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration

variable {c : Constants} {x : Realized c} {P : ScalarModel.BH.Shape} {δ J : ℝ}
  {g : ScalarModel.BH.Geometry P δ} {w : Field x} {A : Canonical.BH.Continuation g J}
  {a : ℝ} {p : Prior} {n : ℕ}

set_option maxHeartbeats 750000

/-- The actual prepared state, after undoing both physical loads, has
the spectrum of its centered ordinary Gaussian up to the prescribed
recentering translation of the physical probe. -/
theorem calibration_prepared_unloadedLaw (E : Shear c) (F : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = E.boundary F b) (T : Control p w A a n)
    {R : ℝ} (hR : 0 < R) (hT : prepared T T.diff T.mass T.velocity R)
    {f : Amp} (hf : Amplitude f) :
    ∃ s, recentered T.diff x R s ∧ ∃ ρ : State x.H,
      (∀ q, Amplitude q → ρ.read (unitaryOp (x.F.D (dilate (length c R) q))) =
        Complex.exp (-(gaussian p n (A.tangent a p.date) q / 2 : ℝ) : ℂ)) ∧
      QG.Witness.stateLaw (entranceUnloaded T R) (w.Φ (dilate (length c R) f)) =
        (QG.Witness.stateLaw (calibrationTransport x.J ρ) (w.Φ (dilate (length c R) f))).map
          (fun z => z + signal s f) := by
  obtain ⟨s, hs, h⟩ := hT
  let L := length c R
  let μ := QG.Witness.stateLaw (entranceUnloaded T R) (w.Φ (dilate L f))
  let U := loadOrder w R (A.y a) s (multiplier T.diff T.mass • T.velocity)
  let ρ := calibrationTransport U.symm (T.ρ R)
  let V := x.F.D (dilate L s)
  let W := (w.W (R • dilate L (toAmp units (A.y a)))).trans
    (w.W (dilate L (R⁻¹ • (multiplier T.diff T.mass • T.velocity))))
  let ν := QG.Witness.stateLaw (calibrationTransport x.J ρ) (w.Φ (dilate L f))
  have hL : 0 < L := mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  have hd : x.F.D = F.displacement := by unfold Realized.F; rw [hx]; rfl
  have hρ (q : Amp) (hq : Amplitude q) :
      ρ.read (unitaryOp (x.F.D (dilate L q))) =
        Complex.exp (-(gaussian p n (A.tangent a p.date) q / 2 : ℝ) : ℂ) := by
    refine (show ρ.read _ = (T.ρ R).read (pullOp U.symm (unitaryOp (x.F.D (dilate L q)))) from ?_).trans
      (h q hq)
    apply tsum_congr
    intro j
    change ⟪U.symm ((T.ρ R).vec j), _⟫_ℂ = ⟪(T.ρ R).vec j,U (_ : x.H.E)⟫_ℂ
    rw [← U.symm.inner_map_map ((T.ρ R).vec j), U.symm_apply_apply]
    rfl
  have hu (j : ℕ) : (entranceUnloaded T R).vec j = x.J (V (ρ.vec j)) := by
    calc
      _ = W.symm ((T.ρ R).vec j) := rfl
      _ = W.symm (U (U.symm ((T.ρ R).vec j))) := by rw [U.apply_symm_apply]
      _ = x.J (V (ρ.vec j)) := W.symm_apply_apply _
  have hV (z : x.H.E) : w.W (dilate L s) (x.J z) = x.J (V z) := by
    rw [Fields.field_action x E F b hx w (dilate_valid hL hs.1), Shear.W_apply,
      recentered_shift_zero T.diff hL hs, E.twist_zero]
    change x.J (F.displacement (dilate L s) z) = x.J (x.F.D (dilate L s) z)
    rw [hd]
  have hstate : μ = QG.Witness.stateLaw
      (calibrationTransport (w.W (dilate L s)) (calibrationTransport x.J ρ))
      (w.Φ (dilate L f)) := by
    unfold μ QG.Witness.stateLaw
    congr 1
    funext j
    change (w.Φ (dilate L f)).law ((entranceUnloaded T R).vec j) =
      (w.Φ (dilate L f)).law (w.W (dilate L s) (x.J (ρ.vec j)))
    rw [hu, hV]
  have hsignal : signal (dilate L s) (dilate L f) = signal s f := by
    unfold signal
    rw [dilate_pair hL]
  have hshift := physical_calibrationWeylLaw w E F b hx
    (dilate_valid hL hf) (dilate_valid hL hs.1) (calibrationTransport x.J ρ)
  rw [hsignal] at hshift
  exact ⟨s, hs, ρ, hρ, hstate.trans hshift⟩

/-- After undoing both physical loads, the prior's Wick drift is
exactly canceled by its own recentering displacement. -/
theorem calibration_prepared_unloadedMean (E : Shear c) (F : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = E.boundary F b) (T : Control p w A a n)
    {R : ℝ} (hR : 0 < R) (hT : prepared T T.diff T.mass T.velocity R)
    {f : Amp} (hf : Annular f) :
    let μ := QG.Witness.stateLaw (entranceUnloaded T R) (w.Φ (dilate (length c R) f))
    MemLp id 2 μ ∧ (∫ z, z ∂μ) = 0 := by
  intro μ
  obtain ⟨s, hs, ρ, hρ, hlaw⟩ := calibration_prepared_unloadedLaw E F b hx T hR hT hf.1
  let L := length c R
  let ν := QG.Witness.stateLaw (calibrationTransport x.J ρ) (w.Φ (dilate L f))
  have hL : 0 < L := mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  change μ = ν.map (fun z => z + signal s f) at hlaw
  rw [hlaw]
  have hm : Measurable (fun z : ℝ => z + signal s f) := measurable_id.add_const _
  obtain ⟨hLp, hmean⟩ := calibration_centeredPhysicalMean w E F b hx T.diff ρ hL hρ hf.1
  constructor
  · apply (memLp_map_measure_iff measurable_id.aestronglyMeasurable hm.aemeasurable).mpr
    exact hLp.add (memLp_const _)
  · change (∫ z, id z ∂ν.map (fun z => z + signal s f)) = 0
    rw [integral_map hm.aemeasurable measurable_id.aestronglyMeasurable]
    change (∫ z, z + signal s f ∂ν) = 0
    have hi : Integrable (fun z : ℝ => z) ν := hLp.integrable (by norm_num : (1 : ENNReal) ≤ 2)
    rw [integral_add hi (integrable_const (signal s f)),
      integral_const, probReal_univ, one_smul]
    change (∫ z, z ∂ν) + signal s f = 0
    rw [hmean, calibration_wickContraction_eq x E (congrArg (fun B => B.cut.cut) hx).symm T.diff hL hf,
      hs.2.2 f hf, neg_div, neg_add_cancel]

/-- The measured entrance mean has precisely the macroscopic and
first-order scaling terms at each positive scale of the certified control. -/
theorem calibration_prepared_entranceMean (E : Shear c) (F : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = E.boundary F b) (T : Control p w A a n)
    {R : ℝ} (hR : 0 < R) (hy : Amplitude (toAmp units (A.y a))) (hv : Amplitude T.velocity)
    (hT : prepared T T.diff T.mass T.velocity R) {f : Amp} (hf : Annular f) :
    meanChange T R a f = multiplier T.diff T.mass * signal T.velocity f := by
  obtain ⟨hLp, hmean⟩ := calibration_prepared_unloadedMean E F b hx T hR hT hf
  rw [calibration_entranceMean E F b hx T hR hy hv hf.1 (hLp.integrable (by norm_num))]
  change _ + R * (∫ z, z ∂QG.Witness.stateLaw (entranceUnloaded T R) (w.Φ (dilate (length c R) f))) = _
  rw [hmean, mul_zero, add_zero]

/-- Every eventually prepared control satisfies the canonical entrance
mean limit on all annular probes. -/
theorem calibration_prepared_entranceMean_limit (E : Shear c) (F : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = E.boundary F b) (T : Control p w A a n)
    (hy : Amplitude (toAmp units (A.y a))) (hv : Amplitude T.velocity)
    (hT : ∀ᶠ R in atTop, prepared T T.diff T.mass T.velocity R) {f : Amp} (hf : Annular f) :
    Tendsto (fun R => meanChange T R a f) atTop
      (𝓝 (multiplier T.diff T.mass * signal T.velocity f)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hT] with R hR hprep
  exact (calibration_prepared_entranceMean E F b hx T hR hy hv hprep hf).symm

end QG.Scalar.Geometry
