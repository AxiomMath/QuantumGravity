import QG.Scalar.Integration.Calibration.RegisteredPhysicalGaussian
import QG.Witness.Frames

/-! Physical domains of the exact registered Gaussian at every positive scale. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Witness Boson QG.Approximation
open Canonical.BH.Calibration Geometry.PriorGaussian

private theorem labelWeight_real_smul (m : ℕ) (r : ℝ) {f : Amp}
    (hf : Amplitude (weightAmp (labelWeight m) f)) :
    Amplitude (weightAmp (labelWeight m) (r • f)) := by
  convert amplitude_smul (r : ℂ) hf using 1
  funext k i
  simp only [weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

set_option maxHeartbeats 1200000 in
/-- The finite normal covariance and the exact cut load supply both
first-moment domain conditions for every positive scale. In particular
the positivity threshold can be used at all dates and all finite stages
when the continuation labels carry the required comoving weights. -/
theorem exists_physicalGaussian_at_positive_scales {c : Constants} {x : Realized c}
    {factors : Factors x} (hAssigned : Assigned x factors)
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = E.boundary S B)
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ} {w : Field x}
    {A : Canonical.BH.Continuation g J} {a : ℝ} {prior : Prior} {n : ℕ}
    (D : Difference prior n (A.tangent a prior.date)) (M : Branch (A.y a) (A.a a)) (v : Amp)
    (hy : Amplitude (toAmp units (A.y a))) (hv : Amplitude v)
    (hY : ∀ m, Amplitude (weightAmp (labelWeight m) (toAmp units (A.y a))))
    (hV : ∀ m, Amplitude (weightAmp (labelWeight m) v)) :
    ∃ (T : Control prior w A a n) (s : ℝ → Amp), T.diff = D ∧ T.mass = M ∧ T.velocity = v ∧
      ∀ R > 0, physical T R ∧ recentered D x R (s R) := by
  obtain ⟨ρ, hρ⟩ := exists_finiteCarrierGaussian x.F D
  have hLength (R : ℝ) (hR : 0 < R) : 0 < length c R :=
    mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  have hShift (R : ℝ) (hR : 0 < R) : ∃ s, recentered D x R s :=
    QG.Scalar.Geometry.recentered_exists D x R (hLength R hR)
  let s (R : ℝ) : Amp := if hR : 0 < R then (hShift R hR).choose else 0
  let base (R : ℝ) := installCarrierDensity x.F (carrier D) ρ (length c R)
  let b : Amp := multiplier D M • v
  let T : Control prior w A a n := ⟨fun R => inFrame (loadOrder w R (A.y a) (s R) b) (base R), D, M, v⟩
  refine ⟨T, s, rfl, rfl, rfl, fun R hR => ?_⟩
  have hL := hLength R hR
  have hs : recentered D x R (s R) := by
    simpa only [s, dite_eq_left hR] using (hShift R hR).choose_spec
  have hb : Amplitude (R⁻¹ • b) :=
    amplitude_smul (↑R⁻¹ : ℂ) (amplitude_smul (↑(multiplier D M) : ℂ) hv)
  have hMacro := amplitude_smul (R : ℂ) (dilate_valid hL hy)
  have hMove := dilate_valid hL hb
  have hMacroWeight (m : ℕ) := labelWeight_real_smul m R
    (QG.Scalar.Geometry.labelWeight_dilate_valid m hL hy (hY m))
  have hMoveWeight (m : ℕ) := QG.Scalar.Geometry.labelWeight_dilate_valid m hL hb
    (labelWeight_real_smul m R⁻¹ (labelWeight_real_smul m (multiplier D M) (hV m)))
  have hLoad (i : ℕ) : (T.ρ R).vec i = loadOrder w R (A.y a) (s R) b ((base R).vec i) := rfl
  obtain ⟨z, hz, hSum⟩ := loaded_power_columns hAssigned E S B hx w D hL hs hMacro hMove
    hMacroWeight hMoveWeight (base R) (installedCarrier_power_columns x.F c.quantum.le D ρ hρ hL)
    (1 / 2) (by norm_num)
  refine ⟨⟨⟨s R, hs, fun u hu => ?_⟩, loaded_integrable_of_power_columns w (base R) (T.ρ R)
    R (A.y a) (s R) b hLoad z hz hSum, fresh_root_of_labelWeights hAssigned E S B hx w R hMacro
    hMacroWeight⟩, hs⟩
  let L := loadOrder w R (A.y a) (s R) b
  let O := unitaryOp (x.F.D (dilate (length c R) u))
  change (inFrame L (base R)).read (pullOp L.symm O) = _
  rw [pushed L (base R) (pullOp L.symm O), cancelPull]
  exact install_finite_prior_gaussian D ρ hρ hL hu

/-- Both original reference families are physical at the same positive
scales. The control and recentering are chosen before the date compactum
and before the common ladder. -/
theorem RegisteredPair.exists_pairedPhysicalGaussianControls_at_positive_scales
    {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)} {p : CutPlan F.finalLaws P m}
    {q : CutPlan F.stopLaws P k} {o s : OperatingData completedHilbert}
    {J : ℝ} {barrier : Barrier} {prior : Prior}
    (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)
    (h : RegisteredPair F p q o s)
    (D : ∀ i a n, Difference prior n ((B.pair.ref i).evolution.tangent a prior.date))
    (M : ∀ i a, ℕ → Branch ((B.pair.ref i).evolution.y a) ((B.pair.ref i).evolution.a a))
    (v : Bool → ℝ → ℕ → Amp)
    (hScale : ∀ i a n, scaleGen (toAmp units ((B.pair.ref i).evolution.y a)) (v i a n))
    (hSmooth : ∀ i a n, SmoothEnergy (toEnergy units (v i a n))) :
    ∃ (T : ∀ i a n, Control prior (Fields.field F.finalLaws p o) (B.pair.ref i).evolution a n)
      (shift : Bool → ℝ → ℕ → ℝ → Amp),
      ∀ i a n, (T i a n).diff = D i a n ∧ (T i a n).mass = M i a n ∧
        (T i a n).velocity = v i a n ∧ ∀ R > 0,
          physical (T i a n) R ∧ recentered (D i a n) (finalCut F p o) R (shift i a n R) := by
  have hT (i : Bool) (a : ℝ) (n : ℕ) := exists_physicalGaussian_at_positive_scales
    h.1.2.2 (lateShear c) completedSectors whiteBasis rfl (w := Fields.field F.finalLaws p o)
    (D i a n) (M i a n) (v i a n)
    ((B.pair.ref i).evolution.lift a).2.2.1 (hScale i a n).1
    (QG.Scalar.Geometry.continuation_macro_labelWeight (B.pair.ref i).evolution a)
    (QG.Scalar.Geometry.continuation_scale_labelWeight (B.pair.ref i).evolution a
      (hScale i a n) (hSmooth i a n))
  choose T shift hT using hT
  exact ⟨T, shift, hT⟩

end QG.Scalar.Integration
