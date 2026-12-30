import QG.Scalar.Geometry.Normalization.PriorGaussianLoadedEnergy
import QG.Scalar.Geometry.Normalization.PriorGaussianComovingLoad
import QG.Canonical.BlackHoles.AffineLaunch

/-! Exact reduction of the ordered calibration to static readings of the
transported spectral charge. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration Recognition

variable {c : Constants} {x : Realized c}

/-- The static spectral law in the cut variables. The ordinary recentering
is applied first, and the assigned charge is read in spectral coordinates. -/
def staticCalibrationLaw (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (ρ : State x.H) (f s : Amp) : Measure ℝ :=
  Measure.sum fun i => x.F.energy.law
    (x.energyMap (x.J (E.W S B f (x.F.D s (ρ.vec i)))))

/-- The fresh charge in the same cut and spectral coordinates. -/
def staticCalibrationGround (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (f : Amp) : ℝ :=
  ∫ e, e ∂x.F.energy.law (x.energyMap (x.J (E.W S B f x.F.o)))

/-- The first moment of the static spectral law, on its first-moment domain. -/
def staticCalibrationMean (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (ρ : State x.H) (f s : Amp) : ℝ :=
  ∫ e, e ∂staticCalibrationLaw E S B ρ f s

private theorem law_of_phase {H : Hilbert} (A : Spectrum H)
    {p : ℂ} (hp : ‖p‖ = 1) (u : H.E) :
    A.law (p • u) = A.law u := by
  let := A.finite (p • u)
  let := A.finite u
  apply finiteMeasureExt
  intro t ht
  rw [A.mass _ _ ht, A.mass _ _ ht, map_smul, norm_smul, hp, one_mul]

/-- The two cut Weyls combine into a single physical displacement with the
sum of their labels. Their phase disappears in the entire energy law. -/
theorem loaded_energy_law_static
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = E.boundary S B)
    (w : Field x) (ρ σ : State x.H) (R : ℝ) (y s b : Amp)
    (hy : Amplitude (R • dilate (length c R) (toAmp units y)))
    (hb : Amplitude (dilate (length c R) (R⁻¹ • b)))
    (hσ : ∀ i, σ.vec i = loadOrder w R y s b (ρ.vec i)) :
    moments σ x.D.energy = staticCalibrationLaw E S B ρ
      (R • dilate (length c R) (toAmp units y) + dilate (length c R) (R⁻¹ • b))
      (dilate (length c R) s) := by
  let F : Amp := R • dilate (length c R) (toAmp units y)
  let G : Amp := dilate (length c R) (R⁻¹ • b)
  unfold staticCalibrationLaw
  rw [loaded_energy_law w ρ R y s b σ hσ]
  congr 1
  funext i
  simp only [loadOrder, LinearIsometryEquiv.trans_apply]
  change x.F.energy.law (x.energyMap (w.W G (w.W F (x.J
    (x.F.D (dilate (length c R) s) (ρ.vec i)))))) = _
  rw [Fields.field_action x E S B hx w (f := F) hy, Fields.field_action x E S B hx w (f := G) hb,
    E.W_mul S B hb hy, add_comm G F, map_smul, map_smul]
  apply law_of_phase
  unfold ordinaryPhase
  rw [neg_mul, Complex.exp_neg, norm_inv, mul_comm, Complex.norm_exp_ofReal_mul_I, inv_one]

/-- The fresh vector reads the same static spectral charge on the ground
column, with the same assigned maps as the Gaussian. -/
theorem fresh_energy_mean_static {factors : Factors x} (hAssigned : Assigned x factors)
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = E.boundary S B)
    (w : Field x) (R : ℝ) (y : Amp)
    (hy : Amplitude (R • dilate (length c R) (toAmp units y))) :
    rawMean x.D.energy (fresh w R y) =
      staticCalibrationGround E S B (R • dilate (length c R) (toAmp units y)) := by
  have hJ : x.J x.F.o = x.o :=
    (x.J.symm_apply_eq.mp (Canonical.BH.assignedCutGround hAssigned)).symm
  unfold rawMean staticCalibrationGround
  rw [realized_energy_law, fresh, ← hJ, Fields.field_action x E S B hx w hy]
  rfl

/-- The exact loaded and fresh spectral moments enter only through two
relative static readings. The first adds the recentered covariance and
the second adds the same prescribed scaling displacement on that density. -/
theorem calibration_energyError_eq_staticDifferences
    {factors : Factors x} (hAssigned : Assigned x factors)
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = E.boundary S B)
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {w : Field x} {A : Canonical.BH.Continuation g J} {a : ℝ} {p : Prior} {n : ℕ}
    (T : Control p w A a n) (R : ℝ) (ρ : State x.H) (s : Amp)
    (hy : Amplitude (R • dilate (length c R) (toAmp units (A.y a))))
    (hb : Amplitude (dilate (length c R) (R⁻¹ • (multiplier T.diff T.mass • T.velocity))))
    (hρ : ∀ i, (T.ρ R).vec i = loadOrder w R (A.y a) s
      (multiplier T.diff T.mass • T.velocity) (ρ.vec i)) :
    let f := R • dilate (length c R) (toAmp units (A.y a))
    let b := dilate (length c R) (R⁻¹ • (multiplier T.diff T.mass • T.velocity))
    let d := dilate (length c R) s
    energyError T R =
      -(R * (staticCalibrationMean E S B ρ f d - staticCalibrationGround E S B f) +
        R * (staticCalibrationMean E S B ρ (f + b) d - staticCalibrationMean E S B ρ f d)) := by
  dsimp only
  unfold energyError firstMoment staticCalibrationMean
  rw [fresh_energy_mean_static hAssigned E S B hx w R _ hy,
    loaded_energy_law_static E S B hx w ρ (T.ρ R) R _ s _ hy hb hρ]
  simp only [id_eq]
  ring

/-- A relative static two-coefficient expansion at the fixed stage is
sufficient for energy calibration. The moments in the premises are of
the exact transported spectral operator on the same centered columns. -/
theorem calibration_energyError_of_relativeStaticLimits
    {factors : Factors x} (hAssigned : Assigned x factors)
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = E.boundary S B)
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {w : Field x} {A : Canonical.BH.Continuation g J} {a : ℝ} {p : Prior} {n : ℕ}
    (T : Control p w A a n) (ρ : ℝ → State x.H) (s : ℝ → Amp)
    (hload : ∀ᶠ R in atTop,
      Amplitude (R • dilate (length c R) (toAmp units (A.y a))) ∧
      Amplitude (dilate (length c R) (R⁻¹ • (multiplier T.diff T.mass • T.velocity))) ∧
      ∀ i, (T.ρ R).vec i = loadOrder w R (A.y a) (s R)
        (multiplier T.diff T.mass • T.velocity) ((ρ R).vec i))
    (hbranch : 0 < T.mass.energy (A.y a) ∨ ∀ i, T.diff.weight i = 0)
    (hCovariance : Tendsto (fun R =>
      let f := R • dilate (length c R) (toAmp units (A.y a))
      R * (staticCalibrationMean E S B (ρ R) f (dilate (length c R) (s R)) -
        staticCalibrationGround E S B f)) atTop
        (𝓝 (c.mass * (T.diff.contract T.mass.hessian / 2))))
    (hDilation : Tendsto (fun R =>
      let f := R • dilate (length c R) (toAmp units (A.y a))
      let b := dilate (length c R) (R⁻¹ • (multiplier T.diff T.mass • T.velocity))
      let d := dilate (length c R) (s R)
      R * (staticCalibrationMean E S B (ρ R) (f + b) d -
        staticCalibrationMean E S B (ρ R) f d)) atTop
        (𝓝 (c.mass * (multiplier T.diff T.mass * T.mass.energy (A.y a))))) :
    Tendsto (energyError T) atTop (𝓝 0) := by
  have hc : T.diff.contract T.mass.hessian / 2 +
      multiplier T.diff T.mass * T.mass.energy (A.y a) = 0 := by
    rw [add_comm]
    rcases hbranch with h | h
    · exact energyCancellation T.diff T.mass h
    · simp [blank T.diff T.mass h, Difference.contract, h]
  have ht := (hCovariance.add hDilation).neg
  rw [← mul_add, hc, mul_zero, neg_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hload] with R hR
  exact (calibration_energyError_eq_staticDifferences hAssigned E S B hx T R (ρ R) (s R)
    hR.1 hR.2.1 hR.2.2).symm

end QG.Scalar.Geometry.PriorGaussian
