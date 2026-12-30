import QG.Scalar.Integration.Calibration.RegisteredLateCharge

/-! The physical principal comparison and the price of restoring the late maps. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Recognition
open Canonical.BH.Calibration QG.Scalar.Geometry.PriorGaussian
open QG.Spectral (operatorPair)
open private densityColumns from QG.Scalar.Integration.Calibration.CalibrationStaticGraph
open private calibrationReferenceLabel calibrationMoveLabel
  from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem late_rms_square {H : Hilbert} (U : Unitary H H) (ρ : State H) :
    let A := unitaryOp U - 1
    ρ.read (A.adjoint * A) =
      ((‖amplify ℕ (unitaryOp U) (densityColumns ρ) - densityColumns ρ‖ ^ 2 : ℝ) : ℂ) := by
  intro A
  have h := Complex.hasSum_ofReal.mpr
    (idleSquare (amplify ℕ (unitaryOp U) (densityColumns ρ) - densityColumns ρ))
  apply (readSum ρ (A.adjoint * A)).unique
  apply h.congr_fun
  intro j
  change ⟪ρ.vec j, (A.adjoint * A) (ρ.vec j)⟫_ℂ = ((‖A (ρ.vec j)‖ ^ 2 : ℝ) : ℂ)
  rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

variable {c : Constants} {x : Realized c} {F : Factors x}

theorem calibrationLateRms_congr (F : Factors x) (U : Unitary x.H x.H) {ρ σ : State x.H}
    (h : SameState ρ σ) : calibrationLateRms F U ρ = calibrationLateRms F U σ := by
  have he : SameState (inFrame U ρ) (inFrame U σ) := fun O => by
    rw [pushed U ρ O, pushed U σ O, h]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply Complex.ofReal_injective
  exact (late_rms_square (registeredLateProduct F) (inFrame U ρ)).symm.trans
    ((he _).trans (late_rms_square (registeredLateProduct F) (inFrame U σ)))

private theorem pulled_charge (E : Spectrum x.H) (hE : E.nonnegative) (U : Unitary x.H x.H)
    (ρ σ : State x.H) (h : SameState σ ρ) (z : Idle x.H ℕ)
    (hz : ∀ j, Graph E.operator (U (ρ.vec j)) (U (z j))) :
    (∫ e, e ∂stateLaw (inFrame U σ) E) = (⟪densityColumns ρ, z⟫_ℂ).re := by
  have he : SameState (inFrame U σ) (inFrame U ρ) := fun O => by
    rw [pushed U σ O, pushed U ρ O, h]
  rw [sameLaw E he]
  let w := amplify ℕ (unitaryOp U) z
  have hExact := (operatorMoment_approximation E (inFrame U ρ) w w hz hE).2
  rw [sub_self, norm_zero] at hExact
  refine (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hExact (abs_nonneg _)))).trans ?_
  rw [lp.inner_eq_tsum]
  congr 1
  exact tsum_congr (fun j => U.inner_map_map (ρ.vec j) (z j))

variable {w : Field x} {J : ℝ} {p : Prior} {S : ScalarModel.BH.Shape} {δ : ℝ} {g : ScalarModel.BH.Geometry S δ}
    {A : Canonical.BH.Continuation g J} {a : ℝ} {n : ℕ}
    (F : Factors x) (T : Control p w A a n) (E : Shear c) (sectors : Sectors x.H)
    (basis : WhiteBasis)

/-- These are the physical preparations immediately before emission.
The two cut Weyls have their different, original labels. -/
def calibrationMovedInput (R : ℝ) (s₀ : Amp) : Unitary x.H x.H :=
  (x.F.D (dilate (length c R) s₀)).trans
    (E.W sectors basis (calibrationReferenceLabel (c := c) R (A.y a) + calibrationMoveLabel T R))

def calibrationFreshInput (R : ℝ) (y : Amp) : Unitary x.H x.H :=
  E.W sectors basis (calibrationReferenceLabel (c := c) R y)

/-- The signed charge at placement, regular and radial, in comoving units. -/
def calibrationPrincipalError (R : ℝ) (s₀ : Amp) : ℝ :=
  let U := (calibrationMovedInput T E sectors basis R s₀).trans (registeredPrincipalProduct F)
  let V := (calibrationFreshInput E sectors basis R (A.y a)).trans (registeredPrincipalProduct F)
  let ρ := calibrationUnloaded T R s₀
  length c R * ((∫ e, e ∂stateLaw (inFrame U ρ) x.F.energy) -
    ∫ e, e ∂x.F.energy.law (V x.F.o)) - calibrationChargeTarget T R

/-- The late factors are tested on the two actual inputs, before placement. -/
def calibrationLateDefect (R : ℝ) (s₀ : Amp) : ℝ :=
  let U := calibrationMovedInput T E sectors basis R s₀
  let v := calibrationFreshInput E sectors basis R (A.y a) x.F.o
  calibrationLateRms F U (calibrationUnloaded T R s₀) + ‖registeredLateProduct F v - v‖

theorem calibrationPrincipalError_eq_columnCharge (R : ℝ) (s₀ : Amp)
    (ρ : State x.H) (hSame : SameState (calibrationUnloaded T R s₀) ρ)
    (y : Idle x.H ℕ) (u : x.H.E)
    (hMoved : calibrationMovedEnergyGraphVia (registeredPrincipalProduct F)
      T E sectors basis R s₀ ρ.vec y)
    (hFresh : let V := (calibrationFreshInput E sectors basis R (A.y a)).trans (registeredPrincipalProduct F)
      Graph x.F.energy.operator (V x.F.o) (V u)) :
    calibrationPrincipalError F T E sectors basis R s₀ = calibrationColumnCharge T R ρ y u := by
  let U := (calibrationMovedInput T E sectors basis R s₀).trans (registeredPrincipalProduct F)
  let V := (calibrationFreshInput E sectors basis R (A.y a)).trans (registeredPrincipalProduct F)
  have hM := pulled_charge (x := x) x.F.energy (freeOrbit x.F c.quantum).positive
    U ρ _ hSame y hMoved
  change length c R * ((∫ e, e ∂stateLaw (inFrame U (calibrationUnloaded T R s₀)) x.F.energy) -
    ∫ e, e ∂x.F.energy.law (V x.F.o)) - _ = _
  have hG : Graph x.F.energy.operator (V x.F.o) (V u) := hFresh
  rw [hM, ← operatorPair hG, V.inner_map_map]
  rfl

/-- Restoring all four late actions costs just their input displacement
times the sum of the four graph norms. Symmetry pairs the shifted inputs
against the actual applied columns in both spectral representations. -/
theorem calibrationLateCharge_le (hA : Assigned x F) {R : ℝ} (hR : 0 < R) (s₀ : Amp)
    (ρ : State x.H) (hSame : SameState (calibrationUnloaded T R s₀) ρ)
    (z y : Idle x.H ℕ) (v u : x.H.E)
    (hz : calibrationMovedEnergyGraphVia (registeredSpectralProduct F)
      T E sectors basis R s₀ ρ.vec z)
    (hy : calibrationMovedEnergyGraphVia (registeredPrincipalProduct F)
      T E sectors basis R s₀ ρ.vec y)
    (hv : let U := (calibrationFreshInput E sectors basis R (A.y a)).trans (registeredSpectralProduct F)
      Graph x.F.energy.operator (U x.F.o) (U v))
    (hu : let V := (calibrationFreshInput E sectors basis R (A.y a)).trans (registeredPrincipalProduct F)
      Graph x.F.energy.operator (V x.F.o) (V u)) :
    |calibrationComovingFittedError T E sectors basis R s₀ -
      calibrationPrincipalError F T E sectors basis R s₀| ≤
      length c R * (calibrationLateDefect F T E sectors basis R s₀ *
        ((‖z‖ + ‖y‖) + (‖v‖ + ‖u‖))) := by
  have hz' := (calibrationMovedEnergyGraph_iff_registeredSpectralProduct hA
    T E sectors basis R s₀ ρ.vec z).mpr hz
  rw [calibrationComovingFittedError_eq_columnCharge hA T E sectors basis hR s₀ ρ hSame z v hz' hv,
    calibrationPrincipalError_eq_columnCharge F T E sectors basis R s₀ ρ hSame y u hy hu]
  let M := calibrationMovedInput T E sectors basis R s₀
  let G := calibrationFreshInput E sectors basis R (A.y a)
  have hM := calibrationLate_moved_price F M ρ z y hz hy
  have hG := calibrationLate_fresh_price F G v u hv hu
  have hL : 0 ≤ length c R := mul_nonneg hR.le (Real.sqrt_nonneg _)
  let d := calibrationLateRms F M ρ
  let e := ‖registeredLateProduct F (G x.F.o) - G x.F.o‖
  have hd : 0 ≤ d := norm_nonneg _
  have he : 0 ≤ e := norm_nonneg _
  have hDef : calibrationLateDefect F T E sectors basis R s₀ = d + e :=
    congrArg (· + e) (calibrationLateRms_congr F M hSame)
  have hPrice : d * (‖z‖ + ‖y‖) + e * (‖v‖ + ‖u‖) ≤
      (d + e) * ((‖z‖ + ‖y‖) + (‖v‖ + ‖u‖)) := by
    rw [mul_add (d + e)]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he) (by positivity))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hd) (by positivity))
  unfold calibrationColumnCharge
  rw [sub_sub_sub_cancel_right, ← mul_sub, sub_sub_sub_comm, abs_mul, abs_of_nonneg hL, hDef]
  exact mul_le_mul_of_nonneg_left (((abs_sub _ _).trans (add_le_add hM hG)).trans hPrice) hL

end QG.Scalar.Integration
