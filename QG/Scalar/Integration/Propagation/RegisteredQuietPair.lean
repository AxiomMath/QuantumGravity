import QG.Scalar.Integration.Propagation.RegisteredQuietColumn
import QG.Scalar.Integration.Calibration.RegisteredCalibrationSupport

/-! V, comparison. Use one graph price for the entire square-summed
moved density and the original fresh cut vacuum. The recentering and
both ordinary centres are at their actual physical labels. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace Classical Topology

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel ScalarModel.BH
open ScalarModel.BH.Composite Boson Witness Recognition Fields
open Canonical.BH.Calibration
open private densityColumns from QG.Scalar.Integration.Calibration.CalibrationStaticGraph
open private calibrationReferenceLabel calibrationMoveLabel
  from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {c : Constants} {x : Realized c}

private theorem read_le (U : Unitary H H) (P : Op H) {ρ σ : State H} (h : SameState ρ σ)
    (v : Idle H ℕ) {M : ℝ} (hM : 0 ≤ M) (hcol : ∀ j, ‖P (U (σ.vec j))‖ ≤ M * ‖v j‖) :
    Real.sqrt ((inFrame U ρ).read (P.adjoint * P)).re ≤ M * ‖v‖ := by
  let p := amplify ℕ P (densityColumns (inFrame U σ))
  have hread : (inFrame U ρ).read (P.adjoint * P) = (inFrame U σ).read (P.adjoint * P) := by
    rw [pushed, pushed, h]
  have hs : HasSum (fun j => ‖p j‖ ^ 2) ((inFrame U σ).read (P.adjoint * P)).re := by
    change HasSum (fun j => ‖P ((inFrame U σ).vec j)‖ ^ 2) ((inFrame U σ).read (P.adjoint.comp P)).re
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
      using Complex.hasSum_re (readSum (inFrame U σ) (P.adjoint.comp P))
  rw [hread, hs.unique (idleSquare p), Real.sqrt_sq (norm_nonneg _)]
  exact idleBound (w := p) (v := v) hM hcol

/-- Bounds on the two physical normalized centres and the full
pullback residual. The energy test is strictly positive on the
nonblank branch. -/
structure Centre (E : Shear c) (n : ℕ) (R a b M : ℝ) (g : Amp) : Prop where
  label : Amplitude g
  energy : selectedReceiverCenterEnergy E (R*c.length) g ∈ Icc a b
  weights : ∀ m, Amplitude (weightAmp (labelWeight m) (selectedCutCenter E (R*c.length) g))
  size : normAmp (weightAmp (labelWeight (3*n+5)) (selectedCutCenter E (R*c.length) g)) ≤ M

def Residual (E : Shear c) (S : Sectors H) (B : WhiteBasis)
    (n : ℕ) (R : ℝ) (g s : Amp) (u w : H.E) : Prop :=
  let z := selectedCutResidual E S B (R*c.length) g s u
  z ∈ movingEnergyCore (S.fock c.hbar).energy ∧
    Graph ((S.fock c.hbar).energy.power ((3*n:ℕ):ℝ)) z w

variable {w : Field x} {J : ℝ} {p : Prior} {P : ScalarModel.BH.Shape} {δ : ℝ}
    {geo : ScalarModel.BH.Geometry P δ} {A : Canonical.BH.Continuation geo J} {d : ℝ} {k : ℕ}
    (T : Control p w A d k) (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    {n : ℕ} {C R a b M : ℝ}

local notation "ref" => calibrationReferenceLabel (c := c) R (A.y d)
local notation "moved" => ref + calibrationMoveLabel T R

theorem pair (hF : x.F = S.fock c.hbar) (hC : 0 ≤ C) (hc : ColumnBound (x := x) S n C)
    (hR : 1 ≤ R) (hL : 1 ≤ R * c.length) (ha : 0 < a)
    (h₁ : Centre E n R a b M moved) (h₂ : Centre E n R a b M ref)
    (s : Amp) (ρ : State x.H) (hρ : SameState (calibrationUnloaded T R s) ρ)
    (u : Idle x.H ℕ) (v : x.H.E)
    (hu : ∀ i, Residual E S B n R moved (dilate (R*c.length) s) (ρ.vec i) (u i))
    (hv : Residual E S B n R ref 0 x.F.o v) :
    calibrationActiveRead T E S B R s (activePart x (lower c a) (upper c b) R) ≤
      R⁻¹ ^ n * price c n C a M * (‖u‖ + ‖v‖) := by
  have hR₀ := zero_lt_one.trans_le hR
  have hM : 0 ≤ M := (Real.sqrt_nonneg _).trans h₁.size
  have hp := price_nonneg c n hC ha hM
  have h₀ : x.F.D 0 x.F.o = x.F.o := by
    rw [hF]
    exact S.displacement_zero _
  have hf := hc E B hR hL ha h₂.label 0 h₂.energy h₂.weights h₂.size hv.1 hv.2
  rw [h₀] at hf
  unfold calibrationActiveRead
  rw [mul_add]
  refine add_le_add (read_le (calibrationMovedInput T E S B R s) _ hρ u
    (by positivity) ?_) hf
  intro i
  exact hc E B hR hL ha h₁.label (dilate (R*c.length) s) h₁.energy h₁.weights h₁.size
    (hu i).1 (hu i).2

end QG.Scalar.Integration.RegisteredQuiet
