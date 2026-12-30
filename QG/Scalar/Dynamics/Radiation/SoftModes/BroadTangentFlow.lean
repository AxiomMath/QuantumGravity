import QG.Scalar.Dynamics.Radiation.SoftModes.BroadTangentEndpoint
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadTangentExit
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointEvolution

/-! Strong inverse convergence for a family of signed physical quadratic evolutions. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE


open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Einstein (JointColumn)
open scoped Classical

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {j₀ visible : ℕ} {η E₀ δ a : ℝ} {W : Windows}
    {Z : Choice c C 25 η j₀ W} {L : ℕ → ℝ} {i j : ℕ → ℕ} {y : ℕ → Amp}

open QG.Scalar.Geometry (amplitudeSpace amplitudePoint amplitudePoint_inner)
open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection

local notation "ScreenOp" => amplitudeSpace →L[ℝ] amplitudeSpace

/-- Use the actual joint propagators chosen before imposing smooth
tangent prices. Identity on a finite exceptional set gives a symplectic
family on all indices. -/
theorem BroadJointFlow.tangent {t : ℝ} {A : ℕ → ℝ → EndJ}
    {V : ℕ → ℝ → ℝ → Unitary completedHilbert completedHilbert}
    (hV : BroadJointFlow Jc L t a A V) {R : ℕ → ℝ → ValidAmp → Amp}
    (hR : ∀ᶠ n in atTop, BroadDifferential (uIcc 0 t) (R n) ∧
      ∀ s ∈ uIcc 0 t, BroadHessianAt c (R n s) (A n s))
    (hP : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t, BroadTangentBound (R n s) ε) :
    FittedTangentAt completedSectors (fun n => V n 0 t) atTop := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (hV.orbit.and hR)
  let : Nonempty (amplitudeSpace ≃L[ℝ] amplitudeSpace) :=
    ⟨ContinuousLinearEquiv.refl ℝ amplitudeSpace⟩
  choose! T hSym hCov hControl using fun n hn =>
    broad_tangent_endpoint (c := c) (A := A n) (V := V n) (a := a)
      (h₀ n hn).1.1 (h₀ n hn).1.2.1 (h₀ n hn).1.2.2 (h₀ n hn).2.1 (h₀ n hn).2.2
  apply broad_tangent_exit completedSectors (T := T)
  intro ε hε
  let P := min ε 1 / (4 * |t| * |a| + 1)
  have hPos : 0 < P := by dsimp only [P]; positivity
  have hSmall : 4 * |t| * (|a| * P) ≤ min ε 1 := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hPos.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  filter_upwards [eventually_ge_atTop n₀,hP P hPos] with n hn h
  obtain ⟨hB,hD⟩ := hControl n hn P hPos.le (hSmall.trans (min_le_right ..)) h
  refine ⟨hSym n hn,hCov n hn,hB,?_⟩
  intro x hx
  exact (hD x hx).trans (mul_le_mul_of_nonneg_right (hSmall.trans (min_le_left ..))
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

end QG.Scalar.Dynamics.Radiation
