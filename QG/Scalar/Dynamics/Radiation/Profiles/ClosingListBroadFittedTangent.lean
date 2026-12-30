import QG.Scalar.Dynamics.Radiation.SoftModes.BroadTangentFlow
import QG.Scalar.Dynamics.Radiation.SoftModes.BroadSumHessian

/-! The signed fitted tangent from the pathwise prices of the retained shells. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {δ a : ℝ}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ (movingEnergyCore Jc)

/-- The Hessians of the fitted symbol control the tangent of the given joint flow. -/
theorem broad_fitted_tangent {t : ℝ} {b : Bool} {L : ℕ → ℝ} {j : ℕ → ℕ}
    {p g : ℕ → ℝ → Amp} {α : ℕ → ℝ → ℝ} (hδ : 0 < δ) (ha : 0 < a)
    (hc : ∀ᶠ n in atTop, BroadColourCentre C w δ a (j n) b (L n) t (p n) (g n) (α n))
    (hP : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      ∀ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (p n s))) (I : Finset ℕ),
        (∀ i, i ∈ I ↔ newtonRawKeep w.d b (j n) i ∧ r (w.d + i) ≤ (L n)^32) →
        BroadTangentBound (broadSumHessian C w δ a (j n) I hl hf) ε)
    (A : ℕ → ℝ → EndJ) (V : ℕ → ℝ → ℝ → Unitary completedHilbert completedHilbert)
    (hA : ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      BroadQuadraticLift C w δ a (j n) b (L n) (p n s) (g n s) (α n s) (A n s))
    (hV : BroadJointFlow Jc L t (-1/c.hbar) A V) :
    FittedTangentAt completedSectors (fun n => V n 0 t) atTop := by
  obtain ⟨n₀, hCentre⟩ := eventually_atTop.mp hc
  have hRetained (n : ℕ) (hn : n₀ ≤ n) : 1 ≤ L n ∧
      ∃ I : Finset ℕ, ∀ i, i ∈ I ↔ newtonRawKeep w.d b (j n) i ∧
        r (w.d + i) ≤ (L n)^32 := by
    obtain ⟨_, hl, I, hI, _, _⟩ := (hCentre n hn).symbol 0 left_mem_uIcc
    exact ⟨hl, I, hI⟩
  choose I hI using fun n hn => (hRetained n hn).2
  let R (n : ℕ) (s : ℝ) : ValidAmp → Amp :=
    if hn : n₀ ≤ n then
      broadSumHessian C w δ a (j n) (I n hn) (hRetained n hn).1 ((hCentre n hn).regular s)
    else fun _ => 0
  apply hV.tangent (R := R)
  · filter_upwards [eventually_ge_atTop n₀, hA] with n hn hLift
    let hPath := hCentre n hn
    have hl : 1 ≤ L n := (hRetained n hn).1
    have hLabel : ContinuousOn (fun s => ampLp (broadLabel c (L n) (p n) s)) (uIcc 0 t) :=
      fun s hs => (hPath.derivative s hs).continuousAt.continuousWithinAt
    have hNonzero : (L n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hl).ne'
    have hContinuous : ContinuousOn (fun s => ampLp (toAmp c (p n s))) (uIcc 0 t) := by
      refine (hLabel.const_smul (L n : ℂ)⁻¹).congr fun s _ => ?_
      change ampLp (toAmp c (p n s)) = (L n : ℂ)⁻¹ • ampLp (L n • toAmp c (p n s))
      rw [← Complex.coe_smul, ampLp_smul _ (hPath.regular s),
        smul_smul, inv_mul_cancel₀ hNonzero, one_smul]
    simp only [R, dite_eq_left hn]
    refine ⟨broad_sum_differential C w hδ ha (j n) (I n hn) hl hPath.regular hContinuous, ?_⟩
    intro s hs
    have hSum := BroadQuadraticLift.jointSum hδ ha hPath hl hs (hLift s hs)
    exact hSum.hessianAt (hPath.symbol s hs).1 (hI n hn)
  · intro ε hε
    filter_upwards [eventually_ge_atTop n₀, hP ε hε] with n hn hPrice
    intro s hs
    simpa only [R, dite_eq_left hn] using
      hPrice s hs (hRetained n hn).1 ((hCentre n hn).regular s) (I n hn) (hI n hn)

end QG.Scalar.Dynamics.Radiation
