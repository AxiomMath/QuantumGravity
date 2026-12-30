import QG.Scalar.Dynamics.Radiation.Profiles.BroadRemainder
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadLift

/-! The common subtraction obeys a polynomial energy bound and extends
strongly from energy windows. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a)

variable (P : BroadPureExtension cube Z.window)
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense


theorem broad_remainder_energy (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ l : ℝ in atTop, ∀ j b t, ∀ A ≥ l^(201/200:ℝ),
      ∀ u : completedHilbert.E, boundedEnergy (base c) A u →
      let T := broadRemainder Y P (l^32) j b t
      (∀ k, ‖T k u‖ ≤ A^102*‖u‖) ∧ ∃ z, Tendsto (fun k => T k u) atTop (𝓝 z) := by
  obtain ⟨l₀,h₀⟩ := eventually_atTop.mp (broad_remainder_windows Y P hδ ha)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop l₀] with l hl hl'
  intro j b t A hA u hu T
  have hle : l ≤ A := (Real.self_le_rpow_of_one_le hl (by norm_num : (1:ℝ) ≤ 201/200)).trans hA
  have hA₁ := hl.trans hle
  have hE : boundedEnergy (base c) (A^(201/200:ℝ)) u := boundedEnergy_mono
    (Real.self_le_rpow_of_one_le hA₁ (by norm_num)) hu
  obtain ⟨_,_,_,_,hData⟩ := h₀ A (hl'.trans hle) j b
  obtain ⟨W,hW,_,hCut⟩ := hData t (pow_le_pow_left₀ (zero_le_one.trans hl) hle 32)
  let M (k : ℕ) : Op completedHilbert := (base c).F.number.P (Iic (k:ℝ))
  refine ⟨fun k => ?_,W u,((W.continuous.tendsto u).comp
    (spectrum_Iic_tendsto (base c).F.number u)).congr fun k => (hCut k u hE).symm⟩
  have hMk : ‖M k u‖ ≤ ‖u‖ :=
    (fromSpectral (base c).F.number).toEvents.contract measurableSet_Iic _
  exact (congrArg norm (hCut k u hE)).le.trans
    ((W.le_of_opNorm_le hW _).trans (mul_le_mul_of_nonneg_left hMk
      (pow_nonneg (zero_le_one.trans hA₁) _)))

/-- Convergence of the removed part on the number graph is needed only
to identify the action at fixed L. This estimate carries no asymptotic price. -/
theorem broad_removed_limit (s : ℝ) (j : ℕ) (b : Bool)
    (v : (idealColourEnergyPower completedSectors c).domain) {z}
    (hz : Graph ((base c).F.number.power 3) v.1 z) :
    let keep := broadExtremeKeep Z.window.d b j s
    let T := fun i => if keep i then newtonCubicShell cube Z.window i v else 0
    Summable T ∧ ∀ t,
      Tendsto (fun n => Y.A t b n j v.1 - broadRemainder Y P s j b t n v.1)
        atTop (𝓝 (∑' i, T i)) := by
  intro keep T
  obtain ⟨hs,hLim⟩ := broad_pure_limit cube Z.window (broad_pure_summable Z.window)
    P.V P.action keep v hz
  refine ⟨hs,fun t => hLim.congr ?_⟩
  intro n
  let f := fun i => if keep i then P.V n i else 0
  have hf : Summable f := P.keep n keep
  have h := (ContinuousLinearMap.apply ℂ completedHilbert.E v.1).hasSum hf.hasSum
  have hSeries : HasSum (fun i => if keep i then P.V n i v.1 else 0) ((∑' i, f i) v.1) := by
    refine h.congr_fun fun i => ?_
    by_cases hi : keep i
    · simp only [f,ite_eq_left hi,ContinuousLinearMap.apply_apply]
    simp only [f,ite_eq_right hi,ContinuousLinearMap.apply_apply,zero_apply]
  change _ = Y.A t b n j v.1 - (Y.A t b n j v.1 - (∑' i,f i) v.1)
  rw [sub_sub_cancel]
  exact hSeries.tsum_eq

end QG.Scalar.Dynamics.Radiation
