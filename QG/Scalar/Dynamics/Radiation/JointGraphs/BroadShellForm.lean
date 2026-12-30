import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadOrderedForm
import QG.Scalar.Dynamics.Radiation.SoftModes.BroadKernelForm
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadShellPrice

/-! Uniform quadratic form estimate for each retained contact on either
graph. Use one common price for the masked and the unmasked terms. -/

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

set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

variable {δ a : ℝ} {E : Spectrum completedHilbert}

private theorem broad_pair_jet_bound (hδ : 0 < δ) (ha : 0 < a) :
    ∃ M ≥ (1:ℝ), ∀ {u A : ℝ}, 2 ≤ u → u ≤ A → ∀ x z,
      let χ := newtonColourLogFactor δ a u
      let ψ := newtonColourAffineFactor δ u
      |deriv χ x| ≤ M*A^2 ∧ |deriv ψ z| ≤ M*A^2 ∧
        |iteratedDeriv 2 χ x| ≤ M*A^2 ∧ |iteratedDeriv 2 ψ z| ≤ M*A^2 := by
  obtain ⟨M,hM,h⟩ := newtonColourFactor_jet_bound hδ ha 2
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro u A hu huA x z χ ψ
  have hP : M*u^2 ≤ max 1 M*A^2 :=
    mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (by linarith) huA _)
      (sq_nonneg _) (hM.trans (le_max_right _ _))
  simpa only [χ,ψ,Real.norm_eq_abs,iteratedDeriv_one] using
    And.intro ((h u hu 1 (by decide) x).1.trans hP)
      (And.intro ((h u hu 1 (by decide) z).2.trans hP)
        (And.intro ((h u hu 2 le_rfl x).1.trans hP) ((h u hu 2 le_rfl z).2.trans hP)))

theorem broad_shell_form (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (hδ : 0 < δ) (ha : 0 < a) (hE : E = Jc ∨ E = Ec) (p : ℕ) (hp : 1 ≤ p) :
    ∃ K ≥ (0:ℝ), ∀ {l A : ℝ} (hl : 1 ≤ l) {y : Amp}, SmoothEnergy y →
      BroadShellBounds w l y p A → ∀ {hf : Amplitude (toAmp c y)} (j i : ℕ),
      idealColourCutRadius w i ≤ l^32 → ∀ Y : EndJ,
      BroadNearJoint C w δ a j i hl hf Y ∨ BroadKernel C w i hl hf Y →
      let s := idealColourCutRadius w i
      BroadImaginary Jc E p Y (K*A^131*Real.sqrt (min (l/s) (s/l))) := by
  obtain ⟨kq,hq,hQ⟩ := broad_kernel_form C w hE p hp
  obtain ⟨kv,hv,hV⟩ := broad_velocity_weight C w
  obtain ⟨ks,hs,hS⟩ := broad_scalar_local C w
  obtain ⟨km,hm,hM⟩ := broad_pair_jet_bound hδ ha
  obtain ⟨kp,hk,hK⟩ := broad_pair_rate c E p hE
  obtain ⟨K,hC,hCost⟩ := broad_shell_price p hq hv hs hm hk c.quantum
  refine ⟨K,hC,?_⟩
  intro l A hl y hy hA hf j i hi Y hY s
  let u := wickVertexDyadicStageLength (w.J i)
  let f := toAmp c y
  let d := normAmp (idealColourLocalCenter w i (dilate l (l • f)))
  let V := kq * (u^122 * s⁻¹ * d) * (1+l/s)^(p+p+1) * (1+s/l)
  have hl₀ := zero_lt_one.trans_le hl
  have hr : 0 < s := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 1 ≤ u := (idealColourCut_stage w i).1
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hOne := hA.one
  have hm₀ := zero_le_one.trans hm
  have hV₀ : 0 ≤ V := by unfold V; positivity
  obtain ⟨hiA,huA,hCut,hLow⟩ := hA.shell i hi
  have hPrice := hCost hl₀ hr hu huA hd hOne hCut hLow
  have hKern : ∀ Q : EndJ, BroadKernel C w i hl hf Q → BroadImaginary Jc E p Q V :=
    fun _ h => hQ hl i hy h
  rcases hY with h | h
  · have hi₂ : 2 ≤ w.J i := le_trans (by norm_num) (w.stage i).1
    have hα : |newtonCubicScalar C w i l f/l^2| ≤ (ks*u^122/s*d^3)/l^2 := by
      rw [abs_div,abs_of_nonneg (sq_nonneg l)]
      exact div_le_div_of_nonneg_right (hS hl i hf) (sq_nonneg _)
    refine (h.form hE hA hk hK (one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hOne))
      (hM hi₂ hiA) (hV hl i (p+1) hf).2.2 hV₀ hKern).mono (le_trans ?_ hPrice)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hα (by positivity))
  · refine (hKern Y h).mono (le_trans ?_ hPrice)
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

end QG.Scalar.Dynamics.Radiation
