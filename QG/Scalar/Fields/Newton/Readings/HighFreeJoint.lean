import QG.Boson.JointFlight
import QG.Scalar.Fields.Transfers.MovingOrderedGraph
import QG.Scalar.Dynamics.Einstein.Rotations.TinyRadial
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadLabels
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadAdditiveStone
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentrationLinear
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock
import QG.Scalar.Dynamics.Radiation.Counting.SharpBroadAction

/-! The exact displaced free graph on the joint energy core. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Dynamics.Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open private tiny_scaled_graph from QG.Scalar.Dynamics.Einstein.Rotations.TinyRadial
open private softLabel_unscaled softLabel_size from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private softConcentration_labels from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentration
open private softConcentration_half_energy from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentrationLinear
open private halfOrder from QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "Core[" c "]" => movingEnergyCore (completedSectors.jointEnergy (Constants.hbar c) 1)

private theorem high_free_energy_exists (c : Constants) :
    ∃ A : Module.End ℂ Core[c],
      (∀ v, Graph (base c).F.energy.operator v.val (A v).val) ∧
      ∀ m, movingCoreBound A m (m+1) 1 := by
  apply movingCore_lift (E := completedSectors.jointEnergy c.hbar 1)
    (base c).F.energy.operator 1 (fun _ => 1)
  intro m v
  obtain ⟨w, z, hw, hz, hNorm⟩ := completedSectors.energy_jointPower c.quantum zero_le_one m
    (movingCorePower_graph (completedSectors.jointEnergy c.hbar 1) (m+1) v)
  exact ⟨w, hw, z, hz, by simpa only [one_mul] using hNorm⟩

/-- The free energy restricted to the common domain of the joint energy powers. -/
def highFreeEnergy (c : Constants) : Module.End ℂ Core[c] :=
  (high_free_energy_exists c).choose

theorem high_free_energy_graph (c : Constants) (v : Core[c]) :
    Graph (base c).F.energy.operator v.val (highFreeEnergy c v).val :=
  (high_free_energy_exists c).choose_spec.1 v

theorem high_free_energy_bound (c : Constants) (m : ℕ) :
    movingCoreBound (highFreeEnergy c) m (m+1) 1 :=
  (high_free_energy_exists c).choose_spec.2 m

/-- The coherent centre, inverse-scaled free energy and ordinary Stone
action give the full free-energy graph in the pulsed laboratory frame. -/
theorem high_free_joint (c : Constants) {l : ℝ} (hl : 0 < l)
    {y : Amp} (hy : SmoothEnergy y) (hf : Amplitude (toAmp c y)) (v : Core[c]) :
    let f := toAmp c y
    let g := Complex.I • weightAmp (fun k => c.hbar * ‖k‖) f
    let U : Unitary completedHilbert completedHilbert :=
      pulseLabFrame (base c) completedSectors l (l • f)
    let d := l * xNorm 0 y ^ 2
    ∃ q : completedHilbert.E,
      (∀ X : Spectrum completedHilbert, Stone X (fun r => completedSectors.displacement (r • g)) →
        Graph X.operator v.val q) ∧
      Graph (base c).F.energy.operator (U v.val) (d • U v.val + U (l⁻¹ • (highFreeEnergy c v).val + q)) := by
  intro f g U d
  let S := completedSectors
  let E := (S.fock c.hbar).energy
  let ω (k : Space3) := c.hbar * ‖k‖
  have hω : Measurable ω := measurable_const.mul measurable_norm
  let A := (sharpAdditiveObservable ω hω).spectral S
  let e := (highFreeEnergy c v).val
  have he : Graph E.operator v.val e := high_free_energy_graph c v
  have hOrder : Graph (E.power 1) v.val (e + v.val) := (powerOne E _ _).mpr he
  have hUnit (k : Space3) : |ω k| ≤ 1 * (c.hbar * ‖k‖) := by
    rw [one_mul, abs_of_nonneg (mul_nonneg c.quantum.le (norm_nonneg _))]
  obtain ⟨hfω, _, hLabel, _⟩ := softConcentration_labels c 0 hf (softLabel_unscaled c hy 2).1
  have hfω₁ : Amplitude (weightAmp ω (weightAmp (labelWeight 1) f)) :=
    (broad_additive_weight hω zero_le_one hUnit hf (show 1+1 ≤ 2 by decide)
      (broad_positive_valid c hy hf 2)).1
  have hg : Amplitude g := amplitude_smul _ hfω
  obtain ⟨X, hX⟩ := ordinaryStone_exists S hg
  obtain ⟨_, hu, _⟩ := powerMono (S.energyScale c.quantum).nonnegative
    (show (0 : ℝ) + halfOrder ≤ 1 by norm_num [halfOrder]) hOrder
  obtain ⟨_, _, hHalf⟩ := softConcentration_half_energy (c := c) S 0
  obtain ⟨q, hq, _⟩ := hHalf 0 le_rfl (by simp) hg hLabel hX hu
  refine ⟨q, fun X' hX' => (hX'.2 v.val q).mp ((hX.2 v.val q).mpr hq), ?_⟩
  have hDiag (ψ : ℝ → ℂ) (hψ : Measurable ψ) (u z : completedHilbert.E) :
      Graph (A.mult ψ) u z ↔ Graph (E.mult ψ) u z := by
    change Graph (((sharpAdditiveObservable ω hω).spectral S).mult ψ) u z ↔ _
    rw [(sharpAdditiveObservable ω hω).spectral_graph S hψ u z, S.energy_graph hψ u z]
    simp only [freeTotal_time, sharpAdditiveObservable, ω]
  have heA : Graph (Spectrum.operator A) v.val e := (hDiag freq freqMeas _ _).mpr he
  let V := S.displacement (l • f)
  let w : completedHilbert.E := l⁻¹ • e + q
  let a := (pairAmp f (weightAmp ω f)).re
  let F (t : ℝ) : ℂ := (t / l - l * a : ℝ)
  have hF : Measurable F := by unfold F; fun_prop
  have hSet : Graph (E.mult F) (V v.val) (V w) :=
    (hDiag F hF _ _).mp (broad_additive_action S c hl hω hf hfω hfω hfω₁ hX hOrder heA hq)
  have hCentre : l * a = d := by
    have hOne := softLabel_size c hy (L := 1) (by norm_num)
    dsimp only at hOne
    rw [one_smul, one_pow, one_mul] at hOne
    have ha : a = normAmp y ^ 2 := add_left_cancel hOne
    change l * a = l * xNorm 0 y ^ 2
    rw [ha, xNorm_zero_eq_normAmp]
  let J (t : ℝ) : ℂ := (t - d : ℝ)
  have hSymbol : (fun t => F (l*t)) = J := by
    funext t
    dsimp only [F, J]
    rw [mul_comm l t, mul_div_cancel_right₀ _ hl.ne', hCentre]
  have hCentered : Graph (E.mult J) (U v.val) (U w) := by
    have hScaled := (tiny_scaled_graph (x := base c) S rfl hl hF (V v.val) (V w)).mpr hSet
    rw [hSymbol] at hScaled
    exact hScaled
  have hFreq : J + (fun _ => (d : ℂ)) = freq := by
    funext t
    change ((t-d : ℝ) : ℂ) + (d : ℂ) = (t : ℂ)
    rw [← Complex.ofReal_add, sub_add_cancel]
  have hSum := graphAdd (show Measurable J by unfold J; fun_prop) measurable_const hCentered
    (graphConst E (U v.val) (d : ℂ))
  rw [hFreq, Complex.coe_smul, add_comm] at hSum
  exact hSum

end QG.Scalar.Fields
