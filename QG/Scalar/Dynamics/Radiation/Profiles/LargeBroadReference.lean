import QG.Scalar.Dynamics.Radiation.Profiles.BroadReference

/-! The reference compression agrees with the cubic graph on the interior
of the energy window. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges)
open private idealColourCut_row_price idealColourCut_row_unique
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutNorm

set_option autoImplicit false

variable {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)

/-- On an input supported below the chosen ceiling, the reference is the
output compression of the cubic graph. -/
theorem broad_reference_apply {D : ℝ} (hD : 0 ≤ D) (i : ℕ)
    (v : (idealColourEnergyPower completedSectors c).domain)
    (hv : boundedEnergy (base c) D v.val) :
    broadReference C w hD i v.val =
      (base c).F.energy.P (Iic D) (newtonCubicShell C w i v) := by
  obtain ⟨V, hV, hLimit⟩ := newton_cubic_reference C w
  let d (k : ℕ) : ℝ := (2*w.C₁+1)*((k : ℝ)+1)
  let Q : Op completedHilbert := (base c).F.energy.P (Iic D)
  have hC₁ : 0 ≤ 2*w.C₁ := by linarith [w.energy, c.quantum]
  have hTop : Tendsto d atTop atTop :=
    tendsto_atTop_mono (fun k => by
      dsimp only [d]
      nlinarith [mul_nonneg hC₁ (Nat.cast_nonneg (α := ℝ) k)]) tendsto_natCast_atTop_atTop
  have hStable : ∀ᶠ k in atTop,
      broadReference C w hD i v.val = Q (idealColourCutShell w completedSectors i (V k i) v.val) := by
    filter_upwards [hTop.eventually (eventually_ge_atTop D)] with k hk
    have hCompat := idealColourCut_reference_compatibility C (ramp c) (profile c)
      w completedSectors i hk (broadReferenceRow C w hD i) (V k i)
      (broad_reference_row C w hD i) (hV k i)
    have hEval := DFunLike.congr_fun hCompat v.val
    change Q (idealColourCutShell w completedSectors i (V k i) (Q v.val)) =
      broadReference C w hD i v.val at hEval
    rw [show Q v.val = v.val from hv] at hEval
    exact hEval.symm
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hStable)
    ((Q.continuous.tendsto _).comp (hLimit i v))

/-- The exact transfer width of the finite reference rows also holds for the
limit on the cubic graph domain. -/
theorem broad_cubic_energy (i : ℕ) (v : (idealColourEnergyPower completedSectors c).domain)
    {B : ℝ} (hv : boundedEnergy (base c) B v.val) :
    boundedEnergy (base c) (B + 2*w.C₁/idealColourCutRadius w i) (newtonCubicShell C w i v) := by
  obtain ⟨V, hV, hLimit⟩ := newton_cubic_reference C w
  obtain ⟨_, _, hRows⟩ := idealColourCut_row_price C (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 w completedSectors
  let Q : Op completedHilbert := (base c).F.energy.P (Iic (B + 2*w.C₁/idealColourCutRadius w i))
  change Q (newtonCubicShell C w i v) = newtonCubicShell C w i v
  apply (isClosed_eq Q.continuous continuous_id).mem_of_tendsto (hLimit i v)
  refine Eventually.of_forall fun k => ?_
  let d : ℝ := (2*w.C₁+1)*((k : ℝ)+1)
  have hd : 0 ≤ d := by
    have hC₁ : 0 ≤ 2*w.C₁ := by linarith [w.energy, c.quantum]
    dsimp only [d]
    positivity
  obtain ⟨U, hU, _, hTransfer⟩ := hRows i d hd _ _
    (idealColourCut_reference_bounded w d i) (idealColourCut_reference_cutoff w d i)
  rw [idealColourCut_row_unique hU (hV k i)] at hTransfer
  have hEval := DFunLike.congr_fun (hTransfer B) v.val
  change Q (idealColourCutShell w completedSectors i (V k i) ((base c).F.energy.P (Iic B) v.val)) =
    idealColourCutShell w completedSectors i (V k i) ((base c).F.energy.P (Iic B) v.val) at hEval
  rwa [show (base c).F.energy.P (Iic B) v.val = v.val from hv] at hEval

/-- The compression can be removed on a column whose input and transfer
width fit below the ceiling. -/
theorem broad_reference_interior {D : ℝ} (hD : 0 ≤ D) (i : ℕ)
    (v : (idealColourEnergyPower completedSectors c).domain)
    {B : ℝ} (hv : boundedEnergy (base c) B v.val)
    (hB : B + 2*w.C₁/idealColourCutRadius w i ≤ D) :
    broadReference C w hD i v.val = newtonCubicShell C w i v := by
  have hWidth : 0 ≤ 2*w.C₁/idealColourCutRadius w i :=
    div_nonneg (by linarith [w.energy, c.quantum]) (zero_le_one.trans (idealColourCut_radius_one w i))
  have hInput : boundedEnergy (base c) D v.val :=
    boundedEnergy_mono ((le_add_of_nonneg_right hWidth).trans hB) hv
  exact (broad_reference_apply C w hD i v hInput).trans
    (boundedEnergy_mono hB (broad_cubic_energy C w i v hv))

end QG.Scalar.Dynamics.Radiation
