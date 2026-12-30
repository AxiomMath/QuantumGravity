import QG.Scalar.Dynamics.Radiation.SoftModes.BroadDifferential
import QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval

/-! Imaginary charge multipliers on the screened space. -/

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

open private pair_move_weight from QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval
open private broad_charge_label_bound broad_charge_weight_continuous
  from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadChargeContinuous
open private newtonChargeWeight_abs_le_cap from QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling
open private broad_linear_weight_smul from QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadLinear

/-- All charges, including both profile arguments, have zero real
radial form regardless of the size of the multiplier. -/
theorem broad_charge_radial (c : Constants) (l B t : ℝ) (x : ValidAmp) :
    (pairAmp x.1 (broadChargeDirection c l B t x)).re = 0 := by
  let w := newtonChargeWeight c l B t
  have e := pair_conj x.1 (weightAmp w x.1)
  rw [pair_move_weight] at e
  have h := congrArg Complex.im e
  rw [Complex.conj_im] at h
  unfold broadChargeDirection
  rw [pair_smul_right,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul]
  change 0 - (pairAmp x.1 (weightAmp w x.1)).im = 0
  linarith

theorem broad_charge_differential (c : Constants) (l B t : ℝ) (I : Set ℝ) :
    BroadDifferential I (fun _ => broadChargeDirection c l B t) := by
  let w := newtonChargeWeight c l B t
  constructor
  · intro x hc
    have hx (s : ℝ) := (x s).2
    obtain ⟨hA,hC⟩ := broad_charge_weight_continuous hx hc
      (newtonChargeWeight_measurable c l B t) (sq_nonneg _)
      (newtonChargeWeight_abs_le_cap c l B t)
    refine ⟨fun s _ => amplitude_smul _ (hA s),?_,?_,(broad_charge_continuous c l B t hx hc).2⟩
    · intro s _ m
      obtain ⟨C,hC,hB⟩ := broad_charge_label_bound c l B t m
      have hM := (LabelBounds.measurable_labelWeight m).mul (newtonChargeWeight_measurable c l B t)
      have hW := (broad_charge_weight_continuous hx hc hM hC hB).1 s
      unfold broadChargeDirection
      rw [broad_linear_weight_smul]
      exact amplitude_smul _ hW
    · exact (hC.const_smul Complex.I).congr fun s _ => ampLp_smul _ (hA s)
  · intro _ _ x z
    simp only [broadChargeDirection,pair_smul_right,Complex.mul_im,Complex.I_re,Complex.I_im,
      zero_mul,one_mul,zero_add]
    have e := pair_conj z.1 (weightAmp w x.1)
    rw [pair_move_weight] at e
    simpa only [Complex.conj_re] using congrArg Complex.re e

end QG.Scalar.Dynamics.Radiation
