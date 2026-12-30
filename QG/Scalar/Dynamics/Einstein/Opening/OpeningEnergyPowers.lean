import QG.Scalar.Fields.Newton.Profiles.NewtonFreeExact
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicStone
import QG.Scalar.Integration.Calibration.SelectedReceiverOffScale
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInput
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadJetAlgebra

/-! Exact centered laboratory energy powers on the incident joint core. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Recognition QG.Spectral Radiation
open QG.Scalar.Integration (ordinaryFreeEnergyLinearLabel)
open private ordinary_linearLabel_budget center_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private graph_power from QG.Scalar.Integration.Calibration.SelectedReceiverOffScale

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The scaled laboratory energy, centered at its coherent mean, has
every power represented by the same controlled map on the joint core. -/
theorem opening_energy_powers (c : Constants) {L b : ℕ → ℝ} {f : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hx : MiddleInput b f) (hb : Tendsto b atTop (𝓝 0)) :
    let Jc := completedSectors.jointEnergy c.hbar 1
    let E := (completedSectors.fock c.hbar).energy
    let U (n : ℕ) := (completedSectors.displacement (L n • f n)).trans
      (completedSectors.scaling (L n))
    ∃ (a : ℕ → ℝ) (K : ℕ → Module.End ℂ (movingEnergyCore Jc)),
      BroadControlled Jc L K ∧ ∀ᶠ n in atTop, ∀ i : ℕ, ∀ v : movingEnergyCore Jc,
        Graph (E.mult ((fun t : ℝ => ((t-a n : ℝ) : ℂ))^i)) (U n v.1) (U n (((K n)^i) v).1) := by
  intro Jc E U
  let g (n : ℕ) := ordinaryFreeEnergyLinearLabel c.hbar (f n)
  have hg (n : ℕ) : Amplitude (g n) := amplitude_smul _
    (center_budget c.quantum.le (hx.valid n) (by decide : 0 < (1 : ℕ)) (hx.weighted n 1)).1
  have hgW (n m : ℕ) : Amplitude (weightAmp (labelWeight m) (g n)) ∧
      normAmp (weightAmp (labelWeight m) (g n)) ≤
        c.hbar * normAmp (weightAmp (labelWeight (m+1)) (f n)) :=
    ordinary_linearLabel_budget c.quantum.le (hx.valid n) le_rfl (hx.weighted n (m+1))
  obtain ⟨B, hB, hLift⟩ := newton_joint_stone completedSectors c
  choose X R hX hR hRBound using fun n => hLift (hg n) (fun m => (hgW n m).1)
  obtain ⟨A, hA, hABound⟩ := movingCore_lift (E := Jc) E.operator 1 (fun _ => 1) (by
    intro m v
    obtain ⟨z, w, hz, hw, hNorm⟩ := completedSectors.energy_jointPower c.quantum zero_le_one m
      (movingCorePower_graph Jc (m+1) v)
    exact ⟨z, hz, w, hw, by simpa only [one_mul] using hNorm⟩)
  have hConst (D : ℝ) : subpower atTop L (fun _ => D) 0 := by
    intro p hp
    simpa only [Function.comp_apply, zero_add] using
      ((tendsto_rpow_atTop hp).comp hL).eventually_ge_atTop |D|
  have hFree : BroadControlled Jc L (fun _ => A) :=
    BroadControlled.of_bounds hL
      (fun m => ⟨m+1, fun _ => 1, hConst 1, .of_forall fun _ => hABound m⟩)
  have hLine : BroadControlled Jc L R := by
    apply BroadControlled.of_bounds hL
    intro m
    obtain ⟨D, hD, hSize⟩ := hx.size (m+2)
    refine ⟨m+1, fun _ => B m * (c.hbar * D), hConst _, ?_⟩
    filter_upwards [hSize, hb.eventually_lt_const zero_lt_one] with n hn hb₁
    apply movingCoreBound_mono _ (hRBound n m)
    exact mul_le_mul_of_nonneg_left ((hgW n (m+1)).2.trans
      (mul_le_mul_of_nonneg_left (hn.trans (mul_le_of_le_one_right hD hb₁.le)) c.quantum.le)) (hB m)
  let a (n : ℕ) := L n * (pairAmp (f n) (weightAmp (fun k => c.hbar * ‖k‖) (f n))).re
  let K (n : ℕ) := (L n : ℂ)⁻¹ • A + R n
  refine ⟨a, K, ?_, ?_⟩
  · simpa only [K, pow_one] using (hFree.inv_scale hL 1).add hLine
  · filter_upwards [hL.eventually_gt_atTop (0 : ℝ)] with n hn
    let d (t : ℝ) : ℂ := (t-a n : ℝ)
    have hd : Measurable d := (measurable_id.sub_const (a n)).complex_ofReal
    apply graph_power (K n) (U n) hd
    intro v
    have hEnergy := newton_free_exact (c := c) completedSectors hn (hx.valid n) (hx.weighted n)
      (hX n) (hA v) (hR n v)
    have hSymbol : d + (fun _ : ℝ => (a n : ℂ)) = freq := by
      funext t
      change ((t-a n : ℝ) : ℂ) + (a n : ℂ) = (t : ℂ)
      rw [← Complex.ofReal_add, sub_add_cancel]
    have hCentered := graphAddIff (f := d) (w := U n ((K n) v).1)
      hd measurable_const (graphConst E (U n v.1) (a n : ℂ))
    rw [hSymbol] at hCentered
    apply hCentered.mp
    rw [← map_smul, ← map_add, Complex.coe_smul]
    have hValue : ((K n) v).1 = (L n)⁻¹ • (A v).1 + (R n v).1 := by
      change (L n : ℂ)⁻¹ • (A v).1 + (R n v).1 = _
      rw [← Complex.ofReal_inv, Complex.coe_smul]
    rw [hValue, add_comm ((L n)⁻¹ • (A v).1), add_comm _ (a n • v.1), ← add_assoc]
    exact hEnergy

end QG.Scalar.Dynamics.Einstein
