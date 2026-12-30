import QG.Scalar.Dynamics.Radiation.SoftModes.BroadInsertion
import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadCentered
import QG.Scalar.Fields.Newton.Profiles.NewtonChargePowers

/-! Powers of the physical centering on the full fitted label. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

open private graph_power from QG.Scalar.Integration.Calibration.SelectedReceiverOffScale
open private softConcentration_labels from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentration
open private softLabel_unscaled from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel

theorem broad_charge_powers (c : Constants) {L : ℝ} (hL : 0 < L)
    (B t : ℝ) {y : Amp} (hy : SmoothEnergy y) (hf : Amplitude (toAmp c y))
    (T : NewtonProfileInsertion completedSectors c L B t (toAmp c y)) :
    let S := completedSectors
    let E := (S.fock c.hbar).energy
    let f := toAmp c y
    let a := newtonProfileCentre c L B t f
    let U := (S.displacement (L • f)).trans (S.scaling L)
    let d (q : ℝ) := ((q-a:ℝ):ℂ)
    let K := ((L⁻¹:ℝ):ℂ) • T.linear + ((L⁻¹:ℝ):ℂ)^2 • T.additive
    ∀ (n : ℕ) (v : movingEnergyCore E),
      Graph (((newtonColourCharge c B t).spectral S).mult (d^n)) (U v.1) (U ((K^n) v).1) := by
  intro S E f a U d K
  have hd : Measurable d := (measurable_id.sub_const a).complex_ofReal
  apply graph_power K U hd
  intro v
  let g := weightAmp (newtonChargeWeight c L B t) f
  have hg : Amplitude (weightAmp (labelWeight 1) (Complex.I • g)) :=
    (broad_charge_label c 1 hy hf L B t).2.1
  have hComm : weightAmp (labelWeight 1) (Complex.I • g) =
      Complex.I • weightAmp (labelWeight 1) g := by
    funext k
    exact smul_comm (labelWeight 1 k : ℂ) Complex.I (g k)
  have hg' : Amplitude (weightAmp (labelWeight 1) g) := by
    rw [hComm] at hg
    simpa only [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] using
      amplitude_smul (-Complex.I) hg
  have hfω := (softConcentration_labels c 0 hf (softLabel_unscaled c hy 2).1).1
  have hOutput : (K v).1 = (L⁻¹)^2 • (T.additive v).1 + L⁻¹ • (T.linear v).1 := by
    change ((L⁻¹:ℝ):ℂ) • (T.linear v).1 + ((L⁻¹:ℝ):ℂ)^2 • (T.additive v).1 = _
    rw [← Complex.ofReal_pow,Complex.coe_smul,Complex.coe_smul,add_comm]
  rw [hOutput]
  exact broad_charge_centered S c hL B t hf hfω hg' T.stone
    (by simpa only [Nat.cast_one] using movingCorePower_graph E 1 v)
    (T.additive_graph v) (T.linear_graph v)

end QG.Scalar.Dynamics.Radiation
