import QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling
import QG.Scalar.Dynamics.Radiation.Counting.SharpBroadAction

/-! The centered Newton charge needs the first infrared weight only on its differentiated label. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields
open private weightAmp_of_bound from QG.Scalar.Integration.Calibration.WeightedAnnihilationParseval
open private newtonChargeWeight_abs_le_cap from QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The physical centered charge graph on the displaced and scaled input. -/
theorem broad_charge_centered {H : Hilbert} (S : Sectors H)
    (c : Constants) {L : ℝ} (hL : 0 < L) (B t : ℝ) {f : Amp} (hf : Amplitude f)
    (hfω : Amplitude (weightAmp (fun k => c.hbar*‖k‖) f))
    (hfw₁ : Amplitude (weightAmp (labelWeight 1) (weightAmp (newtonChargeWeight c L B t) f)))
    {X : Spectrum H}
    (hX : Stone X (fun s => S.displacement
      (s • (Complex.I • weightAmp (newtonChargeWeight c L B t) f))))
    {v z e l : H.E} (hz : Graph ((S.fock c.hbar).energy.power 1) v z)
    (he : Graph (Spectrum.operator ((newtonChargeComoving c L B t).spectral S)) v e)
    (hl : Graph X.operator v l) :
    let a := (pairAmp f (weightAmp (newtonChargeWeight c L B t) f)).re
    let U (x : H.E) := S.scaling L (S.displacement (L • f) x)
    Graph (((newtonColourCharge c B t).spectral S).mult (fun q => ((q - a : ℝ) : ℂ)))
      (U v) (U ((L⁻¹)^2 • e + L⁻¹ • l)) := by
  let w := newtonChargeWeight c L B t
  let hw := newtonChargeWeight_measurable c L B t
  let A := (newtonChargeComoving c L B t).spectral S
  let a := (pairAmp f (weightAmp w f)).re
  let D := S.displacement (L • f)
  have hfw : Amplitude (weightAmp w f) :=
    weightAmp_of_bound hf hw (sq_nonneg (L*t)) (newtonChargeWeight_abs_le_cap c L B t)
  have hComm : weightAmp (labelWeight 1) (weightAmp w f) =
      weightAmp w (weightAmp (labelWeight 1) f) := by
    funext k
    exact smul_comm _ _ _
  have hm : Measurable (fun q : ℝ => ((q / L - L*a : ℝ) : ℂ)) :=
    ((measurable_id.div_const L).sub_const _).complex_ofReal
  have h := broad_additive_action S c hL hw hf hfω hfw (hComm ▸ hfw₁) hX hz he hl
  have hPlus := graphSmul (A := A) hm h ((L⁻¹ : ℝ) : ℂ)
  have hFun : ((L⁻¹ : ℝ) : ℂ) • (fun q : ℝ => ((q / L - L*a : ℝ) : ℂ)) =
      fun q : ℝ => ((q / L^2 - a : ℝ) : ℂ) := by
    funext q
    simp only [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp
  change Graph (A.mult _) (D v) (((L⁻¹ : ℝ) : ℂ) • D (L⁻¹ • e + l)) at hPlus
  rw [hFun, ← map_smul, Complex.coe_smul, smul_add, smul_smul, ← pow_two] at hPlus
  have hBorel : Measurable (fun q : ℝ => ((q - a : ℝ) : ℂ)) :=
    (measurable_id.sub_const a).complex_ofReal
  exact (newton_charge_scaling_graph S c hL B t hBorel _ _).mp hPlus

end QG.Scalar.Dynamics.Radiation
