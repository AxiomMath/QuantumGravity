import QG.Scalar.Scattering.Collision.Angular.MixedAngularInteriorJets
import QG.Scalar.Scattering.PairComparison.PairScaleLog

/-! The cap bound on the full angular and spin product measure. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel


private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : IsFiniteMeasure angularPhase := by
  unfold angularPhase
  infer_instance

private def angularJetCaps (ε : ℝ) : Set (AngularIndex × AngularIndex) :=
  {z | pairFraction z.2.1 z.1.1 ≤ ε}

private theorem measurableSet_angularJetCaps (ε : ℝ) : MeasurableSet (angularJetCaps ε) := by
  apply measurableSet_le _ measurable_const
  unfold pairFraction
  exact (by fun_prop : Continuous (fun z : AngularIndex × AngularIndex =>
    (1 - ⟪z.2.1.val, z.1.1.val⟫_ℝ) / 2 * (1 - (1 - ⟪z.2.1.val, z.1.1.val⟫_ℝ) / 2))).measurable

private theorem angularPhase_movingCaps_le {ε : ℝ} (hε : 0 < ε) :
    (angularPhase.prod angularPhase).real (angularJetCaps ε) ≤
      288 * ε * (angularPhase.prod angularPhase).real univ := by
  let ν := angularPhase
  have hε' : 0 ≤ 288 * ε := by positivity
  have hrow (z : AngularIndex) :
      ν {y : AngularIndex | (z,y) ∈ angularJetCaps ε} ≤ ENNReal.ofReal (288*ε) * ν univ := by
    let S : Set Angle := {u | pairFraction z.1 u ≤ ε}
    have he : {y : AngularIndex | (z,y) ∈ angularJetCaps ε} = S ×ˢ (univ : Set Hel) := by
      ext y
      simp [angularJetCaps, S, pairFraction_comm y.1 z.1]
    rw [he]
    simp only [ν, angularPhase, Measure.prod_prod, ← univ_prod_univ]
    rw [← mul_assoc]
    gcongr
    have hs := phaseTwo_pair_caps_le z.1 hε
    change phaseTwo.real S ≤ 288*ε*phaseTwo.real univ at hs
    rw [← ENNReal.ofReal_toReal (measure_ne_top phaseTwo S), ← ENNReal.ofReal_toReal (measure_ne_top phaseTwo univ),
      ← ENNReal.ofReal_mul hε']
    exact ENNReal.ofReal_le_ofReal hs
  have hcap : (ν.prod ν) (angularJetCaps ε) ≤ ENNReal.ofReal (288*ε) * (ν.prod ν) univ := by
    rw [Measure.prod_apply (measurableSet_angularJetCaps _)]
    calc
      _ ≤ ∫⁻ _ : AngularIndex, ENNReal.ofReal (288*ε) * ν univ ∂ν :=
        lintegral_mono hrow
      _ = _ := by rw [lintegral_const, mul_assoc, ← Measure.prod_prod, univ_prod_univ]
  change ((ν.prod ν) (angularJetCaps ε)).toReal ≤ 288*ε*((ν.prod ν) univ).toReal
  rw [← ENNReal.toReal_ofReal hε', ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hcap

end QG.Scalar.Scattering
