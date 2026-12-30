import QG.Scalar.Scattering.AnnularFrames.CellAnnularRestAction
import QG.Scalar.Scattering.Collision.Occupation.OccupationFibreLorentz

/-! The measurable Lorentz action preserves the entire velocity product law. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Function
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame Canonical.LogMass

set_option maxHeartbeats 850000

private instance (ϑ : Cutoff) (n : ℕ) : SFinite (occupationVelocityMass ϑ n) := by
  unfold occupationVelocityMass
  infer_instance

private instance : SFinite velocityMeasure := by
  unfold velocityMeasure
  infer_instance

theorem measurable_velocityRestMomentum (A : Lorentz) :
    Measurable (fun z : Space3 × Space3 => momentumMap (velocityRestRotation A z.1) z.2) := by
  change Measurable (fun z : Space3 × Space3 =>
    (rest (velocityFour (velocityAction A z.1)) (A.L (boostTo (velocityFour z.1) (nullVec z.2)))).2)
  have hvelocity : Measurable velocityFour := by unfold velocityFour; fun_prop
  have hLorentz : Measurable (A.L : Four → Four) :=
    A.L.toContinuousLinearEquiv.continuous.measurable
  have hboost : Measurable (fun z : Four × Four => boostTo z.1 z.2) := by
    unfold boostTo invariantMass minkowski
    fun_prop
  have hrest : Measurable (fun z : Four × Four => (rest z.1 z.2).2) := by
    unfold rest boostTo invariantMass minkowski
    fun_prop
  have hnull : Measurable nullVec := by unfold nullVec; fun_prop
  have hlu : Measurable (fun z : Space3 × Space3 => velocityFour (velocityAction A z.1)) :=
    hvelocity.comp (measurable_snd.comp (hLorentz.comp (hvelocity.comp measurable_fst)))
  have hlk : Measurable (fun z : Space3 × Space3 => A.L (boostTo (velocityFour z.1) (nullVec z.2))) :=
    hLorentz.comp (hboost.comp ((hvelocity.comp measurable_fst).prodMk
      (hnull.comp measurable_snd)))
  exact hrest.comp (hlu.prodMk hlk)

private theorem restMomentum_measurePreserving (R : Lorentz) (hR : R.L (1,0) = (1,0)) (n : ℕ) :
    MeasurePreserving (fun q : Shell (2+n) => momentumMap R ∘ q)
      (occupationRestMeasure n) (occupationRestMeasure n) := by
  have hm : Measurable (fun q : Shell (2+n) => momentumMap R ∘ q) :=
    Measurable.of_eval fun j => (continuous_momentumMap R).measurable.comp (measurable_pi_apply j)
  refine ⟨hm, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hm]
  have hleft := lintegral_occupationRestMeasure n (hf.comp hm)
  have hright := lintegral_occupationRestMeasure n hf
  have h := occupationFibreIntegral_lorentz R n (1,0) hf
  rw [hR] at h
  exact hleft.trans (h.symm.trans hright.symm)

theorem occupationVelocityAction_measurePreserving (ϑ : Cutoff) (A : Lorentz) (n : ℕ) :
    MeasurePreserving (occupationVelocityAction A (n := n)) (occupationVelocityProduct ϑ n)
      (occupationVelocityProduct ϑ n) := by
  let g (u : Space3) (q : Shell (2+n)) := momentumMap (velocityRestRotation A u) ∘ q
  have hg : Measurable (uncurry g) := by
    refine Measurable.of_eval fun i => ?_
    let f (z : Space3 × Shell (2+n)) : Space3 × Space3 := (z.1, z.2 i)
    have hi : Measurable (fun q : Shell (2+n) => q i) := measurable_pi_apply i
    have hf : Measurable f := measurable_fst.prodMk (hi.comp measurable_snd)
    change Measurable ((fun z : Space3 × Space3 => momentumMap (velocityRestRotation A z.1) z.2) ∘ f)
    exact (measurable_velocityRestMomentum A).comp hf
  have hg_map : ∀ᵐ u ∂velocityMeasure,
      Measure.map (g u) (occupationRestMeasure n) = occupationRestMeasure n :=
    ae_of_all _ fun u => (restMomentum_measurePreserving (velocityRestRotation A u)
      (velocityRestRotation_unit A u) n).map_eq
  exact (MeasurePreserving.id (occupationVelocityMass ϑ n)).prod
    ((velocityAction_measurePreserving A).skew_product hg hg_map)

theorem occupationPacket_lorentz_measurePreserving (c : Constants) (ϑ : Cutoff) (A : Lorentz)
    (n : ℕ) :
    MeasurePreserving (fun p : Shell (2+n) => momentumMap A ∘ p)
      (occupationPacketMeasure n) (occupationPacketMeasure n) := by
  let p := occupationVelocityShell ϑ (n := n)
  let q := occupationVelocityCoordinates ϑ (n := n)
  let f := occupationVelocityAction A (n := n)
  let g (k : Shell (2+n)) := momentumMap A ∘ k
  have hg : Measurable g := Measurable.of_eval fun i =>
    (continuous_momentumMap A).measurable.comp (measurable_pi_apply i)
  have he : p ∘ (f ∘ q) =ᵐ[occupationPacketMeasure n] g := by
    filter_upwards [ae_occupationVelocityShell_coordinates c ϑ n] with k hk
    change occupationVelocityShell ϑ (occupationVelocityAction A (occupationVelocityCoordinates ϑ k)) =
      momentumMap A ∘ k
    rw [occupationVelocityShell_action]
    exact congrArg (fun v => momentumMap A ∘ v) hk
  refine ⟨hg, ?_⟩
  rw [← Measure.map_congr he]
  exact ((measurePreserving_occupationVelocityShell ϑ n).comp
    ((occupationVelocityAction_measurePreserving ϑ A n).comp
      (measurePreserving_occupationVelocityCoordinates ϑ n))).map_eq

end QG.Scalar.Scattering.AnnularFrame
