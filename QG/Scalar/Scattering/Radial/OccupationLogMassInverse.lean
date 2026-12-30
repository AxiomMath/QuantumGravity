import QG.Scalar.Scattering.Radial.OccupationLogMassProduct
import QG.Scalar.Scattering.Radial.OccupationPacketNorm

/-! Almost-everywhere inverse of the physical log-mass coordinates. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

def occupationLogMassCoordinates (ϑ : Cutoff) {n : ℕ} (p : Shell (2+n)) :
    OccupationLogMassSpace n :=
  (((total p).2, restShape p), logCoordinate ϑ (total p))

theorem measurable_occupationLogMassCoordinates (ϑ : Cutoff) (n : ℕ) :
    Measurable (occupationLogMassCoordinates ϑ (n := n)) := by
  have hq : Measurable (restShape (n := 2+n)) := by
    refine Measurable.of_eval fun j => ?_
    unfold restShape rest boostTo total nullVec invariantMass minkowski
    fun_prop
  have hp : Measurable (total (n := 2+n)) := by
    unfold total nullVec
    fun_prop
  have hlog : Measurable (logCoordinate ϑ) := by
    unfold logCoordinate invariantMass minkowski
    fun_prop
  exact (hp.snd.prodMk hq).prodMk (hlog.comp hp)

theorem occupationLogMassShell_coordinates (ϑ : Cutoff) {n : ℕ} {p : Shell (2+n)}
    (hp : massShell p) :
    occupationLogMassShell ϑ (occupationLogMassCoordinates ϑ p) = p :=
  shellAt_logCoordinate_restShape ϑ p (future_total_of_massShell hp)

theorem occupationLogMassCoordinates_shell (ϑ : Cutoff) {n : ℕ}
    (z : OccupationLogMassSpace n) (hq : total z.1.2 = (1,0)) :
    occupationLogMassCoordinates ϑ (occupationLogMassShell ϑ z) = z := by
  rcases z with ⟨⟨v, q⟩, y⟩
  let P := momentumAt ϑ v y
  let m := massAt ϑ y
  let p := shellAt q m P
  change (((total p).2, restShape p), logCoordinate ϑ (total p)) = ((v, q), y)
  have hp : total p = P := total_shellAt_momentumAt ϑ q hq v y
  have hm : invariantMass P = m := invariantMass_momentumAt ϑ v y
  have hq' : restShape p = q := by
    have h := restShape_shellAt q hq P (momentumAt_future ϑ v y)
    rw [hm] at h
    exact h
  have hlog : logCoordinate ϑ P = y := logCoordinate_momentumAt ϑ v y
  rw [hp, hq', hlog]
  rfl

theorem ae_occupationLogMassProduct_restTotal (n : ℕ) :
    ∀ᵐ z ∂occupationLogMassProduct n, total z.1.2 = (1, 0) := by
  have h1 : ∀ᵐ z : Space3 × Shell (2+n)
      ∂(volume : Measure Space3).prod (occupationRestMeasure n), total z.2 = (1,0) :=
    quasiMeasurePreserving_snd.ae (ae_occupationRestMeasure_total n)
  exact quasiMeasurePreserving_fst.ae h1

theorem measurePreserving_occupationLogMassCoordinates (ϑ : Cutoff) (n : ℕ) :
    MeasurePreserving (occupationLogMassCoordinates ϑ (n := n))
      (occupationPacketMeasure n)
      ((occupationLogMassProduct n).withDensity (occupationLogMassWeight ϑ)) := by
  have h := measurePreserving_occupationLogMassShell ϑ n
  have hc := measurable_occupationLogMassCoordinates ϑ n
  refine ⟨hc, ?_⟩
  rw [← h.map_eq, Measure.map_map hc h.measurable]
  have hae : (occupationLogMassCoordinates ϑ (n := n) ∘ occupationLogMassShell ϑ) =ᵐ[
      (occupationLogMassProduct n).withDensity (occupationLogMassWeight ϑ)] id := by
    have hs := (ae_occupationLogMassProduct_restTotal n).filter_mono
      (withDensity_absolutelyContinuous (occupationLogMassProduct n) (occupationLogMassWeight ϑ)).ae_le
    filter_upwards [hs] with z hz using occupationLogMassCoordinates_shell ϑ z hz
  rw [Measure.map_congr hae, Measure.map_id]

theorem ae_occupationLogMassCoordinates_cartesian (c : Constants) (ϑ : Cutoff) (n : ℕ)
    {P : OccupationLogMassSpace n → Prop} (h : ∀ᵐ z ∂occupationLogMassProduct n, P z) :
    ∀ᵐ k ∂(volume : Measure (Shell (2+n))),
      P (occupationLogMassCoordinates ϑ (c.hbar • k)) := by
  have hμ : (volume : Measure (Shell (2+n))) ≪ occupationPacketMeasure n := by
    unfold occupationPacketMeasure
    apply withDensity_absolutelyContinuous'
    · apply Measurable.aemeasurable
      unfold onShell legMeasure
      fun_prop
    · filter_upwards [ae_shell_leg_ne_zero (2+n)] with p hp
      apply (ENNReal.ofReal_pos.mpr ?_).ne'
      exact Finset.prod_pos fun j _ => by
        unfold legMeasure
        exact inv_pos.mpr (by positivity [norm_pos_iff.mpr (hp j)])
  have hweighted := h.filter_mono
    (withDensity_absolutelyContinuous (occupationLogMassProduct n) (occupationLogMassWeight ϑ)).ae_le
  have hpacket := (measurePreserving_occupationLogMassCoordinates ϑ n).quasiMeasurePreserving.ae hweighted
  exact (quasiMeasurePreserving_smul (volume : Measure (Shell (2+n))) c.quantum.ne').ae
    (hpacket.filter_mono hμ.ae_le)

end QG.Scalar.Scattering
