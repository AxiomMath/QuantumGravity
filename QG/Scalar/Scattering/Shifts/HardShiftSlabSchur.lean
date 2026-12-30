import QG.Scalar.Scattering.Shifts.HardShiftDyadicSchur
import QG.Scalar.Scattering.PhaseSpace.ThreeBodyCoordinates

/-! A joint version of the dyadic Schur estimate in the exact two-boost
coordinates, with the radius integral on the invariant null-leg measure. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

local instance hardShiftSlabSchurInstance1 : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

local instance hardShiftSlabSchurInstance2 : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

open private measurable_shiftBoost measurable_shiftAngular measurable_shiftNominal
  measurable_shiftUnit from QG.Scalar.Scattering.Shifts.HardShiftMeasurable

private theorem measurable_hardShiftTriple_joint :
    Measurable (fun z : Four × Space3 × Angle => hardShiftTriple z.1 z.2.1 z.2.2) := by
  have hQ : Measurable (fun z : Four × Space3 × Angle => hardShiftComplement z.1 z.2.1) := by
    unfold hardShiftComplement rest boostTo invariantMass minkowski nullVec
    fun_prop
  have hnull : Measurable nullVec := by unfold nullVec; fun_prop
  have hleg (j : Fin 2) : Measurable (fun z : Four × Space3 × Angle =>
      (boostTo z.1 (nullVec (boostedRestPair (hardShiftComplement z.1 z.2.1) z.2.2 j))).2) := by
    have hpair := measurable_boostedRestPair.comp (hQ.prodMk measurable_snd.snd)
    have hcoord := (measurable_pi_apply j).comp hpair
    exact (measurable_shiftBoost.comp (measurable_fst.prodMk (hnull.comp hcoord))).snd
  exact (measurable_shell_snoc 2).comp ((measurable_pi_iff.mpr hleg).prodMk measurable_snd.fst)

set_option maxHeartbeats 900000 in
theorem measurable_hardShiftChartDensity_joint (c : Constants) (v : Space3) (i : Fin 2) :
    Measurable (fun z : (ℝ × Space3) × Angle × Sample =>
      hardShiftChartDensity c v z.1.2 i z.1.1 z.2.1 z.2.2.1 z.2.2.2) := by
  let Z := (ℝ × Space3) × Angle × Sample
  let toTriple : Z → Four × Space3 × Angle := fun z => ((z.1.1,v),z.1.2,z.2.1)
  have hT : Measurable toTriple := by unfold toTriple; fun_prop
  have hnom : Measurable (fun k : Shell 3 => unitDirection (nominal k i).2) :=
    measurable_shiftUnit.comp (measurable_shiftNominal i).snd
  have hmark : Measurable (fun k : Shell 3 => unitDirection (k 2)) :=
    measurable_shiftUnit.comp (measurable_pi_apply (2 : Fin 3))
  have hAngle : Measurable (fun k : Shell 3 => emissionAngle k i) :=
    measurable_const.sub (hnom.inner hmark)
  have ha := hAngle.comp (measurable_hardShiftTriple_joint.comp hT)
  let β : Z → ℝ := fun z =>
    z.1.1 - ‖z.1.2‖ * emissionAngle (hardShiftTriple (z.1.1,v) z.1.2 z.2.1) i
  let s : Z → ℝ := fun z => ‖z.1.2‖ / (1 + |Real.log (z.1.1/c.mass)|)
  have hβ : Measurable β := measurable_fst.fst.sub (measurable_fst.snd.norm.mul ha)
  have hs : Measurable s := by unfold s; fun_prop
  let mapA : Z → ℝ × Space3 × Angle := fun z => (‖z.1.2‖ / z.1.1,z.2.1.val,z.2.2.2)
  have hmA : Measurable mapA := by unfold mapA; fun_prop
  let mapD : Z → ℝ × ℝ × ℝ := fun z => (β z,s z,z.2.2.1)
  have hmD : Measurable mapD := hβ.prodMk (hs.prodMk measurable_snd.snd.fst)
  change Measurable (fun z : Z =>
    hardShiftEnergyDensity (mapD z).1 (mapD z).2.1 (mapD z).2.2 *
      ENNReal.ofReal (angular (mapA z).1 (mapA z).2.1 (mapA z).2.2))
  exact (measurable_hardShiftEnergyDensity.comp hmD).mul
    (measurable_shiftAngular.comp hmA).ennreal_ofReal

/-- The full radial and angular Schur price in outgoing energy-first
coordinates, before integrating the unchanged spatial total. -/
theorem hardShiftChartDensity_annulus_energyFirst (c : Constants) (v : Space3)
    (i : Fin 2) {h a b : ℝ} (hh : 0 < h) (hc : 2*h ≤ c.mass) (ha : 0 < a) (hab : a ≤ b)
    {F : Sample → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ e in Icc h (2*h), ∫⁻ q : Space3 in {q | ‖q‖ ∈ Icc a b},
      ENNReal.ofReal ((h / ‖q‖)^2) *
        (∫⁻ n : Angle, ∫⁻ z,
          hardShiftChartDensity c v q i e n z.1 z.2 * F z ∂sampleMeasure ∂phaseTwo)
        ∂occupationLegMeasure) ≤
      (solid univ * ENNReal.ofReal (h^2 / ((2*Real.pi)^3 * 2) * Real.log (b/a))) *
        (ENNReal.ofReal (hardShiftJitterBound * (1 + |Real.log (h/c.mass)|) * 6) *
          ∫⁻ z, F z ∂sampleMeasure) := by
  let w : Space3 → ℝ≥0∞ := fun q => ENNReal.ofReal ((h / ‖q‖)^2)
  have hw : Measurable w := by unfold w; fun_prop
  let K : (ℝ × Space3) × Angle × Sample → ℝ≥0∞ := fun z =>
    hardShiftChartDensity c v z.1.2 i z.1.1 z.2.1 z.2.2.1 z.2.2.2 * F z.2.2
  have hK : Measurable K := (measurable_hardShiftChartDensity_joint c v i).mul
    (hF.comp measurable_snd.snd)
  have hΦ : Measurable (fun x : ℝ × Space3 => ∫⁻ u : Angle × Sample, K (x,u)
      ∂phaseTwo.prod sampleMeasure) := hK.lintegral_prod_right'
  have hL (x : ℝ × Space3) : (∫⁻ u : Angle × Sample, K (x,u) ∂phaseTwo.prod sampleMeasure) =
      ∫⁻ n : Angle, ∫⁻ z, K (x,n,z) ∂sampleMeasure ∂phaseTwo := by
    exact lintegral_prod _ (hK.comp (measurable_const.prodMk measurable_id)).aemeasurable
  change (∫⁻ e in Icc h (2*h), ∫⁻ q : Space3 in {q | ‖q‖ ∈ Icc a b},
    w q * (∫⁻ n : Angle, ∫⁻ z, K ((e,q),n,z) ∂sampleMeasure ∂phaseTwo) ∂occupationLegMeasure) ≤ _
  simp_rw [← hL]
  rw [lintegral_lintegral_swap (((hw.comp measurable_snd).mul hΦ).aemeasurable)]
  calc
    _ = ∫⁻ q : Space3 in {q | ‖q‖ ∈ Icc a b}, w q *
        (∫⁻ e in Icc h (2*h), ∫⁻ n : Angle, ∫⁻ z,
          hardShiftChartDensity c v q i e n z.1 z.2 * F z ∂sampleMeasure ∂phaseTwo)
          ∂occupationLegMeasure := by
      apply lintegral_congr
      intro q
      have hq : Measurable (fun e : ℝ => ∫⁻ u : Angle × Sample, K ((e,q),u)
          ∂phaseTwo.prod sampleMeasure) := hΦ.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_const_mul _ hq]
      simp_rw [hL]
      rfl
    _ ≤ _ := hardShiftChartDensity_annulus c v i hh hc ha hab hF

end QG.Scalar.Scattering
