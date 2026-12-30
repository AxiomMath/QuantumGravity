import QG.Scalar.BlackHoles.Binding.MovingFibres.HardFibreDensity
import QG.Canonical.BlackHoles.MovingProduct

/-! The normalized hard-shape law also holds after integrating over the
physical filling and its recoil. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges (shape)
open QG.Canonical.ReserveFibre
open scoped ENNReal

namespace QG.Scalar.Binding.HardFibreProduct

open private lintegral_vacancyMovingFibre from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea
open private HardFibreDensity.Patch.hardCut from QG.Scalar.BlackHoles.Binding.MovingFibres.HardFibreDensity

def remainderMomentum (c : Constants) (q : Occupation) : Space3 :=
  Body.momentum c q.2.1

theorem measurable_remainderMomentum (c : Constants) : Measurable (remainderMomentum c) := by
  rw [measurable_iff_comap_le]
  change _ ≤ ⨅ l, MeasurableSpace.map (Sigma.mk l) inferInstance
  refine le_iInf fun l => MeasurableSpace.comap_le_iff_le_map.mp ?_
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp
    ((measurable_snd.comp (vacancyTotals_measurable c l)).comp measurable_fst)

/-- Exactly the filling occupations with eligible hard recoil. -/
def recoilCut (c : Constants) (d : ℝ) (p : Space3) : Set Occupation :=
  {q | ‖p - remainderMomentum c q‖ < d / 100}

theorem recoilCut_measurable (c : Constants) (d : ℝ) (p : Space3) :
    MeasurableSet (recoilCut c d p) :=
  measurableSet_lt ((measurable_const.sub (measurable_remainderMomentum c)).norm) measurable_const

private def kernel (c : Constants) (n : ℕ) (d : ℝ) (p : Space3)
    (q : Occupation) : Measure (Shell (n + 1) × Occupation) :=
  Measure.map (fun k => (k, q)) (vacancyMovingFibre c (d, p - remainderMomentum c q))

private theorem kernel_measurable (c : Constants) (n : ℕ) (d : ℝ) (p : Space3) :
    Measurable (kernel c n d p) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  let T : Occupation → ℝ × Space3 := fun q => (d, p - remainderMomentum c q)
  have hT : Measurable T :=
    measurable_const.prodMk (measurable_const.sub (measurable_remainderMomentum c))
  have hm (q : Occupation) : Measurable (fun k : Shell (n + 1) => (k, q)) :=
    measurable_id.prodMk measurable_const
  simp_rw [kernel, Measure.map_apply (hm _) hS, ← lintegral_indicator_one ((hm _) hS)]
  let F : Shell (n + 1) × Occupation → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hS
  change Measurable (fun q => ∫⁻ k, F (k, q) ∂vacancyMovingFibre c (T q))
  have hJ (q : Occupation) : Measurable (fun k : Shell (n + 1) => F (k, q)) := hF.comp (hm q)
  simp_rw [lintegral_vacancyMovingFibre c _ (hJ _)]
  have hbase : Measurable (fun v : Occupation × VacancyDirection n => (T v.1, v.2)) :=
    (hT.comp measurable_fst).prodMk measurable_snd
  have hK := (vacancyMovingAtTotals_measurable c n).comp hbase
  have hW := (vacancyMovingDensity_measurable c n).comp hbase
  exact measurable_const.mul ((hW.mul
    (hF.comp (hK.prodMk measurable_fst))).lintegral_prod_right')

variable {c : Constants} {n : ℕ} [NeZero n] (P : HardFibreDensity.Patch c n)

/-- The entire physical recoil kernel gives the same product law after
weighting by the square of the hard half-density. The filling law retains its
own Lebesgue-and-counting measure, restricted by the exact recoil cut. -/
theorem recoiling_lintegral (d : ℝ) (p : Space3)
    {F : Shell (n + 1) × Occupation → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v, ENNReal.ofReal (P.halfDensity v.1 ^ 2) * F (shape v.1, v.2)
      ∂P.hardMeasure.recoiling d p) =
    ∫⁻ q in recoilCut c d p, (∫⁻ w, F (w, q) ∂P.reference) ∂occupationMeasure := by
  let J : Shell (n + 1) × Occupation → ℝ≥0∞ :=
    fun v => ENNReal.ofReal (P.halfDensity v.1 ^ 2) * F (shape v.1, v.2)
  have hJ : Measurable J :=
    (((P.halfDensity_measurable.comp measurable_fst).pow_const 2).ennreal_ofReal).mul
      (hF.comp (((vacancyShape_measurable _).comp measurable_fst).prodMk measurable_snd))
  change (∫⁻ v, J v ∂occupationMeasure.bind (kernel c n d p)) = _
  rw [Measure.lintegral_bind (kernel_measurable c n d p).aemeasurable hJ.aemeasurable,
    ← lintegral_indicator (recoilCut_measurable c d p)]
  apply lintegral_congr
  intro q
  let z : ℝ × Space3 := (d, p - remainderMomentum c q)
  have hm : Measurable (fun k : Shell (n + 1) => (k, q)) :=
    measurable_id.prodMk measurable_const
  change (∫⁻ v, J v ∂Measure.map (fun k => (k, q)) (vacancyMovingFibre c z)) =
    (recoilCut c d p).indicator (fun u => ∫⁻ w, F (w, u) ∂P.reference) q
  rw [lintegral_map hJ hm]
  by_cases hq : q ∈ recoilCut c d p
  · rw [indicator_of_mem hq]
    have hFq : Measurable (fun w : Shell (n + 1) => F (w, q)) := hF.comp hm
    rw [← P.fixedShape d z.2 hq, lintegral_map hFq (vacancyShape_measurable _),
      lintegral_withDensity_eq_lintegral_mul _ (P.halfDensity_measurable.pow_const 2).ennreal_ofReal
        (show Measurable (fun k => F (shape k, q)) from hFq.comp (vacancyShape_measurable _))]
    rfl
  · rw [indicator_of_notMem hq]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [vacancyMovingFibre_liesOver c n z] with k hk
    have hn : k ∉ HardFibreDensity.Patch.hardCut P := by
      intro h
      have hcone : ‖(vacancyTotals c k).2‖ < (vacancyTotals c k).1 / 100 := h.2
      rw [hk] at hcone
      exact hq hcone
    change ENNReal.ofReal (P.halfDensity k ^ 2) * F (shape k, q) = 0
    rw [HardFibreDensity.Patch.halfDensity, indicator_of_notMem hn]
    simp

/-- The exact angular and filling squared norms factor at fixed energy and
total momentum on the physical recoil cut. -/
theorem recoiling_product_norm (d : ℝ) (p : Space3)
    {hard : Shell (n + 1) → ℂ} {fill : Occupation → ℂ}
    (hhard : Measurable hard) (hfill : Measurable fill) :
    (∫⁻ v, ENNReal.ofReal (P.halfDensity v.1 ^ 2) *
        ((‖hard (shape v.1)‖ₑ ^ (2 : ℕ)) * (‖fill v.2‖ₑ ^ (2 : ℕ)))
        ∂P.hardMeasure.recoiling d p) =
      (∫⁻ k, ‖hard k‖ₑ ^ (2 : ℕ) ∂P.reference) *
        ∫⁻ q in recoilCut c d p, ‖fill q‖ₑ ^ (2 : ℕ) ∂occupationMeasure := by
  have hF : Measurable (fun v : Shell (n + 1) × Occupation =>
      ‖hard v.1‖ₑ ^ (2 : ℕ) * ‖fill v.2‖ₑ ^ (2 : ℕ)) :=
    ((hhard.comp measurable_fst).enorm.pow_const _).mul
      ((hfill.comp measurable_snd).enorm.pow_const _)
  rw [recoiling_lintegral P d p hF]
  simp_rw [lintegral_mul_const _ (hhard.enorm.pow_const _)]
  exact lintegral_const_mul _ (hfill.enorm.pow_const _)

/-- The small filling recoil leaves the exact full-cell margin for every
admissible independent centre momentum. -/
theorem recoilCut_of_fibreDomain {a : QG.Canonical.MovingProduct.Cell}
    {first : ℕ} {d : ℝ} {p : Space3} {q : Occupation}
    (h : a.fibreDomain first d p) (hq : ‖remainderMomentum c q‖ ≤ r a.dyad / 2000) :
    q ∈ recoilCut c d p := by
  change ‖p - remainderMomentum c q‖ < d / 100
  have hP := h.2.2.2.2
  have hd := h.2.2.1.1
  linarith only [norm_sub_le p (remainderMomentum c q), hq, hP, hd]

end QG.Scalar.Binding.HardFibreProduct
