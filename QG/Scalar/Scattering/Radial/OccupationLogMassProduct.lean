import QG.Scalar.Scattering.Radial.OccupationLogMass

/-! The log-mass disintegration in product order with log mass last. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

abbrev OccupationLogMassSpace (n : ℕ) := (Space3 × Shell (2+n)) × ℝ

def occupationLogMassProduct (n : ℕ) : Measure (OccupationLogMassSpace n) :=
  ((volume : Measure Space3).prod (occupationRestMeasure n)).prod volume

def occupationLogMassShell (ϑ : Cutoff) {n : ℕ} (z : OccupationLogMassSpace n) : Shell (2+n) :=
  shellAt z.1.2 (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2)

def occupationLogMassWeight (ϑ : Cutoff) {n : ℕ} (z : OccupationLogMassSpace n) : ℝ≥0∞ :=
  ENNReal.ofReal (halfDensity (2+n) (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2).1 ^ 2)

theorem measurable_occupationLogMassShell (ϑ : Cutoff) (n : ℕ) :
    Measurable (occupationLogMassShell ϑ (n := n)) := by
  refine Measurable.of_eval fun i => ?_
  unfold occupationLogMassShell shellAt momentumAt massAt boostTo nullVec invariantMass minkowski
  fun_prop

theorem measurable_occupationLogMassWeight (ϑ : Cutoff) (n : ℕ) :
    Measurable (occupationLogMassWeight ϑ (n := n)) := by
  unfold occupationLogMassWeight halfDensity momentumAt massAt
  fun_prop

theorem occupationLogMassWeight_pos (ϑ : Cutoff) {n : ℕ} (z : OccupationLogMassSpace n) :
    0 < occupationLogMassWeight ϑ z := by
  have hm := massAt_pos ϑ z.2
  have he := (norm_nonneg z.1.1).trans_lt (momentumAt_future ϑ z.1.1 z.2)
  unfold occupationLogMassWeight halfDensity
  rw [ENNReal.ofReal_pos]
  exact sq_pos_of_pos (mul_pos (pow_pos hm _) (Real.sqrt_pos.2
    (div_pos (sq_pos_of_pos hm) (mul_pos (by positivity) he))))

theorem lintegral_occupationLogMassProduct_shell (ϑ : Cutoff) (n : ℕ)
    {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, occupationLogMassWeight ϑ z * F (occupationLogMassShell ϑ z) ∂occupationLogMassProduct n) =
      ∫⁻ p, F p ∂occupationPacketMeasure n := by
  let G (z : OccupationLogMassSpace n) := occupationLogMassWeight ϑ z * F (occupationLogMassShell ϑ z)
  have hG : Measurable G := (measurable_occupationLogMassWeight ϑ n).mul
    (hF.comp (measurable_occupationLogMassShell ϑ n))
  change (∫⁻ z, G z ∂occupationLogMassProduct n) = _
  rw [occupationLogMassProduct, lintegral_prod _ hG.aemeasurable]
  have hG' : Measurable (fun z : Space3 × Shell (2+n) => ∫⁻ y : ℝ, G (z, y)) :=
    hG.lintegral_prod_right'
  rw [lintegral_prod _ hG'.aemeasurable, lintegral_occupationPacketMeasure_logMass ϑ n hF]
  refine lintegral_congr fun v => ?_
  have hv : Measurable (fun z : Shell (2+n) × ℝ => G ((v, z.1), z.2)) := by
    exact hG.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [lintegral_lintegral_swap (f := fun q y => G ((v, q), y)) hv.aemeasurable]
  refine lintegral_congr fun y => ?_
  let m := massAt ϑ y
  let P := momentumAt ϑ v y
  let T := fun q : Shell (2+n) => F (shellAt q m P)
  have hT : Measurable T := hF.comp (measurable_shellAt_fixed m P)
  change (∫⁻ q, ENNReal.ofReal (halfDensity (2+n) m P.1 ^ 2) * T q ∂occupationRestMeasure n) = _
  exact lintegral_const_mul'' _ hT.aemeasurable

theorem measurePreserving_occupationLogMassShell (ϑ : Cutoff) (n : ℕ) :
    MeasurePreserving (occupationLogMassShell ϑ (n := n))
      ((occupationLogMassProduct n).withDensity (occupationLogMassWeight ϑ))
      (occupationPacketMeasure n) := by
  have hm := measurable_occupationLogMassShell ϑ n
  have hw := measurable_occupationLogMassWeight ϑ n
  refine ⟨hm, ?_⟩
  refine Measure.ext fun S hS => ?_
  let F : Shell (2+n) → ℝ≥0∞ := S.indicator 1
  have hF : Measurable F := measurable_one.indicator hS
  have hFx : Measurable (fun z : OccupationLogMassSpace n => F (occupationLogMassShell ϑ z)) :=
    hF.comp hm
  calc
    _ = ∫⁻ z, F (occupationLogMassShell ϑ z)
        ∂(occupationLogMassProduct n).withDensity (occupationLogMassWeight ϑ) := by
      rw [← lintegral_map hF hm, lintegral_indicator_one hS]
    _ = ∫⁻ p, F p ∂occupationPacketMeasure n :=
      (lintegral_withDensity_eq_lintegral_mul _ hw hFx).trans
        (lintegral_occupationLogMassProduct_shell ϑ n hF)
    _ = _ := lintegral_indicator_one hS

theorem quasiMeasurePreserving_occupationLogMassShell (ϑ : Cutoff) (n : ℕ) :
    QuasiMeasurePreserving (occupationLogMassShell ϑ (n := n))
      (occupationLogMassProduct n) (occupationPacketMeasure n) := by
  have h := measurePreserving_occupationLogMassShell ϑ n
  refine ⟨h.measurable, ?_⟩
  rw [← h.map_eq]
  apply Measure.AbsolutelyContinuous.map
  exact withDensity_absolutelyContinuous' (measurable_occupationLogMassWeight ϑ n).aemeasurable
    (Eventually.of_forall fun z => (occupationLogMassWeight_pos ϑ z).ne')
  exact h.measurable

end QG.Scalar.Scattering
