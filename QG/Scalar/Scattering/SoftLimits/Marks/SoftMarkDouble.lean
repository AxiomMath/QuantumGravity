import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkSquare
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkPull
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkSlow

/-! The squared output response with one distinguished soft label.
Both copies of the transfer retain that label. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

/-- Joint bound and compact support for the scaled integrand before
integrating out the transferred momentum. -/
def SoftMarkBox (F : Shell 1 × Shell 2 → Space3 → ℂ) (C R : ℝ) : Prop :=
  Measurable (Function.uncurry F) ∧
    ∀ x p, ‖F x p‖ ≤ C ∧ (F x p ≠ 0 → ‖x‖ ≤ R ∧ ‖p‖ ≤ R)

def softMarkTwin (F : Shell 1 × Shell 2 → Space3 → ℂ) (x : Shell 4 × Shell 1) : ℂ :=
  softMarkSquare (fun q => F (x.2,q)) x.1

private theorem box_price {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [Measure.IsAddHaarMeasure (volume : Measure H)] {C R : ℝ} {f : H → ℂ}
    (hm : Measurable f) (h : ∀ x, ‖f x‖ ≤ C ∧ (R < ‖x‖ → f x = 0)) :
    Integrable f ∧ ‖∫ x, f x‖ ≤ C * volume.real (Metric.closedBall (0 : H) R) := by
  let B := Metric.closedBall (0 : H) R
  have hI : Integrable (B.indicator fun _ => C) volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hB (x : H) : ‖f x‖ ≤ B.indicator (fun _ => C) x := by
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      exact (h x).1
    · rw [indicator_of_notMem hx,(h x).2 (by
        simpa only [B,Metric.mem_closedBall,dist_zero_right,not_le] using hx),norm_zero]
  have hi := hI.mono' hm.aestronglyMeasurable (.of_forall hB)
  refine ⟨hi,(norm_integral_le_integral_norm _).trans
    ((integral_mono hi.norm hI hB).trans_eq ?_)⟩
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,mul_comm]

namespace SoftMarkBox

variable {F : Shell 1 × Shell 2 → Space3 → ℂ} {C R : ℝ}

theorem section_integrable (h : SoftMarkBox F C R) (x : Shell 1 × Shell 2) :
    Integrable (F x) volume :=
  (box_price (R := R) (f := F x) (h.1.comp (measurable_const.prodMk measurable_id))
    (fun p => ⟨(h.2 x p).1,fun hp => by
      by_contra hn; exact hp.not_ge ((h.2 x p).2 hn).2⟩)).1

theorem twin (h : SoftMarkBox F C R) :
    Measurable (softMarkTwin F) ∧
      ∀ x, ‖softMarkTwin F x‖ ≤ C^2 ∧ (R < ‖x‖ → softMarkTwin F x = 0) := by
  let proj (i : Fin 4) (x : Shell 4 × Shell 1) : Shell 2 × Space3 :=
    (![x.1 0,x.1 1],x.1 i)
  have hproj (i : Fin 4) (hi : i = 2 ∨ i = 3) : Measurable (proj i) :=
    (softMark_slot_pull i hi).measurable.comp measurable_fst
  have hm (i : Fin 4) (hi : i = 2 ∨ i = 3) :
      Measurable (fun x => F (x.2,(proj i x).1) (proj i x).2) :=
    h.1.comp ((measurable_snd.prodMk (hproj i hi).fst).prodMk (hproj i hi).snd)
  refine ⟨(hm 2 (.inl rfl)).mul (Complex.continuous_conj.measurable.comp (hm 3 (.inr rfl))),?_⟩
  rintro ⟨q,k⟩
  let x := (k,(![q 0,q 1] : Shell 2))
  change ‖F x (q 2) * conj (F x (q 3))‖ ≤ C^2 ∧
    (R < ‖(q,k)‖ → F x (q 2) * conj (F x (q 3)) = 0)
  constructor
  · rw [norm_mul,Complex.norm_conj,pow_two]
    exact mul_le_mul (h.2 _ _).1 (h.2 _ _).1 (norm_nonneg _)
      ((norm_nonneg _).trans (h.2 x (q 2)).1)
  · intro hR
    by_contra hn
    obtain ⟨hx,h₂⟩ := (h.2 x (q 2)).2 (left_ne_zero_of_mul hn)
    have h₃ := ((h.2 x (q 3)).2 (fun he => hn (by rw [he,map_zero,mul_zero]))).2
    rw [Prod.norm_def] at hx hR
    apply hR.not_ge
    refine max_le ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h₂)).mpr ?_)
      ((le_max_left _ _).trans hx)
    have hq := (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h₂)).mp
      ((le_max_right _ _).trans hx)
    intro i
    fin_cases i
    · exact hq 0
    · exact hq 1
    · exact h₂
    · exact h₃

theorem square (h : SoftMarkBox F C R) :
    MemLp (fun x => ∫ p, F x p) 2 volume ∧
      (∫ y, softMarkTwin F y) = ((∫ x, ‖∫ p, F x p‖^2 : ℝ) : ℂ) := by
  let : (volume : Measure (Shell 1 × Shell 2)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Shell 1)) (volume : Measure (Shell 2))
  let : (volume : Measure (Shell 4 × Shell 1)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Shell 4)) (volume : Measure (Shell 1))
  let G x := ∫ p, F x p
  have hm : Measurable G := h.1.stronglyMeasurable.integral_prod_right'.measurable
  have hb (x) : ‖G x‖ ≤ C * volume.real (Metric.closedBall (0 : Space3) R) := by
    refine (box_price (R := R) (f := F x) (h.1.comp (measurable_const.prodMk measurable_id))
      (fun p => ⟨(h.2 x p).1,fun hp => ?_⟩)).2
    by_contra hn
    exact hp.not_ge ((h.2 x p).2 hn).2
  have hG : MemLp G 2 volume := by
    let B := Metric.closedBall (0 : Shell 1 × Shell 2) R
    let M := C * volume.real (Metric.closedBall (0 : Space3) R)
    refine (memLp_indicator_const (μ := volume) (p := 2) (s := B)
      measurableSet_closedBall.nullMeasurableSet (c := M) (Or.inr measure_closedBall_lt_top.ne)).mono
      hm.aestronglyMeasurable ?_
    refine .of_forall fun x => ?_
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      exact (hb x).trans (le_abs_self _)
    · have hzero (p) : F x p = 0 := by
        by_contra hn
        exact hx (by simpa only [B,Metric.mem_closedBall,dist_zero_right] using ((h.2 x p).2 hn).1)
      simp only [G,hzero,integral_zero,norm_zero]
      exact norm_nonneg _
  have hi : Integrable (softMarkTwin F) ((volume : Measure (Shell 4)).prod volume) :=
    (box_price h.twin.1 h.twin.2).1
  have hs : Integrable (fun x => ‖G x‖^2) ((volume : Measure (Shell 1)).prod volume) :=
    hG.integrable_norm_pow (by decide)
  refine ⟨hG,?_⟩
  rw [Measure.volume_eq_prod,integral_prod_symm _ hi,Measure.volume_eq_prod,
    integral_prod _ hs,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae] with k hk
  exact (softMark_square (f := fun q => F (k,q)) hk).2

end SoftMarkBox

end QG.Scalar.Scattering
