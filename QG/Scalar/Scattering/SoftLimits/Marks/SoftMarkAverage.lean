import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkTransfer
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkGap
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkColumnOne

/-! Keep the actual cap and jitter inside the transfer integral.
The normalized row is unchanged by common positive dilation, so
its radius may shrink arbitrarily fast along the sequence. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift
open private measurable_shiftAngular measurable_shiftDirection measurable_shiftRatio
  from QG.Scalar.Scattering.Shifts.HardShiftMeasurable
open private hardShift_direction_smul from QG.Scalar.Scattering.SoftLimits.Marks.SoftNominal
open private softMark_energy_smul softMark_radius_smul from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkLog

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

private theorem row_integral (k : Shell 3) (f : Sample → ℂ) :
    (∫ z, f z ∂hardShiftRowMeasure k) =
      ∫ z, hardShiftRowWeight k z • f z ∂sampleMeasure := by
  rw [hardShiftRowMeasure,integral_withDensity_eq_integral_toReal_smul
    (measurable_hardShiftRowWeight k).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hardShiftRowWeight_nonneg _ _)]

private theorem measurable_row_weight :
    Measurable (fun x : Shell 3 × Sample => hardShiftRowWeight x.1 x.2) := by
  have hf : Measurable (fun x : Shell 3 × Sample => x.1) := measurable_fst
  have hb : Measurable (fun x : Shell 3 × Sample => x.2.1) := measurable_snd.fst
  have hn : Measurable (fun x : Shell 3 × Sample => x.2.2) := measurable_snd.snd
  have hr := (measurable_shiftRatio.comp hf)
  have hd := (measurable_shiftDirection.comp hf)
  have ha := measurable_shiftAngular.comp (hr.prodMk (hd.prodMk hn))
  exact (measurable_hardShiftJitter.comp hb).mul ha

private theorem measurable_row_integral {H : Type*} [MeasurableSpace H]
    {K : H → Shell 3} {F : H → Sample → ℂ}
    (hk : Measurable K) (hf : Measurable (Function.uncurry F)) :
    Measurable (fun x => ∫ z, F x z ∂hardShiftRowMeasure (K x)) := by
  have hp : Measurable (fun x : H × Sample => (K x.1,x.2)) :=
    (hk.comp measurable_fst).prodMk measurable_snd
  have hw := measurable_row_weight.comp hp
  simp only [Function.comp_def] at hw
  have hm := ((hw.smul hf).stronglyMeasurable.integral_prod_right' (ν := sampleMeasure)).measurable
  rw [show (fun x => ∫ z, F x z ∂hardShiftRowMeasure (K x)) =
      (fun x => ∫ z, hardShiftRowWeight (K x) z • F x z ∂sampleMeasure) from
    funext fun x => row_integral (K x) (F x)]
  exact hm

def softMarkMean (K : Shell 1 × Shell 2 → Space3 → Shell 3)
    (F : Shell 1 × Shell 2 → Space3 → Sample → ℂ) (x : Shell 1 × Shell 2) (p : Space3) : ℂ :=
  ∫ z, F x p z ∂hardShiftRowMeasure (K x p)

/-- A uniform bound before the cap average, in divided variables. -/
def SoftMarkRowBox (K : Shell 1 × Shell 2 → Space3 → Shell 3)
    (F : Shell 1 × Shell 2 → Space3 → Sample → ℂ) (C R : ℝ) : Prop :=
  Measurable (Function.uncurry K) ∧
    Measurable (Function.uncurry (Function.uncurry F)) ∧
    ∀ x p z, ‖F x p z‖ ≤ C ∧ (F x p z ≠ 0 →
      ‖x‖ ≤ R ∧ ‖p‖ ≤ R ∧ ‖direction (K x p)‖ = 1 ∧ activeSample (K x p) z)

namespace SoftMarkRowBox
variable {K : Shell 1 × Shell 2 → Space3 → Shell 3}
    {F : Shell 1 × Shell 2 → Space3 → Sample → ℂ} {C R : ℝ}

private theorem section_bound (h : SoftMarkRowBox K F C R) (x : Shell 1 × Shell 2) (p : Space3) :
    Integrable (F x p) (hardShiftRowMeasure (K x p)) ∧ ‖softMarkMean K F x p‖ ≤ C := by
  by_cases hn : ‖direction (K x p)‖ = 1
  · let : IsProbabilityMeasure (hardShiftRowMeasure (K x p)) :=
      hardShiftRowMeasure_probability _ hn
    have hm : Measurable (F x p) := h.2.1.comp
      ((show Measurable (fun _ : Sample => (x,p)) from measurable_const).prodMk measurable_id)
    have hb : ∀ z, ‖F x p z‖ ≤ C := fun z => (h.2.2 x p z).1
    have hi : Integrable (F x p) (hardShiftRowMeasure (K x p)) :=
      (integrable_const C).mono' hm.aestronglyMeasurable (.of_forall hb)
    refine ⟨hi,(norm_integral_le_integral_norm _).trans
      ((integral_mono hi.norm (integrable_const C) hb).trans_eq ?_)⟩
    simp
  · have he : F x p = 0 := funext fun z => by
      by_contra hne
      exact hn ((h.2.2 x p z).2 hne).2.2.1
    have hC := (norm_nonneg _).trans (h.2.2 x p (0,⟨EuclideanSpace.single 0 (1:ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩)).1
    constructor
    · rw [he]
      exact integrable_zero _ _ _
    · simpa only [softMarkMean,he,Pi.zero_apply,integral_zero,norm_zero] using hC

theorem integrable (h : SoftMarkRowBox K F C R) (x : Shell 1 × Shell 2) (p : Space3) :
    Integrable (F x p) (hardShiftRowMeasure (K x p)) := (h.section_bound x p).1

theorem mean (h : SoftMarkRowBox K F C R) : SoftMarkBox (softMarkMean K F) C R := by
  refine ⟨measurable_row_integral (F := Function.uncurry F) h.1 h.2.1,fun x p =>
    ⟨(h.section_bound x p).2,fun hn => ?_⟩⟩
  by_contra hbad
  apply hn
  have he (z : Sample) : F x p z = 0 := by
    by_contra hz
    have h₀ := (h.2.2 x p z).2 hz
    exact hbad ⟨h₀.1,h₀.2.1⟩
  simp only [softMarkMean,he,integral_zero]

end SoftMarkRowBox

theorem softMark_row_smul {t : ℝ} (ht : 0 < t) {k : Shell 3}
    (hk : total k ∈ futureCone) (hq : total k - nullVec (k 2) ∈ futureCone) :
    hardShiftRowMeasure (t • k) = hardShiftRowMeasure k ∧
      ∀ z, activeSample (t • k) z ↔ activeSample k z := by
  have hr : Canonical.HardShift.ratio (t • k) = Canonical.HardShift.ratio k := by
    simp only [Canonical.HardShift.ratio,softMark_radius_smul ht,softMark_energy_smul ht]
    exact mul_div_mul_left _ _ ht.ne'
  simp only [hardShiftRowMeasure,hardShiftRowWeight,activeSample,hr,
    hardShift_direction_smul ht k hk hq,iff_self,and_self,implies_true]

/-- Uniform errors on the active samples of the original row tend to
zero after integrating both members at their own physical rows. -/
theorem softMark_average_step {k : ℕ → Shell 3} {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 1))
    (hk : ∀ᶠ j in atTop, markedShell (k j) ∧ total (k j) - nullVec (k j 2) ∈ futureCone)
    {f g : ℕ → Sample → ℂ}
    (hf : ∀ᶠ j in atTop, Integrable (f j) (hardShiftRowMeasure (k j)) ∧
      ∀ z, f j z ≠ 0 → activeSample (k j) z)
    (hg : ∀ᶠ j in atTop, Integrable (g j) (hardShiftRowMeasure (t j • k j)) ∧
      ∀ z, g j z ≠ 0 → activeSample (t j • k j) z)
    (P : ℕ → ℂ)
    (h : Tendsto (fun x : ℕ × Sample => g x.1 x.2 - P x.1 * f x.1 x.2)
      ((atTop ×ˢ (⊤ : Filter Sample)) ⊓ 𝓟 {x | activeSample (k x.1) x.2}) (𝓝 0)) :
    Tendsto (fun j => (∫ z, g j z ∂hardShiftRowMeasure (t j • k j)) -
      P j * ∫ z, f j z ∂hardShiftRowMeasure (k j)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hsmall := h.norm.eventually (gt_mem_nhds
    (show ‖(0:ℂ)‖ < ε/2 by simpa using half_pos hε))
  obtain ⟨_,h₁,_,h₂,h₃⟩ := eventually_prod_iff.mp (eventually_inf_principal.mp hsmall)
  filter_upwards [h₁,hk,ht.eventually_const_lt zero_lt_one,hf,hg] with j hj ⟨hm,hq⟩ hjt hfⱼ hgⱼ
  obtain ⟨he,ha⟩ := softMark_row_smul hjt (future_total_of_massShell hm.1) hq
  let : IsProbabilityMeasure (hardShiftRowMeasure (k j)) :=
    hardShiftRowMeasure_probability _ hm.2.2.1
  rw [he] at hgⱼ
  rw [dist_zero_right,he,← integral_const_mul,
    ← integral_sub hgⱼ.1 (hfⱼ.1.const_mul _)]
  have hb (z : Sample) : ‖g j z - P j * f j z‖ ≤ ε/2 := by
    by_cases hz : activeSample (k j) z
    · exact (h₃ hj (eventually_top.mp h₂ z) hz).le
    · have hz₁ := not_ne_iff.mp (mt (hfⱼ.2 z) hz)
      have hz₂ := not_ne_iff.mp (mt (hgⱼ.2 z) (mt (ha z).mp hz))
      simpa only [hz₁,hz₂,mul_zero,sub_zero,norm_zero] using (half_pos hε).le
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  exact (integral_mono (hgⱼ.1.sub (hfⱼ.1.const_mul _)).norm
    (integrable_const (ε/2)) hb).trans_lt (by simpa using half_lt_self hε)

end QG.Scalar.Scattering
