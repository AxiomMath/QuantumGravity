import QG.Scalar.BlackHoles.Barriers.RadialWaves.TaperCoefficients
import QG.Canonical.BlackHoles.Aperture
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Removal of the spatial cutoff. All terms in a fixed list use the
same sequence of tapers. The final large-radius estimate is uniform over
the entire class of admissible fades and Jost representatives. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel.Null QG.ScalarModel.BH
open QG.Canonical.Aperture (finiteRate)
open scoped Topology

namespace QG.Scalar.Barriers

def apertureEnvelope (k : ℝ) := Real.exp (-k) / (8*Real.pi) / (2*Real.pi)

theorem apertureEnvelope_integrable : IntegrableOn apertureEnvelope (Ioi 0) := by
  have h : IntegrableOn (fun k : ℝ => Real.exp (-k)) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent (s := 1) one_pos
  exact (h.div_const _).div_const _

theorem taper_power_le (d : Taper) {i : Multiplet} (hi : i ∈ d.list) {k : ℝ} (hk : 0 < k) :
    ‖k * capped d i k / (2 * Real.pi)‖ ≤ apertureEnvelope k := by
  have h := taper_capped_bounds d hi hk
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hk.le h.1) (by positivity))]
  have hp : 1 ≤ 4*Real.pi := by linarith only [Real.pi_gt_three]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ k * (Real.exp (-(4*Real.pi*k)) / (8*Real.pi*k)) :=
      mul_le_mul_of_nonneg_left (h.2.trans (thermal_le hk)) hk.le
    _ = Real.exp (-(4*Real.pi*k)) / (8*Real.pi) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (neg_le_neg (le_mul_of_one_le_left hk.le hp))) (by positivity)

theorem taper_integrable (d : Taper) {i : Multiplet} (hi : i ∈ d.list) :
    IntegrableOn (fun k => k * capped d i k / (2 * Real.pi)) (Ioi 0) :=
  apertureEnvelope_integrable.mono'
    (((continuousOn_id.mul (taper_capped_continuous d hi)).div_const _).aestronglyMeasurable
      measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hk => taper_power_le d hi hk)

theorem taper_channel_limit (F : Barrier) {d : ℕ → Taper}
    (hd : Tendsto (fun n => (d n).D) atTop atTop)
    (i : Multiplet) (hs : validMode i.1 i.2) (hi : ∀ n, i ∈ (d n).list) :
    Tendsto (fun n => ∫ k in Ioi 0, k * capped (d n) i k / (2 * Real.pi)) atTop
      (𝓝 (∫ k in Ioi 0, k * Γ F i.1 i.2 k * thermal k / (2*Real.pi))) := by
  refine tendsto_integral_of_dominated_convergence apertureEnvelope
    (fun n => (taper_integrable _ (hi n)).aestronglyMeasurable) apertureEnvelope_integrable
    (fun n => (ae_restrict_mem measurableSet_Ioi).mono fun _ hk => taper_power_le _ (hi n) hk) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have ht := (taper_exit_limit F hd i hs (.of_forall hi) hk).fst_nhds
  have ha := ((ht.inv₀ (A_ne_zero F hs hk)).norm.pow 2).mul_const (thermal k)
  rw [mul_assoc k]
  exact (ha.const_mul k).div_const _

theorem fixedList_rate_limit (F : Barrier) {d : ℕ → Taper}
    (hd : Tendsto (fun n => (d n).D) atTop atTop)
    {L : Finset Multiplet} (hL : ∀ n, (d n).list = L) :
    Tendsto (fun n => statRate (d n)) atTop (𝓝 (finiteRate F L)) := by
  simp only [statRate, spectralSum, hL, finiteRate]
  refine tendsto_finsetSum L fun i hi => ?_
  have hm (n : ℕ) : i ∈ (d n).list := by rwa [hL]
  exact (taper_channel_limit F hd i ((d 0).valid i (hm 0)) hm).const_mul _

/-- A certified readiness radius for every angular stage. The design
frequency mask and angle do not enter the untapered rate estimate. -/
theorem taper_adequate (F : Barrier) (L : Finset Multiplet) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, ∀ d : Taper, d.list = L → D ≤ d.D → |statRate d - finiteRate F L| ≤ ε := by
  by_contra! h
  choose d hL hd he using fun n : ℕ => h n
  have hlim := fixedList_rate_limit F (tendsto_atTop_mono hd tendsto_natCast_atTop_atTop) hL
  have ha := (hlim.sub_const (finiteRate F L)).abs
  rw [sub_self, abs_zero] at ha
  obtain ⟨n, hn⟩ := (ha.eventually (gt_mem_nhds hε)).exists
  exact not_lt.mpr (he n).le hn

theorem adjacent_lists_adequate (F : Barrier) (L K : Finset Multiplet)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, ∀ d : Taper, d.list ∈ ({L,K} : Set (Finset Multiplet)) →
      D ≤ d.D → |statRate d - finiteRate F d.list| ≤ ε := by
  obtain ⟨a, ha⟩ := taper_adequate F L hε
  obtain ⟨b, hb⟩ := taper_adequate F K hε
  refine ⟨max a b, fun d hd hD => ?_⟩
  rcases hd with hd | hd
  · rw [hd]
    exact ha d hd ((le_max_left _ _).trans hD)
  · have he : d.list = K := hd
    rw [he]
    exact hb d he ((le_max_right _ _).trans hD)

end QG.Scalar.Barriers
