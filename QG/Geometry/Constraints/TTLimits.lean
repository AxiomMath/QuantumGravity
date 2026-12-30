import QG.Geometry.Constraints.TTDensity
import QG.Geometry.Constraints.ChargeGerms
import QG.Geometry.Constraints.WeightedFlux
import QG.Geometry.Constraints.WeightedRigidity
import QG.Geometry.Constraints.EinsteinChart

/-! Extend the energy estimates and the integrated momentum identity
from the TT test labels by local continuity in the two weighted norms. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024
variable {c : Constants}

private theorem tt_limit {f g : FreeData 5 → ℝ}
    (hf : ∀ᶠ Z in 𝓝 0, ContinuousAt f Z)
    (hg : ∀ᶠ Z in 𝓝 0, ContinuousAt g Z)
    (h : ∀ᶠ Z in 𝓝 0, ∀ z, includeLabel 5 z = Z → f Z ≤ g Z) :
    ∀ᶠ Z in 𝓝 0, (readData Z).IsTT → f Z ≤ g Z := by
  filter_upwards [hf, hg, h.eventually_nhds] with Z hf' hg' hZ ht
  let A := Set.range (includeLabel 5)
  have : (𝓝[A] Z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (tt_approx Z ht)
  apply le_of_tendsto_of_tendsto (hf'.tendsto.mono_left (nhdsWithin_le_nhds (s := A)))
    (hg'.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [hZ.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with W hW hw
  obtain ⟨z, hz⟩ := hw
  exact hW z hz

namespace SolutionGerm
variable (S : SolutionGerm c 5)

theorem weighted_cone :
    ∀ᶠ Z in 𝓝 0, (readData Z).IsTT → ‖(readData Z).momentum3‖ ≤ S.energy Z := by
  refine tt_limit (S.bounds.momentum_analytic.eventually_analyticAt.mono
    fun _ h => h.continuousAt.norm)
    (S.energy_analytic.eventually_analyticAt.mono fun _ h => h.continuousAt) ?_
  filter_upwards [S.cone] with Z hZ z hz
  subst Z
  rw [readData_include, fields_momentum]
  exact hZ z rfl

private theorem charge_labels (i : Axis) :
    ∀ᶠ Z in 𝓝 0, ∀ z, includeLabel 5 z = Z →
      (∫ x, (readData Z).charge c (readPotential (S.solve Z)) i x) =
        -(readData Z).momentum3 i := by
  filter_upwards [S.near le_rfl (by norm_num : (0 : ℝ) < 1)] with Z hZ z hz
  subst Z
  obtain ⟨hr, hn, hc⟩ := hZ z rfl
  have ht : (readData (includeLabel 5 z)).IsTT := by rw [readData_include]; exact fields_tt z
  have hc' : (readData (includeLabel 5 z)).Constraints c (S.atLabel z) := by
    rw [readData_include]
    exact hc
  have he := weighted_charge ht hc' i
  simp_rw [← he, integral_const_mul]
  rw [readData_include]
  exact (momentum_volume hc hr (hn.trans ENNReal.ofReal_lt_top) i).2

theorem charge_integral (i : Axis) :
    ∀ᶠ Z in 𝓝 0, (readData Z).IsTT →
      Integrable ((readData Z).charge c (readPotential (S.solve Z)) i) ∧
      (∫ x, (readData Z).charge c (readPotential (S.solve Z)) i x) =
        -(readData Z).momentum3 i := by
  let f (Z : FreeData 5) := ∫ x, (readData Z).charge c (readPotential (S.solve Z)) i x
  let g (Z : FreeData 5) := -(readData Z).momentum3 i
  obtain ⟨hi, ha⟩ := (S.bounds.charge_decay c i).integral (by decide)
  have hf : ∀ᶠ Z in 𝓝 0, ContinuousAt f Z :=
    ha.eventually_analyticAt.mono fun _ hz => hz.continuousAt
  have hg : ∀ᶠ Z in 𝓝 0, ContinuousAt g Z :=
    ((S.bounds.translation_decay i).integral (by decide)).2.neg.neg.eventually_analyticAt.mono
      fun _ hz => hz.continuousAt
  have hl := tt_limit hf hg ((S.charge_labels i).mono fun _ h z hz => (h z hz).le)
  have hr := tt_limit hg hf ((S.charge_labels i).mono fun _ h z hz => (h z hz).ge)
  filter_upwards [hi, hl, hr] with Z hi' hl' hr' ht
  exact ⟨hi', le_antisymm (hl' ht) (hr' ht)⟩

end SolutionGerm

theorem weighted_relative (c : Constants) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Z in 𝓝 0, (readData Z).IsTT →
      |(einsteinGerm c 5).energy Z - (readData Z).freeEnergy| ≤
        K * ‖Z‖ * (readData Z).freeEnergy := by
  let S := einsteinGerm c 5
  obtain ⟨K, hK, h⟩ := relative_energy_near c
  have he : ∀ᶠ Z in 𝓝 0, ContinuousAt (fun W : FreeData 5 => (readData W).freeEnergy) Z :=
    (S.bounds.free_decay.integral (by decide)).2.eventually_analyticAt.mono fun _ h => h.continuousAt
  have ha := S.energy_analytic.eventually_analyticAt
  refine ⟨K, hK, tt_limit ?_ ?_ ?_⟩
  · filter_upwards [he, ha] with Z hr hz
    exact (hz.continuousAt.sub hr).abs
  · filter_upwards [he] with Z hr
    exact (continuousAt_const.mul continuousAt_id.norm).mul hr
  · filter_upwards [h] with Z hZ z hz
    subst Z
    rw [readData_include, fields_free]
    exact hZ z rfl

theorem weighted_rigid (c : Constants) :
    ∀ᶠ Z in 𝓝 0, (readData Z).IsTT → (einsteinGerm c 5).energy Z = 0 → Z = 0 := by
  obtain ⟨K, _, h⟩ := weighted_relative c
  have hs : ∀ᶠ Z : FreeData 5 in 𝓝 0, K * ‖Z‖ < 1/2 :=
    (continuous_const.mul continuous_norm).continuousAt.tendsto.eventually_lt_const (by simp)
  filter_upwards [h, hs] with Z hZ hs' ht he
  have hE := weighted_free_nonneg Z
  have hb := (hZ ht).trans (mul_le_mul_of_nonneg_right hs'.le hE)
  rw [he, zero_sub, abs_neg, abs_of_nonneg hE] at hb
  exact weighted_free_rigid Z (by linarith)

end QG.Geometry
