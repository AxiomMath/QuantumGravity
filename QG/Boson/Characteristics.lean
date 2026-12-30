import QG.Boson.Characteristics.Window
import QG.Recognition.Levy
import QG.Recognition.Stone

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Boson
open ScalarModel Recognition Characteristics

variable {H : Hilbert} (U : ℝ → Unitary H H)
    (hgroup : ∀ s t v, U s (U t v) = U (s + t) v)
    (hc : ∀ v, Continuous fun t => U t v)

include hgroup hc in
private theorem scalarLaw (v : H.E) (hv : ‖v‖ = 1) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      ∀ t, ⟪v, U t v⟫_ℂ = charFun ν t := by
  let a (n : ℕ) : ℝ := n + 1
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  apply levyExists (l := atTop) (fun n => windowLaw U hc (a n) v)
    (fun n => windowLaw_probability U hc hgroup _ (ha n) v hv)
    (continuousAt_const.inner (hc v).continuousAt)
  intro t
  have hat : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n => 1 - |t| / a n) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds.div_atTop (a := |t|) hat).const_sub 1
  have hlim : Tendsto (fun n => (1 - |t| / a n) • ⟪v, U t v⟫_ℂ)
      atTop (𝓝 ⟪v, U t v⟫_ℂ) := by
    simpa using hratio.smul_const ⟪v, U t v⟫_ℂ
  apply hlim.congr'
  filter_upwards [hat.eventually_ge_atTop |t|] with n hnt
  rw [windowLaw_charFun U hc hgroup _ (ha n),
    max_eq_right (sub_nonneg.mpr hnt), sub_div, div_self (ha n).ne']

private theorem unit_total (H : Hilbert) :
    Total (fun v : {v : H.E // ‖v‖ = 1} => (v : H.E)) := by
  apply (totalSpan _).mpr
  intro v
  apply subset_closure
  by_cases hv : v = 0
  · rw [hv]
    exact Submodule.zero_mem _
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let c : ℂ := ‖v‖
  have hcn : c ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  let w : {v : H.E // ‖v‖ = 1} :=
    ⟨c⁻¹ • v, by rw [norm_smul, norm_inv, show ‖c‖ = ‖v‖ by simp [c], inv_mul_cancel₀ hn]⟩
  have hw : (w : H.E) ∈ Submodule.span ℂ
      (Set.range (fun x : {x : H.E // ‖x‖ = 1} => (x : H.E))) :=
    Submodule.subset_span ⟨w, rfl⟩
  have h := Submodule.smul_mem _ c hw
  change c • (c⁻¹ • v) ∈ _ at h
  rwa [smul_smul, mul_inv_cancel₀ hcn, one_smul] at h

include hgroup hc

/-- A strongly continuous one-parameter unitary group has a Stone spectrum. -/
theorem stone_exists :
    ∃ A : Spectrum H, Stone A U := by
  let S := {v : H.E // ‖v‖ = 1}
  have h (v : S) := scalarLaw U hgroup hc v.1 v.2
  choose μ hp hμ using h
  obtain ⟨A, _, hA⟩ :=
    spectralOfCharacters wave waveBB waveZero waveAdd waveNeg waveDetermines U hgroup
      (unit_total H) (fun v => by let := hp v; infer_instance)
      (fun v t => (hμ v t).trans (waveChar (μ v) t).symm)
  exact ⟨A, stoneOfGroup A hA⟩

end QG.Boson
