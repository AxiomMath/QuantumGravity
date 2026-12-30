import QG.Scalar.Measurements.Stations.Pulses.StationPulseExpansion
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Weak compactness extends the joint pulse estimates from finite sets of dates. -/

noncomputable section

open Filter Set QG.ScalarModel
open scoped Topology Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert} {ι : Type} {l : Filter ι}

private def PulseWeak (a : ι → H.E) (b : H.E) (l : Filter ι) : Prop :=
  ∀ u : H.E, Tendsto (fun i => ⟪u,a i⟫_ℂ) l (𝓝 ⟪u,b⟫_ℂ)

private theorem pulseWeakUltralimit (U : Ultrafilter ι) (a : ι → H.E) {R : ℝ}
    (ha : ∀ᶠ i in (U : Filter ι), ‖a i‖ ≤ R) :
    ∃ b : H.E, PulseWeak a b (U : Filter ι) := by
  let f (i : ι) : WeakDual ℂ H.E := (InnerProductSpace.toDual ℂ H.E (a i)).toWeakDual
  let S := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ H.E) R
  have hS : S ∈ U.map f := by
    rw [Ultrafilter.mem_map]
    exact ha.mono fun i hi => by simpa [S, f, Metric.mem_closedBall, dist_zero_right] using hi
  obtain ⟨g, _, hg⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℂ H.E) R).ultrafilter_le_nhds' (U.map f) hS
  have hfg : Tendsto f (U : Filter ι) (𝓝 g) := hg
  let b := (InnerProductSpace.toDual ℂ H.E).symm g.toStrongDual
  refine ⟨b, fun u => ?_⟩
  have he := ((WeakDual.eval_continuous u).tendsto g).comp hfg
  have he' := (continuous_star.tendsto (g u)).comp he
  have hbu : ⟪b,u⟫_ℂ = g u := InnerProductSpace.toDual_symm_apply
  rw [← hbu] at he'
  change Tendsto (fun i => conj ⟪a i,u⟫_ℂ) (U : Filter ι) (𝓝 (conj ⟪b,u⟫_ℂ)) at he'
  simpa only [inner_conj_symm] using he'

private theorem pulseWeakNorm [l.NeBot] {a : ι → H.E} {b : H.E} (hb : PulseWeak a b l)
    {c R : ℝ} (hc : 0 < c) (ha : ∀ᶠ i in l, c * ‖a i‖ ≤ R) :
    c * ‖b‖ ≤ R := by
  by_cases h : b = 0
  · obtain ⟨i, hi⟩ := ha.exists
    simpa [h] using (mul_nonneg hc.le (norm_nonneg (a i))).trans hi
  have hlim : ‖⟪b,b⟫_ℂ‖ ≤ ‖b‖ * (R / c) := le_of_tendsto (hb b).norm <| ha.mono fun i hi =>
    (norm_inner_le_norm b (a i)).trans
      (mul_le_mul_of_nonneg_left ((le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hi)) (norm_nonneg b))
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg b), pow_two] at hlim
  have h' : ‖b‖ ≤ R / c := le_of_mul_le_mul_left hlim (norm_pos_iff.mpr h)
  simpa only [mul_comm] using (le_div_iff₀ hc).mp h'

private theorem pulseWeakConst (x : H.E) : PulseWeak (fun _ : ι => x) x l :=
  fun _ => tendsto_const_nhds

private theorem pulseWeakAdd {a a' : ι → H.E} {b b' : H.E}
    (h : PulseWeak a b l) (h' : PulseWeak a' b' l) :
    PulseWeak (fun i => a i + a' i) (b + b') l := fun u => by
  simpa only [inner_add_right] using (h u).add (h' u)

private theorem pulseWeakSub {a a' : ι → H.E} {b b' : H.E}
    (h : PulseWeak a b l) (h' : PulseWeak a' b' l) :
    PulseWeak (fun i => a i - a' i) (b - b') l := fun u => by
  simpa only [inner_sub_right] using (h u).sub (h' u)

private theorem pulseWeakSmul {a : ι → H.E} {b : H.E} {s : ι → ℂ} {r : ℂ}
    (h : PulseWeak a b l) (hs : Tendsto s l (𝓝 r)) :
    PulseWeak (fun i => s i • a i) (r • b) l := fun u => by
  simpa only [inner_smul_right] using hs.mul (h u)

private theorem pulseWeakMap {a : ι → H.E} {b : H.E}
    (h : PulseWeak a b l) (L : Op H) : PulseWeak (fun i => L (a i)) (L b) l := fun u => by
  simpa only [ContinuousLinearMap.adjoint_inner_left] using h (L.adjoint u)

private theorem pulseVariationLimit [l.NeBot] (F : Unitary H H) (B : Op H) (v : H.E)
    {x y z : ι → H.E} {x₀ y₀ z₀ : H.E} {σ t r : ℝ} (hσ : 0 < σ)
    (hx : PulseWeak x x₀ l) (hy : PulseWeak y y₀ l) (hz : PulseWeak z z₀ l)
    (h : ∀ᶠ i in l, StationPulseVariation F B v (x i) (y i) (z i) σ t r) :
    StationPulseVariation F B v x₀ y₀ z₀ σ t r := by
  let E : Op H := (-Complex.I) • (B - unitaryOp F)
  have weakF {a : ι → H.E} {b : H.E} (ha : PulseWeak a b l) :
      PulseWeak (fun i => F (a i)) (F b) l :=
    pulseWeakMap ha (unitaryOp F)
  have hFx := weakF hx
  have hFy := weakF hy
  have hFz := weakF hz
  have hEx := pulseWeakMap hx E
  have hEFx := pulseWeakMap hFx E
  have hEy := pulseWeakMap hy E
  have hEFy := pulseWeakMap hFy E
  have hEz := pulseWeakMap hz E
  have hEFz := pulseWeakMap hFz E
  have scale {a : ι → H.E} {b : H.E} (h' : PulseWeak a b l) (d : ℂ) :
      PulseWeak (fun i => d • a i) (d • b) l := pulseWeakSmul h' tendsto_const_nhds
  have h₁ := pulseWeakSub (pulseWeakConst (l := l) (E v))
    (pulseWeakAdd (pulseWeakAdd (scale hFx (2*(t:ℂ))) (scale hFy (2*(t:ℂ)^2)))
      (scale hFz (2*Complex.I*(t:ℂ)^2)))
  have h₂ := pulseWeakSub (pulseWeakConst (l := l) (E (F v)))
    (pulseWeakAdd (pulseWeakSub (scale hx (-(2*(t:ℂ)))) (scale hy (2*(t:ℂ)^2)))
      (scale hz (2*Complex.I*(t:ℂ)^2)))
  have h₃ := pulseWeakSub hEx (scale hFz (2*(t:ℂ)))
  have h₄ := pulseWeakSub hEFx (scale hz (-(2*(t:ℂ))))
  exact ⟨by simpa only [one_mul] using (pulseWeakNorm h₁ zero_lt_one
      (h.mono fun _ hi => by simpa only [E, one_mul] using hi.1)),
    by simpa only [one_mul] using (pulseWeakNorm h₂ zero_lt_one
      (h.mono fun _ hi => by simpa only [E, one_mul] using hi.2.1)),
    pulseWeakNorm h₃ hσ (h.mono fun _ hi => hi.2.2.1),
    pulseWeakNorm h₄ hσ (h.mono fun _ hi => hi.2.2.2.1),
    pulseWeakNorm hEy (sq_pos_of_pos hσ) (h.mono fun _ hi => hi.2.2.2.2.1),
    pulseWeakNorm hEFy (sq_pos_of_pos hσ) (h.mono fun _ hi => hi.2.2.2.2.2.1),
    pulseWeakNorm hEz (sq_pos_of_pos hσ) (h.mono fun _ hi => hi.2.2.2.2.2.2.1),
    pulseWeakNorm hEFz (sq_pos_of_pos hσ) (h.mono fun _ hi => hi.2.2.2.2.2.2.2)⟩

/-- Finite date tests with one scalar across all tested columns give full-interval
pulse variation with one scalar across the same columns. -/
theorem stationPulseFinite {H : Hilbert} (F : Unitary H H) (B : ℝ → Op H)
    (A T : Set H.E) {σ K ε : ℝ} (hσ : 0 < σ)
    (h : ∀ J : Finset ℝ, (↑J : Set ℝ) ⊆ Icc (-σ) σ →
      ∃ m : ℝ, σ^2 * |m| ≤ K*ε^2 ∧ ∀ v ∈ A, ∃ x y z : H.E,
        σ*‖x‖ ≤ K*ε ∧ σ^2*‖y‖ ≤ K*ε^2 ∧ σ^2*‖z‖ ≤ K*ε^2 ∧
        σ^2*‖y - (m:ℂ) • v‖ ≤ K*ε^3 ∧ (∀ u ∈ T, ⟪u,x⟫_ℂ = 0) ∧
        ∀ t ∈ J, StationPulseVariation F (B t) v x y z σ t (K*ε^3)) :
    ∃ m : ℝ, σ^2 * |m| ≤ K*ε^2 ∧ ∀ v ∈ A, ∃ x y z : H.E,
      σ*‖x‖ ≤ K*ε ∧ σ^2*‖y‖ ≤ K*ε^2 ∧ σ^2*‖z‖ ≤ K*ε^2 ∧
      σ^2*‖y - (m:ℂ) • v‖ ≤ K*ε^3 ∧ (∀ u ∈ T, ⟪u,x⟫_ℂ = 0) ∧
      ∀ t ∈ Icc (-σ) σ, StationPulseVariation F (B t) v x y z σ t (K*ε^3) := by
  let D := ↥(Icc (-σ) σ)
  let U := Ultrafilter.of (atTop : Filter (Finset D))
  have hU : (U : Filter (Finset D)) ≤ atTop := Ultrafilter.of_le _
  have hdates (J : Finset D) : (↑(J.image Subtype.val) : Set ℝ) ⊆ Icc (-σ) σ := by
    intro t ht
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
    exact d.property
  choose m hm hcol using fun J : Finset D => h (J.image Subtype.val) (hdates J)
  have hσ₂ : 0 < σ^2 := sq_pos_of_pos hσ
  let R := K*ε^2 / σ^2
  have hmBall : Metric.closedBall (0 : ℝ) R ∈ U.map m := by
    rw [Ultrafilter.mem_map]
    exact Eventually.of_forall fun J => by
      change dist (m J) 0 ≤ R
      simpa only [Real.dist_eq, sub_zero, R]
        using (le_div_iff₀ hσ₂).mpr (by simpa only [mul_comm] using hm J)
  obtain ⟨m₀, hm₀, hmLim⟩ :=
    (isCompact_closedBall (0 : ℝ) R).ultrafilter_le_nhds' (U.map m) hmBall
  have hlim : Tendsto m (U : Filter (Finset D)) (𝓝 m₀) := hmLim
  have hm₀' : σ^2 * |m₀| ≤ K*ε^2 := by
    have hbound : |m₀| ≤ R := by simpa [Real.dist_eq] using hm₀
    simpa only [mul_comm] using (le_div_iff₀ hσ₂).mp hbound
  refine ⟨m₀, hm₀', fun v hv => ?_⟩
  choose x y z hx hy hz hscalar horth hvis using fun J => hcol J v hv
  have boundOfScale {a : Finset D → H.E} {c R' : ℝ} (hc : 0 < c)
      (ha : ∀ J, c * ‖a J‖ ≤ R') : ∀ᶠ J in (U : Filter (Finset D)), ‖a J‖ ≤ R' / c :=
    Eventually.of_forall fun J => (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using ha J)
  obtain ⟨x₀, hxl⟩ := pulseWeakUltralimit U x (boundOfScale hσ hx)
  obtain ⟨y₀, hyl⟩ := pulseWeakUltralimit U y (boundOfScale hσ₂ hy)
  obtain ⟨z₀, hzl⟩ := pulseWeakUltralimit U z (boundOfScale hσ₂ hz)
  have hml : Tendsto (fun J => (m J : ℂ)) (U : Filter (Finset D)) (𝓝 (m₀ : ℂ)) :=
    (Complex.continuous_ofReal.tendsto m₀).comp hlim
  have hsl := pulseWeakSub hyl (pulseWeakSmul (pulseWeakConst (l := (U : Filter (Finset D))) v) hml)
  refine ⟨x₀, y₀, z₀, pulseWeakNorm hxl hσ (Eventually.of_forall hx),
    pulseWeakNorm hyl hσ₂ (Eventually.of_forall hy), pulseWeakNorm hzl hσ₂ (Eventually.of_forall hz),
    pulseWeakNorm hsl hσ₂ (Eventually.of_forall hscalar), ?_, ?_⟩
  · intro u hu
    exact tendsto_nhds_unique (hxl u) (tendsto_const_nhds.congr fun J => (horth J u hu).symm)
  · intro t ht
    let d : D := ⟨t, ht⟩
    have hmem : ∀ᶠ J : Finset D in (U : Filter (Finset D)), d ∈ J :=
      ((eventually_ge_atTop ({d} : Finset D)).mono fun _ hJ => Finset.singleton_subset_iff.mp hJ).filter_mono hU
    exact pulseVariationLimit F (B t) v hσ hxl hyl hzl <| hmem.mono fun J hd =>
      hvis J t (Finset.mem_image.mpr ⟨d, hd, rfl⟩)

end QG.Scalar.Measurements.Stations
