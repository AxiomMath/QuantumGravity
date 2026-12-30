import QG.Scalar.Geometry.Flow.SixFlow
import QG.Scalar.Geometry.Flow.HighFlow
import QG.Scalar.Geometry.Flow.TameVelocity
import QG.Scalar.Geometry.Flow.LimitSize

/-! Smooth solutions on a common signed interval with uniform bounds for
families bounded in every weighted Fourier norm. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2000000

variable {c : Constants} {B : StationaryEnergy c}

/-- The smooth cutoff limit exists for the inverse-size time scale. A bound
on the initial norms at each order gives a common bound for the resulting
solutions at every order over the same signed interval. -/
theorem PhaseGradient.smooth_limit (G : PhaseGradient B) {r : ℝ} (hr : 0 < r)
    (h : G.TameRemainders r) :
    ∃ r₀ > 0, r₀ ≤ G.radius ∧ ∀ {s : ℝ}, 0 < s → s ≤ r₀ →
      ∃ δ₀ > 0, ∃ τ > 0, ∃ K ≥ (1 : ℝ), K * δ₀ < s / 2 ∧
        ∀ δ : ℝ, δ ∈ Ioc 0 δ₀ → ∀ L : ℕ → ℝ, ∃ M : ℕ → ℝ,
          ∀ y, SmoothEnergy y → xNorm 6 y ≤ δ → (∀ m, xNorm m y ≤ L m) →
            ∃ f, solves s G.grad y f (τ / δ) ∧ ∀ t, |t| ≤ τ / δ →
              xNorm 6 (f t) ≤ K * δ ∧ ∀ m, xNorm m (f t) ≤ M m := by
  classical
  obtain ⟨rS, hrS, hrSG, hsix⟩ := G.six_flow hr h
  obtain ⟨rF, hrF, _, hhigh⟩ := G.high_flow_family (ι := Amp) hr h
  obtain ⟨rV, hrV, _, hvel⟩ := G.velocity_orders hr h
  obtain ⟨rL, hrL, _, hlimit⟩ := G.cut_limit
  let r₀ := min (min rS rF) (min rV rL)
  have hr₀S : r₀ ≤ rS := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀F : r₀ ≤ rF := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀V : r₀ ≤ rV := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀L : r₀ ≤ rL := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r₀, lt_min (lt_min hrS hrF) (lt_min hrV hrL), hr₀S.trans hrSG, ?_⟩
  intro s hs hsr
  obtain ⟨δ₀, hδ₀, σ, hσ, K, hK, hmargin, hbuild⟩ := hsix hs (hsr.trans hr₀S)
  refine ⟨δ₀, hδ₀, σ / 2, half_pos hσ, K, hK, hmargin, ?_⟩
  intro δ hδ L
  let H := σ / δ
  let T := (σ / 2) / δ
  have hT : 0 < T := div_pos (half_pos hσ) hδ.1
  have hTH : T < H := div_lt_div_of_pos_right (half_lt_self hσ) hδ.1
  have hKδ : K * δ ≤ s / 2 :=
    (mul_le_mul_of_nonneg_left hδ.2 (zero_le_one.trans hK)).trans hmargin.le

  -- The cutoff estimates can be applied to a fixed indexing type,
  -- even though the set of admissible data depends on δ and L.
  let admissible (y : Amp) := SmoothEnergy y ∧ xNorm 6 y ≤ δ ∧ ∀ m, xNorm m y ≤ L m
  by_cases hnonempty : ∃ y, admissible y
  · obtain ⟨y₀, hy₀⟩ := hnonempty
    let data (y : Amp) : Amp := if admissible y then y else y₀
    have hdata (y : Amp) : admissible (data y) := by
      by_cases hy : admissible y
      · simpa only [data, ite_eq_left hy] using hy
      · simpa only [data, ite_eq_right hy] using hy₀
    have hex (a : Amp) (N : ℕ) :=
      hbuild (data a) (hdata a).1 δ (hdata a).2.1 hδ N
    choose u hu h₆ using hex
    have hb := hhigh (hsr.trans hr₀F) (fun a => (hdata a).1)
      (fun m => ⟨L m, fun a => (hdata a).2.2 m⟩) hu h₆
    choose M hM using hb
    refine ⟨M, ?_⟩
    intro y hy hyδ hyL
    have hyad : admissible y := ⟨hy, hyδ, hyL⟩
    have hydata : data y = y := ite_eq_left hyad
    have hcut (N : ℕ) :
        solves s (fun z => energyCutoff N (G.grad z)) (energyCutoff N y) (u y N) H := by
      simpa only [hydata] using hu y N
    have hvalid (N : ℕ) (t : ℝ) (ht : |t| ≤ H) :
        inBall s (u y N t) ∧ SmoothEnergy (u y N t) :=
      ⟨((hcut N).2 t (abs_le.mp ht)).1, ((hcut N).2 t (abs_le.mp ht)).2.1⟩
    have htwo (N : ℕ) (t : ℝ) (ht : |t| ≤ H) : xNorm 2 (u y N t) ≤ s / 2 :=
      ((lower_X (by decide : 2 ≤ 6) ((hvalid N t ht).2 6)).2.trans (h₆ y N t ht)).trans hKδ
    have hvelocity := hvel (hsr.trans hr₀V) hvalid (fun m => ⟨M m, hM m y⟩)
    obtain ⟨f, hf, hconv⟩ := hlimit (hsr.trans hr₀L) hT hTH (hy 2) hcut htwo hvelocity
    refine ⟨f, hf, fun t ht => ?_⟩
    have hpass (m : ℕ) {P : ℝ} (hbound : ∀ N, xNorm m (u y N t) ≤ P) :
        xNorm m (f t) ≤ P :=
      xNorm_limit_le (fun N => (hvalid N t (ht.trans hTH.le)).2 m)
        ((hf.2 t (abs_le.mp ht)).2.1 m) ((hconv m).tendsto_at (abs_le.mp ht)) hbound
    exact ⟨hpass 6 (fun N => h₆ y N t (ht.trans hTH.le)),
      fun m => hpass m (fun N => hM m y N t (ht.trans hTH.le))⟩
  · exact ⟨fun _ => 0, fun y hy hyδ hyL => (hnonempty ⟨y, hy, hyδ, hyL⟩).elim⟩

end QG.Scalar.Geometry.Dirichlet
