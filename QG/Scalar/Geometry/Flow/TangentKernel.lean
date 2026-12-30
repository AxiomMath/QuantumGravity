import QG.Scalar.Geometry.Flow.TangentWindow

/-! A common continuous tangent window and the signed propagator identity. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Geometry.EinsteinFlow
open ScalarModel Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 350000

variable {c : Constants}

/-- The estimates and joint continuity of the homogeneous tangent hold on
one entrance-size window. Compact parameter families have uniform control
at every weighted order. -/
theorem tangent_window (F : EinsteinFlow c) : ∃ d K, F.TangentWindow d K := by
  obtain ⟨d₁, hd₁, hd₁F, K, hK, hinterval⟩ := F.tangent_intervals
  obtain ⟨d₂, hd₂, _, hcontinuous⟩ := F.tangent_continuous
  let d := min d₁ d₂
  refine ⟨d, K, lt_min hd₁ hd₂, (min_le_left _ _).trans hd₁F, hK, ?_, ?_⟩
  · intro δ x hδ hx hb
    exact hinterval ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ hx hb
  · intro P _ S x v t δ hδ hcompact hdata hx hv ht m
    have hL (n : ℕ) : ∃ D, ∀ p ∈ S, xNorm n (x p) ≤ D ∧ xNorm n (v p) ≤ D := by
      obtain ⟨B₁, hB₁⟩ := hcompact.exists_bound_of_continuousOn (hx n)
      obtain ⟨B₂, hB₂⟩ := hcompact.exists_bound_of_continuousOn (hv n)
      let C := Real.sqrt (Fintype.card Component)
      refine ⟨C * max B₁ B₂, fun p hp => ⟨?_, ?_⟩⟩
      · exact (xNorm_le_coordinates ((hdata p hp).1 n)).trans
          (mul_le_mul_of_nonneg_left ((hB₁ p hp).trans (le_max_left _ _)) (Real.sqrt_nonneg _))
      · exact (xNorm_le_coordinates ((hdata p hp).2.1 n)).trans
          (mul_le_mul_of_nonneg_left ((hB₂ p hp).trans (le_max_right _ _)) (Real.sqrt_nonneg _))
    choose L hL using hL
    have hδ₂ : δ ∈ Ioc 0 d₂ := ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
    let I := Icc (-(F.time / δ)) (F.time / δ)
    let f (p : P × ℝ) := coordinates m (F.tangent (x p.1) (v p.1) p.2)
    let g (p : P) := (p, t p)
    have hf : ContinuousOn f (S ×ˢ I) :=
      hcontinuous (P := P) (S := S) (x := x) (w := v) (L := L) hδ₂
        (fun p hp => ⟨(hdata p hp).1, (hdata p hp).2.1, (hdata p hp).2.2.1⟩)
        (fun p hp n => hL n p hp) (hx 2) (hv 2) m
    have hg : ContinuousOn g S := continuousOn_id.prodMk ht
    have hmaps : MapsTo g S (S ×ˢ I) := fun p hp => ⟨hp, abs_le.mp (hdata p hp).2.2.2⟩
    change ContinuousOn (f ∘ g) S
    exact hf.comp hg hmaps

namespace TangentWindow

/-- The same entrance bound applies at each reached state of a short slab
whose order-six norms remain below the prescribed size. -/
theorem at_date {F : EinsteinFlow c} {d K δ T : ℝ} {x : Amp} (W : F.TangentWindow d K)
    (hδ : δ ∈ Ioc 0 d) (hx : SmoothEnergy x) (hb : xNorm 6 x ≤ δ)
    (hT : 4 * T < F.time / δ) (hg : ∀ s, |s| ≤ T → xNorm 6 (F.flow x s) ≤ δ)
    {s : ℝ} (hs : |s| ≤ T) : F.TangentInterval K (F.flow x s) (F.time / δ) := by
  have hs' : |s| ≤ F.time / δ := by linarith [abs_nonneg s]
  have hxS := ((W.interval hδ hx hb).solved.2 s (abs_le.mp hs')).2.1
  exact W.interval hδ hxS (hg s hs)

/-- Homogeneous tangents compose across any three dates of the short slab,
including backward propagation. -/
theorem triangle {F : EinsteinFlow c} {d K δ T : ℝ} {x : Amp} (W : F.TangentWindow d K)
    (hδ : δ ∈ Ioc 0 d) (hx : SmoothEnergy x) (hb : xNorm 6 x ≤ δ)
    (hT : 4 * T < F.time / δ) (hg : ∀ s, |s| ≤ T → xNorm 6 (F.flow x s) ≤ δ)
    {s u t : ℝ} (hs : |s| ≤ T) (hu : |u| ≤ T) (ht : |t| ≤ T)
    {v : Amp} (hv : SmoothEnergy v) :
    F.tangent (F.flow x s) v (t - s) =ᵐ[volume]
      F.tangent (F.flow x u) (F.tangent (F.flow x s) v (u - s)) (t - u) := by
  have hbase := W.interval hδ hx hb
  have hS := W.at_date hδ hx hb hT hg hs
  have hU := W.at_date hδ hx hb hT hg hu
  have hdist (a b : ℝ) (ha : |a| ≤ T) (hb' : |b| ≤ T) : |a - b| ≤ 2 * T := by
    calc
      _ ≤ |a| + |b| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
      _ ≤ T + T := add_le_add ha hb'
      _ = _ := (two_mul T).symm
  have hsu := hdist u s hu hs
  have hut := hdist t u ht hu
  have hs' : |s| ≤ F.time / δ := by linarith [abs_nonneg s]
  have hu' : |u| ≤ F.time / δ := by linarith [abs_nonneg u]
  have hsu' : |u - s| ≤ F.time / δ := by linarith [abs_nonneg s]
  have hut' : |t - u| ≤ F.time / δ := by linarith [abs_nonneg s]
  have hsum : |u - s| + |t - u| ≤ F.time / δ := by linarith
  have hroute : F.flow (F.flow x s) (u - s) =ᵐ[volume] F.flow x u := by
    have he : s + (u - s) = u := by ring
    have hr := F.solves_autonomy hbase.solved hS.solved hs' hS.solved.1.symm
      (b := u - s) (by rwa [he]) hsu'
    rw [he] at hr
    exact hr.symm
  have hc := hS.compose (a := u - s) (b := t - u) (v := v)
    (w := F.tangent (F.flow x s) v (u - s)) hU hsum hut' hroute hv EventuallyEq.rfl
    ((hS.equation v hv (u - s) hsu').1)
  rw [show u - s + (t - u) = t - s by ring] at hc
  exact hc

end TangentWindow
end QG.Scalar.Geometry.EinsteinFlow
