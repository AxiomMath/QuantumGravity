import QG.Approximation.GramKernels.InactiveTolerance

/-! At full unweighted L² pairings the virtual kernel now approximates all mixed equal-time columns, uniformly on the whole finite stage. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
namespace QG.Approximation
open ScalarModel QG.Spectral

variable {ι : Type} {H : Hilbert} {c : Constants} {D : Dynamics H c.hbar}
    {C : Continuum c.hbar} {k j : ℕ} {V : ActivePlane} {L : LabelLists} {B δ ε : ℝ}

theorem Coupled.of_dist {F : Type} [NormedAddCommGroup F] {x y : F}
    (h : dist x y ≤ δ) (hb : ‖y‖ ≤ B) (hd : δ ≤ 1) (hp : 0 ≤ B) :
    Coupled δ (B+1) x y := by
  rw [dist_eq_norm] at h
  exact ⟨(norm_le_norm_sub_add x y).trans ((add_le_add (h.trans hd) hb).trans_eq
    (add_comm ..)),hb.trans (le_add_of_nonneg_right zero_le_one),
    h.trans (le_mul_of_one_le_right ((norm_nonneg _).trans h) (le_add_of_nonneg_left hp))⟩

def Responds {H : Hilbert} (D : Dynamics H c.hbar) (L : LabelLists) (j : ℕ)
    (v : Fin k → H.E) (E : Expansion (c := c) V D k) (ε : ℝ) :=
  ∀ i t u w, L.tested j u → L.tested j w →
    dist (E.answer i t (foldPair u w)) ⟪(current D).act u (v i),(current D).act w (v t)⟫_ℂ ≤ ε

theorem column_bound {H : Hilbert} {A : Snapshot H} {v : Fin k → H.E} (ht : SmallTable A v L j) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i w, L.tested j w → ‖A.act w (v i)‖ ≤ B := by
  obtain ⟨B,hB⟩ := ht.isBounded.exists_norm_le
  exact ⟨max 0 B,le_max_left ..,fun i w hw =>
    le_max_of_le_right (hB _ ⟨(⟨w,hw⟩,i),rfl⟩)⟩

theorem responding_stage {l : ℕ → ℕ} {v : Fin k → C.H.E}
    (a : PricedLists (c := c) C.D L l) (ha : Boson.SmoothActions C.D C.D.energy)
    (hg : ExpGrowth C.D) (j : ℕ) (hv : ∀ i, v i ∈ regularSet C.D.energy) (he : 0 < ε) :
    ∃ (V : ActivePlane) (E : Expansion (c := c) V C.D k), Responds (c := c) C.D L j v E ε := by
  obtain ⟨B,hB,hb⟩ := column_bound (a.tame.small j hv)
  obtain ⟨η,hη,ht⟩ := inactive_tolerance (c := c) (k := k) (L := L) C j (B+1) (half_pos he)
  let R := 2*(B+1)*(B+1)
  have hr : 0 < R := by unfold R; positivity
  let δ := min η (min 1 (ε/2/R))
  have hp : 0 < δ := lt_min hη (lt_min one_pos (div_pos (half_pos he) hr))
  obtain ⟨V,E,hV,hE⟩ := active_stage (C := C) a ha hg j hv hp
  have hu (i w) (hw : L.tested j w) :
      Coupled δ (B+1) (E.columnAt i w) ((current C.D).act w (v i)) := by
    rw [Expansion.columnAt,ActivePlane.act]
    exact Coupled.of_dist (hE i w hw) (hb i w hw) ((min_le_right ..).trans (min_le_left ..)) hB
  have hm := ht E (fun i b => a.stable.ready (E.mode_regular ha hg i b))
    (fun i w hw => (hu i w hw).left) (fun z hz => (hV z hz).trans (min_le_left ..))
  refine ⟨V,E,fun i t u w h₁ h₂ => (dist_triangle _ _ _).trans
    ((add_le_add (hm i t u w h₁ h₂) ?_).trans_eq (add_halves _))⟩
  rw [dist_eq_norm]
  exact ((hu i u h₁).inner (hu t w h₂)).error.trans
    ((le_div_iff₀ hr).mp ((min_le_right ..).trans (min_le_right ..)))

end QG.Approximation
