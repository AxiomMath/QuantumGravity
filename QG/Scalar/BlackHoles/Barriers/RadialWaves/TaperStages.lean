import QG.Scalar.BlackHoles.Barriers.RadialWaves.TaperLimit
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureFade

/-! Fixed-list untapering and propagation of the uniform error through
both halves of every angular transition. -/

noncomputable section
open Filter Set QG.ScalarModel.Null QG.ScalarModel.BH
open QG.Canonical.Aperture (Stages finiteRate Untapering)
open scoped Topology

namespace QG.Scalar.Barriers

theorem fixedList_untapering (F : Barrier) (L : Finset Multiplet)
    (hL : ∀ i ∈ L, validMode i.1 i.2) : Untapering F L := by
  let d := fun n : ℕ => frozenTaper L hL (D := 13 + n) (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
  have hd : Tendsto (fun n => (d n).D) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 13))
      tendsto_natCast_atTop_atTop
  exact ⟨d, fun _ => rfl, hd, fixedList_rate_limit F hd (fun _ => rfl)⟩

private theorem between_dates {u : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    {n : ℕ} {x : ℝ} (hx : u n ≤ x) :
    ∃ j ≥ n, x ∈ Ico (u j) (u (j+1)) := by
  by_contra h
  have hlo (j : ℕ) (hj : n ≤ j) : u j ≤ x := by
    induction j, hj using Nat.le_induction with
    | base => exact hx
    | succ j hj ih => exact le_of_not_gt fun he => h ⟨j, hj, ih, he⟩
  obtain ⟨j, hj, ht⟩ := ((eventually_ge_atTop n).and (hu.eventually (eventually_gt_atTop x))).exists
  exact not_lt_of_ge (hlo j hj) ht

theorem stages_remove_taper {F : Barrier} {d : ℝ → Taper} (A : Stages F d)
    (hD : MonotoneOn (fun c => (d c).D) (Ioi 0)) :
    Tendsto (fun c => statRate (d c) - finiteRate F (d c).list) atTop (𝓝 0) := by
  have hend := tendsto_atTop_mono (fun n => (A.ordered n).2.1.le) A.ends
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := eventually_atTop.1 (A.accuracy.eventually (gt_mem_nhds hε))
  filter_upwards [eventually_ge_atTop (A.join n)] with c hc
  obtain ⟨j, hj, hlow, hhigh⟩ := between_dates hend hc
  have hl : (d c).list = A.lists (j+1) := by
    rcases lt_or_ge c (A.start (j+1)) with h | h
    · exact (A.after j c ⟨hlow,h⟩).1
    · exact A.before (j+1) c ⟨h,hhigh⟩
  have hpos := (A.ordered j).1.trans (A.ordered j).2.1
  have hd := (A.radius j).1.trans (hD hpos (hpos.trans_le hlow) hlow)
  have he := A.adequate j (d c) (by simp [hl]) hd
  rw [dist_zero_right, Real.norm_eq_abs]
  exact he.trans_lt (hn j hj)

/-- One readiness radius handles both lists and both multiplicity budgets. -/
theorem stage_radius_exists (F : Barrier) (L : ℕ → Finset Multiplet) (n : ℕ) :
    ∃ D : ℝ, (∀ m ∈ ({n,n+1} : Set ℕ), (∑ i ∈ L m, (multiplicity i : ℝ)) ≤ D) ∧
      ∀ d : Taper, d.list ∈ ({L n, L (n+1)} : Set (Finset Multiplet)) → D ≤ d.D →
        |statRate d - finiteRate F d.list| ≤ 1 / ((n:ℝ) + 1) := by
  let M (m : ℕ) := ∑ i ∈ L m, (multiplicity i : ℝ)
  obtain ⟨D, hD⟩ := adjacent_lists_adequate F (L n) (L (n+1))
    (by positivity : 0 < 1 / ((n:ℝ)+1))
  refine ⟨max D (max (M n) (M (n+1))), ?_, fun d hd h => hD d hd ((le_max_left _ _).trans h)⟩
  intro m hm
  simp only [mem_insert_iff, mem_singleton_iff] at hm
  rcases hm with rfl | rfl
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

end QG.Scalar.Barriers
