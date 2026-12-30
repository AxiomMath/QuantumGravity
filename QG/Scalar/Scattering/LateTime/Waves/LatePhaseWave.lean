import QG.Scalar.Scattering.LateTime.Waves.LatePhaseRow
import QG.Scalar.Scattering.LateTime.Groups.LateGroupPartition
import QG.Scalar.Scattering.LateTime.Waves.LateWave

/-! A finite collection of phase rows on actual Fock sectors. A
regular unmarked wave uses just the zero-gap partition. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {n N : ℕ} {split : Bool}
    {t D L D' L' E : ℝ}

/-- Physical waves on a finite occupation interval after free inversion. -/
def LatePhaseWave (x : Realized c) (N : ℕ) (split : Bool) (t D L : ℝ) (v : x.H.E) : Prop :=
  finiteCount x N v ∧ ∀ n ≤ N, LatePhaseRow c split t D L (x.F.wave n v)

theorem LatePhaseRow.mono {u : Sector n} (h : LatePhaseRow c split t D L u)
    (hD : D ≤ D') (hL : L ≤ L') : LatePhaseRow c split t D' L' u := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,fun p i => ⟨fun k => ((hf p i).1 k).trans hD,(hf p i).2.1,
    fun k l => ((hf p i).2.2 k l).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))⟩,he⟩

theorem LatePhaseWave.mono {u : x.H.E} (h : LatePhaseWave x N split t D L u)
    (hD : D ≤ D') (hL : L ≤ L') : LatePhaseWave x N split t D' L' u :=
  ⟨h.1,fun n hn => (h.2 n hn).mono hD hL⟩

theorem LatePhaseRow.single {u v : Sector n} (p : LatePhaseIndex n split)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hu : ∀ i, (∀ k, ‖u k i‖ ≤ D) ∧
      (∀ k, 1 < ‖k‖ → u k i = 0) ∧ ∀ k l, ‖u k i - u l i‖ ≤ L*‖k-l‖)
    (he : v =ᵐ[volume] latePhaseTerm c t p u) : LatePhaseRow c split t D L v := by
  let f := fun q : LatePhaseIndex n split => if q = p then u else 0
  have hz (q) (hq : q ≠ p) : f q = 0 := ite_eq_right hq
  refine ⟨f,?_,?_⟩
  · intro q i
    by_cases hq : q = p
    · rw [show f q = u from ite_eq_left hq]
      exact hu i
    rw [hz q hq]
    simp only [Pi.zero_apply,sub_zero,norm_zero]
    exact ⟨fun _ => hD,fun _ _ => trivial,fun _ _ => mul_nonneg hL (norm_nonneg _)⟩
  · rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _),show f p = u from ite_eq_left rfl]
    · exact he
    intro q _ hq
    rw [hz q hq]
    funext k i
    exact mul_zero _

theorem LateWave.phase {u : x.H.E} (h : LateWave x N E 0 D u) (hD : 0 ≤ D)
    (t : ℝ) : LatePhaseWave x N false t D D u := by
  refine ⟨h.1,?_⟩
  intro m hm
  obtain ⟨U,hU,hj⟩ := h.2 m hm
  obtain ⟨π,hπ,_⟩ := late_group_partition c (Function.surjective_id (α := Fin m))
  let p : LatePhaseIndex m false := ⟨π,hπ.1,by simp⟩
  refine LatePhaseRow.single (u := U) p hD hD ?_ (hU.trans ?_)
  · intro i
    refine ⟨fun k => hj.size k i,fun k hk => ?_,fun k l => ?_⟩
    · exact congrFun (not_ne_iff.mp (fun hne => hk.not_ge (hj.support k hne).1)) i
    · exact (convex_univ : Convex ℝ (Set.univ : Set (Shell m))).norm_image_sub_le_of_norm_fderiv_le
        (fun q _ => (hj.smooth i).differentiable (by norm_num) q)
        (fun q _ => hj.jet q i) (Set.mem_univ l) (Set.mem_univ k)
  · refine Eventually.of_forall fun k => ?_
    funext i
    have hgap : splitGap c π k = 0 := by
      rw [splitGap, QG.Scalar.Integration.RegisteredSplitting.groupSingleton_energy c hπ, sub_self,zero_div]
    change U k i = cis (t * splitGap c π k) * U k i
    simp [hgap,cis]

end QG.Scalar.Scattering
