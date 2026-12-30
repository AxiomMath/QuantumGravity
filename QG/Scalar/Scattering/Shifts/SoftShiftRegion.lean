import QG.Scalar.Scattering.SoftLimits.Packets.SharedLeg
import QG.Scalar.Scattering.Collision.Generators.Core
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.Thickening

/-! Angular separation for a bounded number of shifts. Adjoining zero
to the set of momenta permits creation and removal of a soft slot. -/

noncomputable section
open Set Metric TopologicalSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {m n : ℕ} {U V : Set (Shell 2)}

def softLegs (p : Shell n) : NonemptyCompacts Space3 :=
  ⟨⟨insert 0 (range p), ((finite_range p).insert _).isCompact⟩, insert_nonempty _ _⟩

theorem softLegs_perm (σ : Equiv.Perm (Fin n)) (p : Shell n) :
    softLegs (p ∘ σ) = softLegs p := by
  apply NonemptyCompacts.ext
  change insert 0 (range (p ∘ σ)) = insert 0 (range p)
  rw [σ.surjective.range_comp]

private theorem softLegs_append (p : Shell m) (s : Shell n) :
    softLegs (Fin.append p s) = softLegs p ⊔ softLegs s := by
  apply NonemptyCompacts.ext
  change insert 0 (range (Fin.append p s)) =
    insert 0 (range p) ∪ insert 0 (range s)
  have h : range (Fin.append p s) = range p ∪ range s := by
    ext v
    constructor
    · rintro ⟨j,rfl⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · exact Or.inl ⟨i,(Fin.append_left _ _ _).symm⟩
      exact Or.inr ⟨i,(Fin.append_right _ _ _).symm⟩
    rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨_,Fin.append_left _ _ i⟩
    exact ⟨_,Fin.append_right _ _ i⟩
  rw [h]
  ext
  simp only [mem_insert_iff,mem_union]
  tauto

theorem softLegs_append_le (p : Shell m) (q : Shell n) {l : ℕ} (s : Shell l) :
    dist (softLegs (Fin.append p s)) (softLegs (Fin.append q s)) ≤
      dist (softLegs p) (softLegs q) := by
  rw [softLegs_append,softLegs_append]
  simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,NNReal.coe_one,one_mul] using
    NonemptyCompacts.lipschitz_sup.dist_le_mul (softLegs p,softLegs s) (softLegs q,softLegs s)

theorem softLegs_triple {p : Shell 2} {q : Shell 3} {δ : ℝ}
    (hs : ‖q 2‖ ≤ δ) (h : ∀ j : Fin 2, dist (p j) (q j.castSucc) ≤ δ) :
    dist (softLegs p) (softLegs q) ≤ δ := by
  have hδ := (norm_nonneg _).trans hs
  change hausdorffDist (insert 0 (range p)) (insert 0 (range q)) ≤ δ
  apply hausdorffDist_le_of_mem_dist hδ
  · rintro _ (rfl | ⟨j,rfl⟩)
    · exact ⟨0,mem_insert _ _,by simpa using hδ⟩
    exact ⟨_,mem_insert_of_mem _ (mem_range_self _),h j⟩
  rintro _ (rfl | ⟨j,rfl⟩)
  · exact ⟨0,mem_insert _ _,by simpa using hδ⟩
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact ⟨0,mem_insert _ _,by rw [dist_zero_right]; exact hs⟩
  exact ⟨_,mem_insert_of_mem _ (mem_range_self i),by rw [dist_comm]; exact h i⟩

theorem softLegs_continuous : Continuous (softLegs (n := n)) := by
  refine (show LipschitzWith 1 (softLegs (n := n)) from LipschitzWith.of_dist_le_mul ?_).continuous
  intro p q
  rw [NNReal.coe_one,one_mul]
  change hausdorffDist (insert 0 (range p)) (insert 0 (range q)) ≤ dist p q
  have h (u v : Shell n) : ∀ x ∈ insert 0 (range u),
      ∃ y ∈ insert 0 (range v), dist x y ≤ dist u v := by
    rintro _ (rfl | ⟨i,rfl⟩)
    · exact ⟨0,mem_insert _ _,by simp⟩
    exact ⟨_,mem_insert_of_mem _ (mem_range_self i),dist_le_pi_dist u v i⟩
  apply hausdorffDist_le_of_mem_dist dist_nonneg (h p q)
  rw [dist_comm p q]
  exact h q p

private theorem softLegs_disjoint (h : Hard U V) :
    Disjoint (softLegs '' U) (softLegs '' V) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  obtain ⟨δ,hδ,hl,hr,_⟩ := h.2.2
  have hm (i : Fin 2) : p i = q 0 ∨ p i = q 1 := by
    have hi : p i ∈ softLegs q := he.symm ▸
      (show p i ∈ softLegs p from mem_insert_of_mem _ (mem_range_self i))
    rcases (show p i = 0 ∨ p i ∈ range q from hi) with hz | ⟨j,hj⟩
    · exact (norm_pos_iff.mp (hδ.trans_le ((hl _ hp).1 i)) hz).elim
    fin_cases j
    · exact Or.inl hj.symm
    exact Or.inr hj.symm
  have hn (i : Fin 2) : q i = p 0 ∨ q i = p 1 := by
    have hi : q i ∈ softLegs p := he ▸
      (show q i ∈ softLegs q from mem_insert_of_mem _ (mem_range_self i))
    rcases (show q i = 0 ∨ q i ∈ range p from hi) with hz | ⟨j,hj⟩
    · exact (norm_pos_iff.mp (hδ.trans_le ((hr _ hq).1 i)) hz).elim
    fin_cases j
    · exact Or.inl hj.symm
    exact Or.inr hj.symm
  have hpq : (p 0 = q 0 ∧ p 1 = q 1) ∨ (p 0 = q 1 ∧ p 1 = q 0) := by
    have := hm 0
    have := hm 1
    have := hn 0
    have := hn 1
    grind
  have ht : total p = total q := by
    rcases hpq with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;> simp [total,Fin.sum_univ_two,h₀,h₁,add_comm]
  exact (hm 0).elim (hard_no_shared_leg le_rfl le_rfl h hp hq ht 0 0)
    (hard_no_shared_leg le_rfl le_rfl h hp hq ht 0 1)

/-- The cut is specified in physical units at scale a. -/
def softShiftRegion (c : Constants) (U : Set (Shell 2)) (a D δ : ℝ) (n : ℕ) : Set (Shell n) :=
  {k | (freeTotal c.hbar k).1 ≤ D*a ∧
    softLegs (a⁻¹ • (c.hbar • k)) ∈ thickening δ (softLegs '' U)}

theorem softShiftRegion_perm (c : Constants) (U : Set (Shell 2)) (a D δ : ℝ)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    k ∘ σ ∈ softShiftRegion c U a D δ n ↔ k ∈ softShiftRegion c U a D δ n := by
  have hf : freeTotal c.hbar (k ∘ σ) = freeTotal c.hbar k :=
    Equiv.sum_comp σ (fun i => c.hbar • (‖k i‖,k i))
  simp only [softShiftRegion,mem_ofPred_eq,hf,show a⁻¹ • (c.hbar • (k ∘ σ)) =
    (a⁻¹ • (c.hbar • k)) ∘ σ from rfl,softLegs_perm]

theorem softShiftRegion_measurable (c : Constants) (U : Set (Shell 2)) (a D δ : ℝ)
    (n : ℕ) : MeasurableSet (softShiftRegion c U a D δ n) := by
  have h : Continuous (fun k : Shell n => (freeTotal c.hbar k).1) := by
    unfold freeTotal
    fun_prop
  have hc : Continuous (fun k : Shell n => a⁻¹ • (c.hbar • k)) :=
    by fun_prop
  have ho : IsOpen (thickening δ (softLegs '' U)) := isOpen_thickening
  exact (measurableSet_le h.measurable (show Measurable (fun _ : Shell n => D*a) from measurable_const)).inter
    (ho.preimage (softLegs_continuous.comp hc)).measurableSet

theorem softShiftRegion_disjoint (h : Hard U V) :
    ∃ δ > (0 : ℝ), ∀ c a D E ε η, ε ≤ δ → η ≤ δ → ∀ n,
      Disjoint (softShiftRegion c U a D ε n) (softShiftRegion c V a E η n) := by
  obtain ⟨δ,hδ,hs⟩ := (softLegs_disjoint h).exists_thickenings
    (h.1.image softLegs_continuous) (h.2.1.image softLegs_continuous).isClosed
  refine ⟨δ,hδ,fun c a D E ε η hε hη n => Set.disjoint_left.mpr fun k hu hv => ?_⟩
  exact Set.disjoint_left.mp hs (thickening_mono hε _ hu.2) (thickening_mono hη _ hv.2)

end QG.Scalar.Scattering
