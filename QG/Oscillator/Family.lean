import QG.Oscillator.Disk
import Mathlib.Data.Finsupp.Interval

/-! Continuous bounded-degree phase polynomials. The finite expansion
allows all choices of numerical constants before the compact parameter. -/
noncomputable section
namespace QG.Oscillator
open ScalarModel MvPolynomial
variable {n : ℕ} {X : Type*} [TopologicalSpace X]

inductive SymbolFamily : (X → PhasePoly n) → Prop where
  | term (p : PhasePoly n) {c : X → ℂ} (hc : Continuous c) :
      SymbolFamily (fun x => c x • p)
  | add {P Q : X → PhasePoly n} (hP : SymbolFamily P) (hQ : SymbolFamily Q) :
      SymbolFamily (fun x => P x + Q x)

theorem SymbolFamily.const (p : PhasePoly n) : SymbolFamily (fun _ : X => p) := by
  simpa using (term p (continuous_const (y := (1:ℂ)) : Continuous (fun _ : X => (1:ℂ))))

theorem SymbolFamily.sum {ι : Type*} (s : Finset ι) (P : ι → X → PhasePoly n)
    (h : ∀ i ∈ s, SymbolFamily (P i)) : SymbolFamily (fun x => ∑ i ∈ s, P i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (X := X) (0 : PhasePoly n))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem SymbolFamily.of_coeff {P : X → PhasePoly n} {J : ℕ}
    (hdeg : ∀ x, (P x).totalDegree ≤ J)
    (hc : ∀ m, Continuous (fun x => (P x).coeff m)) : SymbolFamily P := by
  classical
  let f : Variable n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => J
  let s := Finset.Icc 0 f
  have hs (x) : (P x).support ⊆ s := by
    intro m hm
    refine Finset.mem_Icc.mpr ⟨fun _ => Nat.zero_le _,fun i => ?_⟩
    change m i ≤ J
    exact (le_degreeOf_of_mem_support i hm).trans ((degreeOf_le_totalDegree _ i).trans (hdeg x))
  have he : P = fun x => ∑ m ∈ s, (P x).coeff m • (monomial m 1 : PhasePoly n) := by
    funext x
    simp only [smul_monomial, smul_eq_mul, mul_one]
    exact (as_sum (P x)).trans (Finset.sum_subset (hs x) fun m _ hm => by
      rw [notMem_support_iff.mp hm,map_zero])
  exact he.symm ▸ (SymbolFamily.sum s (fun m x => (P x).coeff m • (monomial m 1 : PhasePoly n))
    fun m _ => term _ (hc m))

variable {P Q : X → PhasePoly n}

theorem SymbolFamily.coeff (h : SymbolFamily P) (m : Variable n →₀ ℕ) :
    Continuous (fun x => (P x).coeff m) := by
  induction h with
  | term p hc => simp only [coeff_smul,smul_eq_mul]; exact hc.mul continuous_const
  | add _ _ ih ik => simp only [AddMonoidAlgebra.coeff_add]; exact ih.add ik

theorem SymbolFamily.degree (h : SymbolFamily P) : ∃ J, ∀ x, (P x).totalDegree ≤ J := by
  induction h with
  | term p hc => exact ⟨p.totalDegree,fun _ => totalDegree_smul_le _ p⟩
  | add _ _ ih ik =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ik
    exact ⟨max a b,fun x => (totalDegree_add _ _).trans (max_le_max (ha x) (hb x))⟩

theorem SymbolFamily.map (h : SymbolFamily P) (L : PhasePoly n →ₗ[ℂ] PhasePoly n) :
    SymbolFamily (fun x => L (P x)) := by
  induction h with
  | term p hc => simp only [map_smul]; exact term _ hc
  | add _ _ ih ik => simp only [map_add]; exact ih.add ik

theorem SymbolFamily.sub (h : SymbolFamily P) (h' : SymbolFamily Q) :
    SymbolFamily (fun x => P x - Q x) := by
  simpa only [LinearMap.neg_apply, LinearMap.id_apply, sub_eq_add_neg] using
    h.add (h'.map (-LinearMap.id))

theorem SymbolFamily.mul_const (h : SymbolFamily P) (p : PhasePoly n) :
    SymbolFamily (fun x => P x * p) :=
  h.map ((LinearMap.mul ℂ (PhasePoly n)).flip p)

theorem compact_coeff_bound [CompactSpace X] {c : X → ℂ} (hc : Continuous c) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, ‖c x‖ ≤ B := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),
    fun x => (hB x (Set.mem_univ _)).trans (le_max_right _ _)⟩

theorem SymbolFamily.disk [CompactSpace X] (h : SymbolFamily P) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, DiskBound (P x) R B := by
  induction h with
  | @term p c hc =>
    obtain ⟨A,hA,he⟩ := compact_coeff_bound hc
    obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Variable n → ℂ) R).exists_bound_of_continuousOn
      p.continuous_eval.continuousOn
    refine ⟨A * max 1 B,mul_pos hA (zero_lt_one.trans_le (le_max_left _ _)),fun x z hz => ?_⟩
    have hp : DiskBound p R (max 1 B) := fun u hu =>
      (hB u (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hR).mpr hu))).trans
        (le_max_right _ _)
    exact (hp.smul (c x) z hz).trans (mul_le_mul_of_nonneg_right (he x)
      (zero_le_one.trans (le_max_left _ _)))
  | add _ _ ih ik =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨B,hB,hb⟩ := ik
    exact ⟨A+B,add_pos hA hB,fun x => (ha x).add (hb x)⟩

end QG.Oscillator
