import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import QG.Scalar.Scattering.Delay.DelayPairPosition

/-! Splitting the real Taylor forms into complex-linear and
conjugate-linear slots. -/

noncomputable section
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private cis_add_delay from QG.Scalar.Scattering.Delay.DelayPairPosition

variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

local notation "L" => ContinuousMultilinearMap ℝ (fun _ : ι => E) ℂ

private def trialSlotSign (positive : Bool) : ℂ :=
  if positive then Complex.I else -Complex.I

private theorem trialSlotSign_sq (b : Bool) : trialSlotSign b ^ 2 = -1 := by
  cases b <;> simp [trialSlotSign, Complex.I_sq]

private def trialTwistSlotMap (i j : ι) : E →L[ℝ] E :=
  if j = i then ((Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ) else
    ContinuousLinearMap.id ℝ E

private theorem trialTwistSlot_apply (i : ι) (v : ι → E) :
    (fun j => trialTwistSlotMap i j (v j)) = Function.update v i (Complex.I • v i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [trialTwistSlotMap]
  · simp [trialTwistSlotMap, h, Function.update_of_ne]

private def trialSlotProject (i : ι) (positive : Bool) (A : L) : L :=
  (2 : ℂ)⁻¹ • (A - trialSlotSign positive • A.compContinuousLinearMap (trialTwistSlotMap i))

private theorem trialSlotProject_apply (i : ι) (b : Bool) (A : L) (v : ι → E) :
    trialSlotProject i b A v =
      (A v - trialSlotSign b * A (Function.update v i (Complex.I • v i))) / 2 := by
  rw [trialSlotProject, smul_apply, sub_apply,
    smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    trialTwistSlot_apply, smul_eq_mul, smul_eq_mul, div_eq_inv_mul]

/-- The signature records the action of multiplication by the imaginary
unit in one argument of a real form. -/
def TrialSlotEigen (A : L) (i : ι) (b : Bool) : Prop :=
  ∀ (v : ι → E) (x : E), A (Function.update v i (Complex.I • x)) =
    trialSlotSign b * A (Function.update v i x)

private theorem trialSlotProject_eigen (i : ι) (b : Bool) (A : L) :
    TrialSlotEigen (trialSlotProject i b A) i b := by
  intro v x
  have hn : A (Function.update v i (-x)) = -A (Function.update v i x) := by
    simpa only [neg_one_smul] using A.map_update_smul v i (-1 : ℝ) x
  simp only [trialSlotProject_apply, Function.update_self, Function.update_idem, smul_smul,
    ← pow_two, Complex.I_sq, neg_smul, one_smul, hn]
  have hs : trialSlotSign b * trialSlotSign b = -1 := by
    rw [← pow_two, trialSlotSign_sq]
  linear_combination (A (Function.update v i (Complex.I • x)) / 2) * hs

private theorem trialSlotProject_preserves {i j : ι} (hij : i ≠ j)
    (a b : Bool) {A : L} (hj : TrialSlotEigen A j b) :
    TrialSlotEigen (trialSlotProject i a A) j b := by
  intro v x
  simp only [trialSlotProject_apply, Function.update_of_ne hij]
  rw [Function.update_comm hij.symm, Function.update_comm hij.symm]
  rw [hj, hj]
  ring

private theorem trialSlotProject_sum (i : ι) (A : L) :
    trialSlotProject i true A + trialSlotProject i false A = A := by
  ext v
  simp only [add_apply, trialSlotProject_apply, trialSlotSign,
    ite_true, Bool.false_eq_true, ite_false]
  ring

private def trialSignedScalar (b : Bool) (z : ℂ) : ℂ :=
  if b then z else conj z

theorem trialSlotEigen_smul {A : L} {i : ι} {b : Bool} (h : TrialSlotEigen A i b)
    (z : ℂ) (v : ι → E) (x : E) :
    A (Function.update v i (z • x)) = trialSignedScalar b z * A (Function.update v i x) := by
  have hz : z • x = z.re • x + z.im • (Complex.I • x) := by
    nth_rw 1 [← Complex.re_add_im z]
    rw [add_smul, mul_smul]
    change (algebraMap ℝ ℂ z.re) • x + (algebraMap ℝ ℂ z.im) • (Complex.I • x) = _
    simp only [algebraMap_smul]
  rw [hz, A.map_update_add, A.map_update_smul, A.map_update_smul, h]
  simp only [Complex.real_smul]
  rw [← mul_assoc, ← add_mul]
  congr 1
  cases b
  · simp only [trialSignedScalar, trialSlotSign, Bool.false_eq_true, ite_false]
    conv_rhs => rw [← Complex.re_add_im z, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I]
  · simp only [trialSignedScalar, trialSlotSign, ite_true]
    exact Complex.re_add_im z

theorem trialPolarized_scalars [Fintype ι] {A : L} {ε : ι → Bool}
    (h : ∀ i, TrialSlotEigen A i (ε i)) (α : ι → ℂ) (v : ι → E) :
    A (fun i => α i • v i) = (∏ i, trialSignedScalar (ε i) (α i)) * A v := by
  classical
  suffices ∀ s : Finset ι, A (fun i => if i ∈ s then α i • v i else v i) =
      (∏ i ∈ s, trialSignedScalar (ε i) (α i)) * A v by
    simpa only [Finset.mem_univ, ite_true] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let w (j : ι) := if j ∈ s then α j • v j else v j
    have he : (fun j => if j ∈ insert i s then α j • v j else v j) =
        Function.update w i (α i • v i) := by
      funext j
      by_cases hh : j = i
      · subst j
        simp
      · simp [w, hh]
    have hw : Function.update w i (v i) = w := by
      rw [show v i = w i from by simp [w, hi], Function.update_eq_self]
    rw [he, trialSlotEigen_smul (h i), hw, ih, Finset.prod_insert hi, mul_assoc]

/-- After polarizing, the scalar phases of all slots form one
character of the signed total wave vector. -/
theorem trialPolarized_phase [Fintype ι] {A : L} {ε : ι → Bool}
    (h : ∀ i, TrialSlotEigen A i (ε i)) (b : Space3) (k : ι → Space3) (v : ι → E) :
    A (fun i => cis ⟪b,k i⟫_ℝ • v i) =
      cis ⟪b, ∑ i, if ε i then k i else -k i⟫_ℝ * A v := by
  rw [trialPolarized_scalars h]
  congr 1
  have hc (i : ι) : trialSignedScalar (ε i) (cis ⟪b,k i⟫_ℝ) =
      cis ⟪b, if ε i then k i else -k i⟫_ℝ := by
    cases ε i
    · simp [trialSignedScalar, cis, ← Complex.exp_conj]
    · simp [trialSignedScalar]
  simp_rw [hc, inner_sum]
  let s (i : ι) := ⟪b, if ε i then k i else -k i⟫_ℝ
  change (∏ i, cis (s i)) = cis (∑ i, s i)
  generalize (Finset.univ : Finset ι) = T
  induction T using Finset.induction_on with
  | empty => simp [cis]
  | @insert i T hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, cis_add_delay, ih]

/-- Forms obtained from one input by slot projection and real half scaling. -/
inductive TrialPolarizationClosure (A : L) : L → Prop where
  | base : TrialPolarizationClosure A A
  | project (i : ι) (b : Bool) {B : L} :
      TrialPolarizationClosure A B → TrialPolarizationClosure A (trialSlotProject i b B)
  | half {B : L} :
      TrialPolarizationClosure A B → TrialPolarizationClosure A ((1/2 : ℝ) • B)

/-- Polarize every slot using only the projections of the original form. -/
theorem exists_trialPolarization_closed [Fintype ι] (A : L) :
    ∃ terms : List ((ι → Bool) × L),
      (terms.map Prod.snd).sum = A ∧
      (∀ e ∈ terms, ∀ i, TrialSlotEigen e.2 i (e.1 i)) ∧
      ∀ e ∈ terms, TrialPolarizationClosure A e.2 := by
  suffices ∀ s : Finset ι, ∃ terms : List ((ι → Bool) × L),
      (terms.map Prod.snd).sum = A ∧
      (∀ e ∈ terms, ∀ i ∈ s, TrialSlotEigen e.2 i (e.1 i)) ∧
      ∀ e ∈ terms, TrialPolarizationClosure A e.2 by
    obtain ⟨terms, hs, hm, hc⟩ := this Finset.univ
    exact ⟨terms, hs, (fun e he i => hm e he i (Finset.mem_univ i)), hc⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨[(fun _ => true,A)], by simp, by simp, by simp [TrialPolarizationClosure.base]⟩
  | @insert i s hi ih =>
    obtain ⟨ts, hsum, ht, hc⟩ := ih
    let cut (e : (ι → Bool) × L) (b : Bool) :=
      (Function.update e.1 i b, trialSlotProject i b e.2)
    let parts (e : (ι → Bool) × L) := [cut e true, cut e false]
    refine ⟨ts.flatMap parts, ?_, ?_, ?_⟩
    · rw [← hsum]
      clear hsum ht hc
      induction ts with
      | nil => rfl
      | cons e ts ih =>
        simp [List.flatMap_cons, parts, cut, ← add_assoc,
          trialSlotProject_sum, ih]
    · intro e he j hj
      obtain ⟨f, hf, hfe⟩ := List.mem_flatMap.mp he
      have aux (b : Bool) : TrialSlotEigen (cut f b).2 j ((cut f b).1 j) := by
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · simpa [cut] using trialSlotProject_eigen j b f.2
        · have hn : j ≠ i := fun h => hi (h ▸ hj')
          simpa [cut, Function.update_of_ne hn] using
            trialSlotProject_preserves hn.symm b (f.1 j) (ht f hf j hj')
      simp only [parts, List.mem_cons, List.mem_nil_iff, or_false] at hfe
      rcases hfe with rfl | rfl
      · exact aux true
      · exact aux false
    · intro e he
      obtain ⟨f, hf, hfe⟩ := List.mem_flatMap.mp he
      simp only [parts, List.mem_cons, List.mem_nil_iff, or_false] at hfe
      rcases hfe with rfl | rfl
      · exact TrialPolarizationClosure.project i true (hc f hf)
      · exact TrialPolarizationClosure.project i false (hc f hf)

/-- A real continuous multilinear form is a finite sum of forms with
a fixed complex or conjugate sign in every slot. -/
theorem exists_trialPolarization [Fintype ι] (A : L) :
    ∃ terms : List ((ι → Bool) × L),
      (terms.map Prod.snd).sum = A ∧
      ∀ e ∈ terms, ∀ i, TrialSlotEigen e.2 i (e.1 i) := by
  obtain ⟨terms, hsum, he, _⟩ := exists_trialPolarization_closed A
  exact ⟨terms, hsum, he⟩

end QG.Scalar.Scattering
