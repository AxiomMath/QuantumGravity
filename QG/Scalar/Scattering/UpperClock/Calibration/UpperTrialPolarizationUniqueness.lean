import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedPolarization

/-! A polarized Taylor contribution depends only on its signs and
the original real form. -/

noncomputable section
open scoped ComplexConjugate Classical

namespace QG.Scalar.Scattering
open private trialSlotSign trialSlotProject trialSlotProject_apply from
  QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarization

variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

local notation "L" => ContinuousMultilinearMap ℝ (fun _ : ι => E) ℂ

private theorem trialSlotProject_add (i : ι) (b : Bool) (A B : L) :
    trialSlotProject i b (A+B) = trialSlotProject i b A + trialSlotProject i b B := by
  ext v
  simp only [trialSlotProject_apply, add_apply]
  ring

private theorem trialSlotProject_zero (i : ι) (b : Bool) :
    trialSlotProject i b (0 : L) = 0 := by
  ext v
  simp [trialSlotProject_apply]

private theorem trialSlotProject_of_eigen (i : ι) (b e : Bool) {A : L}
    (h : TrialSlotEigen A i e) :
    trialSlotProject i b A = if b = e then A else 0 := by
  ext v
  have h' := h v (v i)
  rw [Function.update_eq_self] at h'
  rw [trialSlotProject_apply, h']
  have hm : trialSlotSign b * trialSlotSign e = if b = e then -1 else 1 := by
    cases b <;> cases e <;> simp [trialSlotSign, ← pow_two, Complex.I_sq]
  rw [← mul_assoc, hm]
  by_cases hs : b = e <;> simp [hs]

/-- Apply the sign projection in each slot in the given order. -/
def trialSignatureProject (indices : List ι) (b : ι → Bool) (A : L) : L :=
  indices.foldr (fun i => trialSlotProject i (b i)) A

theorem trialSignatureProject_add (indices : List ι) (b : ι → Bool) (A B : L) :
    trialSignatureProject indices b (A+B) =
      trialSignatureProject indices b A + trialSignatureProject indices b B := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    change trialSlotProject i (b i) (trialSignatureProject indices b (A+B)) = _
    rw [ih, trialSlotProject_add]
    rfl

private theorem trialSignatureProject_zero (indices : List ι) (b : ι → Bool) :
    trialSignatureProject indices b (0 : L) = 0 := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    change trialSlotProject i (b i) (trialSignatureProject indices b (0 : L)) = 0
    rw [ih, trialSlotProject_zero]

theorem trialSignatureProject_of_eigen (indices : List ι) (b e : ι → Bool) {A : L}
    (h : ∀ i, TrialSlotEigen A i (e i)) :
    trialSignatureProject indices b A =
      if ∀ i ∈ indices, b i = e i then A else 0 := by
  classical
  induction indices with
  | nil => simp [trialSignatureProject]
  | cons i indices ih =>
    change trialSlotProject i (b i) (trialSignatureProject indices b A) = _
    rw [ih]
    by_cases hmem : ∀ j ∈ indices, b j = e j
    · rw [ite_eq_left hmem, trialSlotProject_of_eigen _ _ _ (h i)]
      have hh : (∀ j ∈ i :: indices, b j = e j) ↔ b i = e i := by
        exact ⟨fun h => h i List.mem_cons_self, fun h j hj => by
          rcases List.mem_cons.mp hj with rfl | hj
          · exact h
          · exact hmem j hj⟩
      exact if_congr hh.symm rfl rfl
    · rw [ite_eq_right hmem, trialSlotProject_zero]
      rw [ite_eq_right (fun hh => hmem fun j hj => hh j (List.mem_cons_of_mem i hj))]

/-- Grouping any signed decomposition by its complete signature gives
the same continuous multilinear form. -/
theorem trialSignatureProject_sum (indices : List ι) (hindices : ∀ i : ι, i ∈ indices)
    (b : ι → Bool) (ls : List ((ι → Bool) × L))
    (he : ∀ x ∈ ls, ∀ i, TrialSlotEigen x.2 i (x.1 i)) :
    trialSignatureProject indices b (ls.map Prod.snd).sum =
      (ls.map fun x => if b = x.1 then x.2 else 0).sum := by
  classical
  induction ls with
  | nil => simpa only [List.map_nil, List.sum_nil] using trialSignatureProject_zero indices b
  | cons x ls ih =>
    simp only [List.map_cons, List.sum_cons, trialSignatureProject_add]
    rw [trialSignatureProject_of_eigen indices b x.1 (he x List.mem_cons_self),
      ih (fun y hy => he y (List.mem_cons_of_mem x hy))]
    have hh : (∀ i ∈ indices, b i = x.1 i) ↔ b = x.1 :=
      ⟨fun h => funext (fun i => h i (hindices i)), fun h i _ => congrFun h i⟩
    rw [if_congr hh rfl rfl]

end QG.Scalar.Scattering
