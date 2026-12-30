import QG.Scalar.Laboratory.Controls.LabDecoderColumns

/-! Native pointer writes, including the inactive and failure occupations. -/

noncomputable section
open scoped Classical ComplexConjugate
namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab QG.Recognition
open private toggle_involutive from QG.Canonical.Propagation
open private decoder_inverse from QG.Scalar.Laboratory.Controls.LabDecoderColumns
open private localGates_commute from QG.Scalar.Laboratory.Controls.LabOccupationGate

variable {ι : Type}

private theorem toggle_spectator {J : Row ι} {j : ι} (hj : j ∉ Set.range J)
    (k : Fin 4) (a : ι → ℕ) : toggle J k a j = a j := by
  have hn : j ≠ J k := fun e => hj ⟨k, e.symm⟩
  simp only [toggle, ite_apply, Function.update_of_ne hn, ite_self]

private theorem setLetter_spectator {I : OnePair ι} {j : ι} (hj : j ∉ Set.range I)
    (r : Fin 4) (a : ι → ℕ) : setLetter I a r j = a j := by
  have hn (s : Bool) : j ≠ I s := fun e => hj ⟨s, e.symm⟩
  simp only [setLetter, ite_eq_right (hn _)]

private theorem toggle_setLetter {I : OnePair ι} {J : Row ι}
    (hIJ : Disjoint (Set.range I) (Set.range J)) (k r : Fin 4) (a : ι → ℕ) :
    toggle J k (setLetter I a r) = setLetter I (toggle J k a) r := by
  have hJ (j : Fin 4) : setLetter I a r (J j) = a (J j) :=
    setLetter_spectator (Set.disjoint_left.mp hIJ.symm ⟨j, rfl⟩) r a
  have hr : ready J (setLetter I a r) ↔ ready J a := by simp only [ready, hJ]
  have ht : tokenAt J (setLetter I a r) k ↔ tokenAt J a k := by simp only [tokenAt, hJ]
  have hne (s : Bool) : J k ≠ I s :=
    fun e => Set.disjoint_left.mp hIJ.symm ⟨k, rfl⟩ ⟨s, e.symm⟩
  have hu (n : ℕ) : Function.update (setLetter I a r) (J k) n =
      setLetter I (Function.update a (J k) n) r := by
    funext j
    by_cases h : j = J k
    · subst j
      simp [setLetter, hne]
    · simp only [Function.update_of_ne h, setLetter]
  by_cases hready : ready J a
  · rw [toggle, ite_eq_left (hr.mpr hready), toggle, ite_eq_left hready, hu]
  · by_cases htoken : tokenAt J a k
    · rw [toggle, ite_eq_right (mt hr.mp hready), ite_eq_left (ht.mpr htoken),
        toggle, ite_eq_right hready, ite_eq_left htoken, hu]
    · rw [toggle, ite_eq_right (mt hr.mp hready), ite_eq_right (mt ht.mp htoken),
        toggle, ite_eq_right hready, ite_eq_right htoken]

private def pointerIndex (I : OnePair ι) (a : ι → ℕ) : Fin 4 :=
  if h : code I a then occupationLetter I a h else 3

private theorem toggle_letter {I : OnePair ι} {J : Row ι}
    (hIJ : Disjoint (Set.range I) (Set.range J)) (k : Fin 4) (a : ι → ℕ) :
    pointerIndex I (toggle J k a) = pointerIndex I a := by
  have h (j : Bool) : toggle J k a (I j) = a (I j) :=
    toggle_spectator (Set.disjoint_left.mp hIJ ⟨j, rfl⟩) k a
  have hc : code I (toggle J k a) ↔ code I a := by simp only [code, h]
  unfold pointerIndex
  split
  · rename_i hh
    rw [dite_eq_left (hc.mp hh)]
    apply Fin.ext
    simp only [occupationLetter, h]
  · rename_i hh
    rw [dite_eq_right (mt hc.mpr hh)]

private theorem toggle_code {I : OnePair ι} {J : Row ι}
    (hIJ : Disjoint (Set.range I) (Set.range J)) (k : Fin 4) (a : ι → ℕ) :
    code I (toggle J k a) ↔ code I a := by
  have h (j : Bool) : toggle J k a (I j) = a (I j) :=
    toggle_spectator (Set.disjoint_left.mp hIJ ⟨j, rfl⟩) k a
  simp only [code, h]

private theorem pointerToggle_involutive {I : OnePair ι} {J : Row ι}
    (hJ : Function.Injective J) (hIJ : Disjoint (Set.range I) (Set.range J)) :
    Function.Involutive (fun a => toggle J (pointerIndex I a) a) := by
  intro a
  change toggle J (pointerIndex I (toggle J (pointerIndex I a) a))
    (toggle J (pointerIndex I a) a) = a
  rw [toggle_letter hIJ, toggle_involutive hJ]

/-- A native pointer is an involution on the physical occupation space.
It rotates to the printed decoder, toggles the actual one-hot row and
rotates back, with the prescribed failure write outside the code. -/
theorem labPointer_involution {c : Constants} {x : Realized c} {w : Field x}
    {A : OscFrame w ι} (D : Ordinary A) (b : Fin 3) {I : OnePair ι} {J : Row ι}
    (hI : Function.Injective I) (hJ : Function.Injective J)
    (hIJ : Disjoint (Set.range I) (Set.range J)) :
    ∃ U : Unitary x.H x.H, Function.Involutive U ∧
      ∀ a v, U (D.V a v) = pointer D b I J a v := by
  obtain ⟨C, hC⟩ := labDecoder_unitary D.toColumns b hI
  obtain ⟨T, hT, hAct⟩ := labOccupation_involution D.toColumns (pointerToggle_involutive hJ hIJ)
  refine ⟨C.symm.trans (T.trans C), ?_, ?_⟩
  · intro v
    change C (T (C.symm (C (T (C.symm v))))) = v
    rw [C.symm_apply_apply, hT, C.apply_symm_apply]
  · intro a v
    change C (T (C.symm (D.V a v))) = _
    by_cases ha : code I a
    · have hInv : C.symm (D.V a v) =
          ∑ k, conj (decoderVector b k (occupationLetter I a ha)) • D.V (setLetter I a k) v := by
        apply C.injective
        rw [C.apply_symm_apply, map_sum]
        simp only [map_smul, hC]
        exact (decoder_inverse D.toColumns b hI ha v).symm
      rw [hInv, map_sum, map_sum, pointer, dite_eq_left ha]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, map_smul, hAct, hC]
      have hk : pointerIndex I (setLetter I a k) = k := by
        rw [pointerIndex, dite_eq_left (setLetter_code hI a k), occupationLetter_set hI]
      rw [hk, labDecoderColumn, dite_eq_left ((toggle_code hIJ k _).mpr (setLetter_code hI a k))]
      have hl : occupationLetter I (toggle J k (setLetter I a k))
          ((toggle_code hIJ k _).mpr (setLetter_code hI a k)) = k := by
        have hh := toggle_letter hIJ k (setLetter I a k)
        rw [pointerIndex, dite_eq_left ((toggle_code hIJ k _).mpr (setLetter_code hI a k)), hk] at hh
        exact hh
      simp only [hl, Finset.smul_sum, smul_smul, setLetter_overwrite, ← toggle_setLetter hIJ]
      apply Finset.sum_congr rfl
      intro r _
      simp only [occupationLetter, mul_comm]
    · have hInv : C.symm (D.V a v) = D.V a v := by
        apply C.injective
        rw [C.apply_symm_apply, hC, labDecoderColumn, dite_eq_right ha]
      rw [hInv, hAct, hC, pointerIndex, dite_eq_right ha, labDecoderColumn,
        dite_eq_right (mt (toggle_code hIJ 3 a).mp ha), pointer, dite_eq_right ha]

private def pointerCoefficient (b : Fin 3) (I : OnePair ι) (a : ι → ℕ) (q : Fin 4 × Fin 4) : ℂ :=
  if h : code I a then decoderVector b q.1 q.2 * conj (decoderVector b q.1 (occupationLetter I a h))
  else if q = (3, 3) then 1 else 0

private def pointerWord (I : OnePair ι) (J : Row ι) (q : Fin 4 × Fin 4) (a : ι → ℕ) :=
  toggle J q.1 (if code I a then setLetter I a q.2 else a)

private theorem pointer_sum {c : Constants} {x : Realized c} {w : Field x}
    {A : OscFrame w ι} (D : Ordinary A) (b : Fin 3) (I : OnePair ι) (J : Row ι)
    (a : ι → ℕ) (v : D.rem.E) :
    pointer D b I J a v =
      ∑ q, pointerCoefficient b I a q • D.V (pointerWord I J q a) v := by
  by_cases h : code I a
  · simp only [pointer, dite_eq_left h, pointerCoefficient, pointerWord, ite_eq_left h, occupationLetter]
    rw [Fintype.sum_prod_type]
  · simp only [pointer, dite_eq_right h, pointerCoefficient, pointerWord, ite_eq_right h,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem pointerWord_spectator (I : OnePair ι) (J : Row ι) (q : Fin 4 × Fin 4)
    (a : ι → ℕ) (j : ι) (hj : j ∉ Set.range I ∪ Set.range J) :
    pointerWord I J q a j = a j := by
  rw [pointerWord, toggle_spectator (fun h => hj (Set.mem_union_right _ h))]
  by_cases h : code I a
  · rw [ite_eq_left h, setLetter_spectator (fun h => hj (Set.mem_union_left _ h))]
  · rw [ite_eq_right h]

private theorem code_congr {I : OnePair ι} {a d : ι → ℕ} (h : ∀ s, a (I s) = d (I s)) :
    code I a ↔ code I d := by
  simp only [code, h]

private theorem pointerCoefficient_congr {b : Fin 3} {I : OnePair ι} {a d : ι → ℕ}
    {q : Fin 4 × Fin 4} (h : ∀ s, a (I s) = d (I s)) :
    pointerCoefficient b I a q = pointerCoefficient b I d q := by
  by_cases ha : code I a
  · have he : occupationLetter I a ha = occupationLetter I d ((code_congr h).mp ha) := by
      apply Fin.ext
      simp only [occupationLetter, h]
    rw [pointerCoefficient, dite_eq_left ha, pointerCoefficient, dite_eq_left ((code_congr h).mp ha), he]
  · rw [pointerCoefficient, dite_eq_right ha, pointerCoefficient, dite_eq_right (mt (code_congr h).mpr ha)]

private theorem pointerWord_local (I : OnePair ι) (J : Row ι) (q : Fin 4 × Fin 4) :
    ∀ a d, Set.EqOn a d (Set.range I ∪ Set.range J) →
      Set.EqOn (pointerWord I J q a) (pointerWord I J q d) (Set.range I ∪ Set.range J) := by
  intro a d h
  let a' := if code I a then setLetter I a q.2 else a
  let d' := if code I d then setLetter I d q.2 else d
  have hc := code_congr (I := I) (fun s => h (Set.mem_union_left _ ⟨s, rfl⟩))
  have hh : Set.EqOn a' d' (Set.range I ∪ Set.range J) := by
    intro j hj
    by_cases ha : code I a
    · simp only [a', d', ite_eq_left ha, ite_eq_left (hc.mp ha), setLetter, h hj]
    · simp only [a', d', ite_eq_right ha, ite_eq_right (mt hc.mpr ha), h hj]
  have hJ (j : Fin 4) : a' (J j) = d' (J j) := hh (Set.mem_union_right _ ⟨j, rfl⟩)
  have hr : ready J a' ↔ ready J d' := by simp only [ready, hJ]
  have ht : tokenAt J a' q.1 ↔ tokenAt J d' q.1 := by simp only [tokenAt, hJ]
  intro j hj
  have hu (n : ℕ) : Function.update a' (J q.1) n j = Function.update d' (J q.1) n j := by
    by_cases he : j = J q.1
    · subst j
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne he, Function.update_of_ne he, hh hj]
  change toggle J q.1 a' j = toggle J q.1 d' j
  simp only [toggle, hr, ht, ite_apply, hu, hh hj]

/-- Distinct detector cells commute on all occupation superpositions. -/
theorem labPointers_commute {c : Constants} {x : Realized c} {w : Field x}
    {A : OscFrame w ι} (D : Ordinary A) {b₀ b₁ : Fin 3} {I₀ I₁ : OnePair ι} {J₀ J₁ : Row ι}
    {U₀ U₁ : Unitary x.H x.H}
    (hU₀ : ∀ a v, U₀ (D.V a v) = pointer D b₀ I₀ J₀ a v)
    (hU₁ : ∀ a v, U₁ (D.V a v) = pointer D b₁ I₁ J₁ a v)
    (hSep : Disjoint (Set.range I₀ ∪ Set.range J₀) (Set.range I₁ ∪ Set.range J₁)) :
    Function.Commute U₀ U₁ := by
  have hComm : U₁.trans U₀ = U₀.trans U₁ := by
    apply unitaryOnTotal (labColumnTotal D.toColumns)
    rintro ⟨a, v⟩
    change U₀ (U₁ (D.V a v)) = U₁ (U₀ (D.V a v))
    rw [hU₁, hU₀]
    simp only [pointer_sum, map_sum, map_smul, hU₀, hU₁, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro r _
    have hCoeff₀ : pointerCoefficient b₀ I₀ (pointerWord I₁ J₁ r a) q =
        pointerCoefficient b₀ I₀ a q :=
      pointerCoefficient_congr (fun s => pointerWord_spectator _ _ _ _ _
        (Set.disjoint_left.mp hSep (Set.mem_union_left _ ⟨s, rfl⟩)))
    have hCoeff₁ : pointerCoefficient b₁ I₁ (pointerWord I₀ J₀ q a) r =
        pointerCoefficient b₁ I₁ a r :=
      pointerCoefficient_congr (fun s => pointerWord_spectator _ _ _ _ _
        (Set.disjoint_left.mp hSep.symm (Set.mem_union_left _ ⟨s, rfl⟩)))
    have hf := localGates_commute hSep (pointerWord_spectator I₀ J₀ q)
      (pointerWord_spectator I₁ J₁ r) (pointerWord_local I₀ J₀ q) (pointerWord_local I₁ J₁ r)
    rw [hCoeff₀, hCoeff₁, hf a, mul_comm]
  exact fun v => DFunLike.congr_fun hComm v

/-- The two frozen pointers form an involution. -/
theorem labDetect_involution {c : Constants} {x : Realized c} {w : Field x}
    [Fintype ι] {A : OscFrame w ι} (D : Ordinary A) (b : Bool → Fin 3) (I : Rails ι)
    (J : Writers ι) (hI : ∀ s, Function.Injective (I s))
    (hJ : ∀ s, Function.Injective (J false s))
    (hIJ : ∀ s, Disjoint (Set.range (I s)) (Set.range (J false s)))
    (hSep : Disjoint (Set.range (I false) ∪ Set.range (J false false))
      (Set.range (I true) ∪ Set.range (J false true))) :
    ∃ V : Unitary x.H x.H, Function.Involutive V ∧ Canonical.Timing.does D V (.detect b I J) := by
  choose U hU hAct using fun s => labPointer_involution D (b s) (hI s) (hJ s) (hIJ s)
  have hComm := labPointers_commute D (hAct false) (hAct true) hSep
  have hInv : Function.Involutive (U false |>.trans (U true)) := by
    intro v
    change U true (U false (U true (U false v))) = v
    have he := hComm (U false v)
    change U false (U true (U false v)) = U true (U false (U false v)) at he
    rw [he, hU false v, hU true v]
  exact ⟨_, hInv, U, rfl, hAct⟩

/-- The two independently addressed pointers realize the frozen detect step
by one bounded logarithm, including the failure route of each detector. -/
theorem labDetect_logGate {c : Constants} {x : Realized c} {w : Field x}
    [Fintype ι] {A : OscFrame w ι} (D : Ordinary A) (b : Bool → Fin 3) (I : Rails ι)
    (J : Writers ι) (hI : ∀ s, Function.Injective (I s))
    (hJ : ∀ s, Function.Injective (J false s))
    (hIJ : ∀ s, Disjoint (Set.range (I s)) (Set.range (J false s)))
    (hSep : Disjoint (Set.range (I false) ∪ Set.range (J false false))
      (Set.range (I true) ∪ Set.range (J false true))) :
    ∃ K : Op x.H, Canonical.Timing.logGate D (.detect b I J) K := by
  obtain ⟨U, hU, hAct⟩ := labDetect_involution D b I J hI hJ hIJ hSep
  exact ⟨_, labLog_of_involution D _ U hU hAct⟩

end QG.Scalar.Laboratory
