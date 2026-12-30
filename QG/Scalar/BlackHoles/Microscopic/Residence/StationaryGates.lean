import QG.Scalar.BlackHoles.Microscopic.Residence.OrdinaryContact
import QG.Scalar.BlackHoles.Microscopic.Partners.TerminalContact
import QG.Scalar.BlackHoles.Microscopic.Partners.FiniteGateCompletion
import QG.Scalar.BlackHoles.Microscopic.Partners.TerminalFit

/-! The ordinary and collective contacts, together with the identity and
unused-energy completion, in the literal canonical `Gates` structure. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical Matrix BigOperators

namespace QG.Scalar.Microscopic

open private monopoleGamma_mem from QG.Scalar.BlackHoles.Microscopic.Partners.TerminalContact

variable {s : IdleLaw.Setting} (d : Mesh s)

private def vacuum (m : ℕ) (i : Fin (dimension d m)) : Address := (m, i.val, 0)

private theorem vacuum_valid (m : ℕ) (i : Fin (dimension d m)) :
    acceptable d m (vacuum d m i) := by
  refine ⟨?_, i.isLt, ?_⟩ <;> simp [vacuum, index]

private def attachVacuum {κ : Type} {m : ℕ} (e : κ ↪ Address) (h : ∀ k, (e k).2.2 ≠ 0) :
    Fin (dimension d m) ⊕ κ ↪ Address := by
  refine ⟨Sum.elim (vacuum d m) e, ?_⟩
  rintro (i | k) (j | l) he
  · exact congrArg Sum.inl (Fin.ext (congrArg (fun a : Address => a.2.1) he))
  · exact False.elim (h l (congrArg (fun a : Address => a.2.2) he).symm)
  · exact False.elim (h k (congrArg (fun a : Address => a.2.2) he))
  · exact congrArg Sum.inr (e.injective he)

private structure BlockAt (m : ℕ) where
  I : Type
  finite : Fintype I
  label : I ↪ Address
  valid : ∀ i, acceptable d m (label i)
  gate : Matrix I I ℂ
  unitary : let _ := finite; gate ∈ Matrix.unitaryGroup I ℂ
  symmetric : gateᵀ = gate

private theorem unitary_decEq_congr {ι : Type*} [Fintype ι] (a b : DecidableEq ι)
    (U : Matrix ι ι ℂ) :
    U ∈ @Matrix.unitaryGroup ι a _ ℂ _ _ ↔ U ∈ @Matrix.unitaryGroup ι b _ ℂ _ _ := by
  rw [Subsingleton.elim a b]

private def ordinaryBlock (D : Allocation d) (F : Barrier) (m : ℕ)
    (U : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin (dimension d m)) ℂ)
    (hspace : 0 < spacing s) (hm : 0 < m) : BlockAt d m where
  I := Fin (dimension d m) ⊕ OrdinaryOutgoing D m
  finite := inferInstance
  label := attachVacuum d ⟨Subtype.val, Subtype.val_injective⟩ (fun b => b.property.2.1)
  valid := by
    intro i
    cases i with
    | inl j => exact vacuum_valid d m j
    | inr b => exact b.property.1
  gate := ordinaryContact D F m U
  unitary := by
    convert (ordinaryContact_unitary D F hspace hm hU).1 using 1
    exact unitary_decEq_congr _ _ _
  symmetric := (ordinaryContact_unitary D F hspace hm hU).2

private theorem terminalWord_positive {m : ℕ} {ν : IdleLaw.Word} (hν : terminal d m ν) :
    ∀ j ∈ ν.support, 0 < j.2 := by
  obtain ⟨_, a, b, hp, rfl⟩ := hν
  have ha (i) : a i ≠ 0 := by
    intro he
    have hh := (hp i).2.1
    norm_num [he] at hh
  have hb (i) : b i ≠ 0 := by
    intro he
    have hh := (hp i).2.2
    have hz : (a i : ℝ) ≠ 0 := by exact_mod_cast ha i
    norm_num [he, div_self hz] at hh
  intro j hj
  by_contra! hn
  have hzero : j.2 = 0 := Nat.eq_zero_of_le_zero hn
  apply Finsupp.mem_support_iff.mp hj
  simp only [Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hae : (monopole, a i) ≠ j := fun hh => ha i ((congrArg Prod.snd hh).trans hzero)
  have hbe : (monopole, b i) ≠ j := fun hh => hb i ((congrArg Prod.snd hh).trans hzero)
  simp [hae, hbe]

private theorem word_ne_zero_of_index {m : ℕ} {ν : IdleLaw.Word} (hm : 0 < m) (h : index ν = m) :
    ν ≠ 0 := by
  rintro rfl
  simp [index] at h
  omega

private theorem dimension_pos (m : ℕ) : 0 < dimension d m := by
  change 0 < ⌊Real.exp (d.rate * ((m : ℝ) * spacing s) ^ 2)⌋₊
  apply (Nat.le_floor_iff (by positivity) (n := 1)).mpr
  rw [Nat.cast_one]
  exact Real.one_le_exp_iff.mpr (mul_nonneg d.allowed.2.2.2.2.1.1.le (sq_nonneg _))

private theorem dimension_zero : dimension d 0 = 1 := by
  simp [IdleLaw.dimension, Driven.dim]

private def terminalLabel {m : ℕ} (w : Fin (dimension d m) ↪ {ν : IdleLaw.Word // terminal d m ν}) :
    Fin (dimension d m) ↪ Address :=
  ⟨fun i => (0, 0, (w i).val), fun _ _ h => w.injective (Subtype.ext (congrArg (fun a : Address => a.2.2) h))⟩

private def terminalBlock (F : Barrier) {m : ℕ} (hm : 0 < m)
    (w : Fin (dimension d m) ↪ {ν : IdleLaw.Word // terminal d m ν})
    (ht : ∀ i, allTrigger F m (w i).val s ∈ Set.Icc (0 : ℝ) 1) : BlockAt d m where
  I := Fin (dimension d m) ⊕ Fin (dimension d m)
  finite := inferInstance
  label := attachVacuum d (terminalLabel d w) (fun i => word_ne_zero_of_index hm (w i).property.1)
  valid := by
    intro i
    cases i with
    | inl j => exact vacuum_valid d m j
    | inr j =>
      change acceptable d m (0, 0, (w j).val)
      exact ⟨by simpa using (w j).property.1,
        by simp [dimension_zero], terminalWord_positive d (w j).property⟩
  gate := terminalContact fun i => allTrigger F m (w i).val s
  unitary := by
    convert (terminalContact_unitary _ ht).1 using 1
    exact unitary_decEq_congr _ _ _
  symmetric := (terminalContact_unitary _ ht).2

private def fallbackWord (m : ℕ) : IdleLaw.Word := Finsupp.single (monopole, m) 1

private theorem fallback_valid {m : ℕ} (hm : 0 < m) :
    acceptable d m (0, 0, fallbackWord m) := by
  refine ⟨by simp [index, fallbackWord], by simp [dimension_zero], ?_⟩
  intro j hj
  have h : j = (monopole, m) := by
    by_contra hn
    exact Finsupp.mem_support_iff.mp hj (by simp [fallbackWord, Ne.symm hn])
  exact h ▸ hm

private def fallbackLabel (m : ℕ) : Unit ↪ Address :=
  ⟨fun _ => (0, 0, fallbackWord m), fun _ _ _ => Subsingleton.elim _ _⟩

private def fallbackCols (F : Barrier) (m : ℕ) : Matrix Unit (Fin (dimension d m)) ℂ :=
  fun _ i => if i.val = 0 then
    (Real.sqrt (Γ F .scalar 0 (IdleLaw.mass s m * IdleLaw.mass s m)) : ℂ) else 0

private theorem fallbackCols_rows (F : Barrier) (m : ℕ) (k : Unit) (i j : Fin (dimension d m))
    (hi : fallbackCols d F m k i ≠ 0) (hj : fallbackCols d F m k j ≠ 0) : i = j := by
  have h₁ : i.val = 0 := by by_contra h; exact hi (ite_eq_right h)
  have h₂ : j.val = 0 := by by_contra h; exact hj (ite_eq_right h)
  exact Fin.ext (h₁.trans h₂.symm)

private def fallbackBlock (F : Barrier) {m : ℕ} (hm : 0 < m) (hspace : 0 < spacing s)
    (U : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin (dimension d m)) ℂ) : BlockAt d m := by
  let A := fallbackCols d F m
  have hp : 0 < IdleLaw.mass s m := mul_pos (Nat.cast_pos.mpr hm) hspace
  have ht := monopoleGamma_mem F (mul_pos hp hp)
  have hmass (i : Fin (dimension d m)) : (∑ k, ‖A k i‖ ^ 2) ≤ 1 := by
    rw [Fintype.sum_unique]
    change ‖if i.val = 0 then (Real.sqrt (Γ F .scalar 0 _) : ℂ) else 0‖ ^ 2 ≤ 1
    split
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht.1]
      exact ht.2
    · simp
  have h := phasedContact_unitary A (fallbackCols_rows d F m) hmass hU
  have hn (u : Unit) : (fallbackLabel m u).2.2 ≠ 0 :=
    word_ne_zero_of_index hm (by simp [fallbackLabel, fallbackWord, index])
  refine ⟨Fin (dimension d m) ⊕ Unit, inferInstance, attachVacuum d (fallbackLabel m) hn,
    ?_, phasedContact A U, ?_, h.2⟩
  · rintro (j | j)
    · exact vacuum_valid d m j
    · exact fallback_valid d hm
  · convert h.1 using 1
    exact unitary_decEq_congr _ _ _

private def groundBlock (m : ℕ) : BlockAt d m where
  I := Fin 0
  finite := inferInstance
  label := ⟨Fin.elim0, fun i => i.elim0⟩
  valid := fun i => i.elim0
  gate := 1
  unitary := by
    have h : (1 : Matrix (Fin 0) (Fin 0) ℂ) ∈ Matrix.unitaryGroup (Fin 0) ℂ := one_mem _
    convert h using 1
    exact unitary_decEq_congr _ _ _
  symmetric := Matrix.transpose_one

private def blocksOfAt (a : ∀ m, BlockAt d m) : GateBlocks d where
  Index := fun m => (a m).I
  finite := fun m => (a m).finite
  label := fun m => (a m).label
  validLabel := fun m => (a m).valid
  gate := fun m => (a m).gate
  unitary := fun m => (a m).unitary
  symmetric := fun m => (a m).symmetric

/-- Inputs to the exact grid contact include the common right mixer and
the explicit dimension fit at the terminal boundary. -/
structure StationaryContactData where
  spacing_pos : 0 < spacing s
  total_pos : 0 < s.2.1
  mix : ∀ m, Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ
  unitary : ∀ m, mix m ∈ Matrix.unitaryGroup (Fin (dimension d m)) ℂ
  terminal_separate : ∀ m, boundary d m → ¬ main d m
  terminal_fit : ∀ m, boundary d m →
    0 < terminalSize d / 2 ∧ 60 ≤ m / (terminalSize d / 2) ∧
      (dimension d m : ℝ) ≤
        (((m / (terminalSize d / 2)) / 40 + 1 - terminalSize d / 2 : ℕ) : ℝ) ^
          (terminalSize d / 2) / ((terminalSize d / 2).factorial : ℝ)

variable {d} (G : StationaryContactData d) (D : Allocation d) (F : Barrier)

private theorem ordinary_pos (G : StationaryContactData d) {m : ℕ} (h : main d m ∨ lowRange d m) : 0 < m := by
  have hp : 0 < IdleLaw.mass s m := by
    rcases h with h | h
    · exact (mul_pos d.allowed.2.2.2.1.1 G.total_pos).trans_le h.1
    · exact (mul_nonneg (zero_le_one.trans d.allowed.2.2.2.2.2.2.1.le) (Real.sqrt_nonneg _)).trans_lt h.1
  by_contra! hn
  have hm : m = 0 := Nat.eq_zero_of_le_zero hn
  simp [hm, IdleLaw.mass] at hp

private theorem boundary_pos (G : StationaryContactData d) {m : ℕ} (h : boundary d m) : 0 < m := by
  have hf := (G.terminal_fit m h).2.1
  by_contra! hn
  have hzero : m = 0 := Nat.eq_zero_of_le_zero hn
  simp [hzero] at hf

private def finalWords {m : ℕ} (h : boundary d m) :
    Fin (dimension d m) ↪ {ν : IdleLaw.Word // terminal d m ν} :=
  terminalWordBank_of_bound d m (G.terminal_fit m h).1 (G.terminal_fit m h).2.1 (G.terminal_fit m h).2.2

private theorem finalWords_trigger {m : ℕ} (h : boundary d m) (i : Fin (dimension d m)) :
    allTrigger F m (finalWords G h i).val s ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : 0 < IdleLaw.mass s m := mul_pos (Nat.cast_pos.mpr (boundary_pos G h)) G.spacing_pos
  have hquot : 0 < m / (terminalSize d / 2) := lt_of_lt_of_le (by decide : 0 < 60) (G.terminal_fit m h).2.1
  have hmq : 0 < IdleLaw.mass s (m / (terminalSize d / 2)) :=
    mul_pos (Nat.cast_pos.mpr hquot) G.spacing_pos
  exact (terminal_trigger F d m (finalWords G h i).property G.spacing_pos
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2/5) hm) hmq) le_rfl).1

private theorem boundary_not_low {m : ℕ} (h : boundary d m) : ¬ lowRange d m :=
  fun h' => (not_lt_of_ge h.2) h'.1

private def chosenBlock (m : ℕ) : BlockAt d m :=
  if hp : main d m ∨ lowRange d m then ordinaryBlock d D F m (G.mix m) (G.unitary m) G.spacing_pos (ordinary_pos G hp)
  else if hb : boundary d m then terminalBlock d F (boundary_pos G hb) (finalWords G hb) (finalWords_trigger G F hb)
  else if hm : 0 < m then fallbackBlock d F hm G.spacing_pos (G.mix m) (G.unitary m)
  else groundBlock d m

private def tableBlocks : GateBlocks d := blocksOfAt d (chosenBlock G D F)

private theorem table_ground : (tableBlocks G D F).C (0, 0, 0) (0, 0, 0) = 1 := by
  have hv : acceptable d 0 (0, 0, 0) := vacuum_valid d 0 ⟨0, dimension_pos d 0⟩
  rw [GateBlocks.C_at_charge _ hv hv]
  have ho : ¬ (main d 0 ∨ lowRange d 0) := fun h => Nat.lt_irrefl 0 (ordinary_pos G h)
  have hb : ¬ boundary d 0 := fun h => Nat.lt_irrefl 0 (boundary_pos G h)
  change extendContact (chosenBlock G D F 0).label (chosenBlock G D F 0).gate _ _ = _
  rw [show chosenBlock G D F 0 = groundBlock d 0 by simp [chosenBlock, ho, hb]]
  have hout : (0, 0, 0) ∉ Set.range (groundBlock d 0).label := by rintro ⟨i, _⟩; exact i.elim0
  rw [extendContact_outside_left _ _ hout, ite_eq_left rfl]

private theorem table_positive (m : ℕ) (hm : main d m ∨ lowRange d m)
    (j : Fin (dimension d m)) (b : Address) (hn : b.2.2 ≠ 0) :
    (tableBlocks G D F).C b (vacuum d m j) =
      ∑ i, IdleLaw.amplitude D F m i.val b * G.mix m i j := by
  by_cases hb : acceptable d m b
  · rw [GateBlocks.C_at_charge _ hb (vacuum_valid d m j)]
    change extendContact (chosenBlock G D F m).label (chosenBlock G D F m).gate b (vacuum d m j) = _
    let T := ordinaryBlock d D F m (G.mix m) (G.unitary m) G.spacing_pos (ordinary_pos G hm)
    rw [show chosenBlock G D F m = T by simp [chosenBlock, T, hm]]
    by_cases hs : part b.2.2 (D.I m)
    · let k : OrdinaryOutgoing D m := ⟨b, hb, hn, hs⟩
      exact (extendContact_active T.label T.gate (Sum.inr k) (Sum.inl j)).trans
        (ordinaryContact_read D F m (G.mix m) k j)
    · have hout : b ∉ Set.range T.label := by
        rintro ⟨i | a, he⟩
        · exact hn ((congrArg (fun p : Address => p.2.2) he).symm)
        · exact hs (he ▸ a.property.2.2)
      have hne : b ≠ vacuum d m j := fun he => hn (congrArg (fun p : Address => p.2.2) he)
      rw [extendContact_outside_left _ _ hout, ite_eq_right hne,
        ordinaryContact_outside D F (G.mix m) b (fun h => hs h.2) j]
  · rw [ordinaryContact_outside D F (G.mix m) b (fun h => hb h.1) j]
    by_contra h
    exact hb (GateBlocks.C_charge _ (vacuum_valid d m j) h)

private theorem table_terminal (m : ℕ) (hm : boundary d m) :
    ∃ endWord : Fin (dimension d m) ↪ IdleLaw.Word, ∀ j, terminal d m (endWord j) ∧
      ‖(tableBlocks G D F).C (0, 0, endWord j) (vacuum d m j)‖ ^ 2 = allTrigger F m (endWord j) s ∧
      ∀ b, (tableBlocks G D F).C b (vacuum d m j) ≠ 0 → b = vacuum d m j ∨ b = (0, 0, endWord j) := by
  let W := finalWords G hm
  let t (i : Fin (dimension d m)) := allTrigger F m (W i).val s
  let T := terminalBlock d F (boundary_pos G hm) W (finalWords_trigger G F hm)
  have hord : ¬ (main d m ∨ lowRange d m) := fun h => h.elim (G.terminal_separate m hm) (boundary_not_low hm)
  have hblock : chosenBlock G D F m = T := by simp [chosenBlock, hord, hm, T, W]
  have hread {u v : Address} (hu : acceptable d m u) (hv : acceptable d m v) :
      (tableBlocks G D F).C u v = extendContact T.label T.gate u v := by
    rw [GateBlocks.C_at_charge _ hu hv]
    change extendContact (chosenBlock G D F m).label (chosenBlock G D F m).gate u v = _
    rw [hblock]
  let ew : Fin (dimension d m) ↪ IdleLaw.Word := W.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hentry (a b : T.I) := extendContact_active T.label T.gate a b
  refine ⟨ew, fun j => ⟨(W j).property, ?_, ?_⟩⟩
  · change ‖(tableBlocks G D F).C (T.label (Sum.inr j)) (T.label (Sum.inl j))‖ ^ 2 = t j
    rw [hread (T.valid (Sum.inr j)) (T.valid (Sum.inl j)), hentry (Sum.inr j) (Sum.inl j)]
    change ‖terminalContact t (.inr j) (.inl j)‖ ^ 2 = t j
    rw [terminalContact_outgoing, ite_eq_left rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (finalWords_trigger G F hm j).1]
  · intro b hb
    have hvalid := GateBlocks.C_charge _ (vacuum_valid d m j) hb
    rw [hread hvalid (vacuum_valid d m j)] at hb
    by_cases hr : b ∈ Set.range T.label
    · obtain ⟨i | i, rfl⟩ := hr
      · left
        have he : i = j := by
          by_contra hn
          apply hb
          exact (hentry (Sum.inl i) (Sum.inl j)).trans (terminalContact_vacuum t hn)
        subst i
        rfl
      · right
        have he : i = j := by
          by_contra hn
          apply hb
          exact (hentry (Sum.inr i) (Sum.inl j)).trans
            ((terminalContact_outgoing t i j).trans (ite_eq_right hn))
        subst i
        rfl
    · left
      by_contra hne
      exact hb (by rw [extendContact_outside_left _ _ hr, ite_eq_right hne])

private theorem table_fallback (m : ℕ) (hm : 0 < m)
    (ha : ¬ main d m) (hl : ¬ lowRange d m) (hb : ¬ boundary d m) :
    ∃ j < dimension d m, (tableBlocks G D F).C (0, 0, fallbackWord m) (m, j, 0) ≠ 0 := by
  let T := fallbackBlock d F hm G.spacing_pos (G.mix m) (G.unitary m)
  let i₀ : Fin (dimension d m) := ⟨0, dimension_pos d m⟩
  have hblock : chosenBlock G D F m = T := by simp [chosenBlock, ha, hl, hb, hm, T]
  have hright : G.mix m * (G.mix m)ᴴ = 1 :=
    mul_eq_one_comm.mp (Matrix.mem_unitaryGroup_iff'.mp (G.unitary m))
  have hrow : ∃ j, G.mix m i₀ j ≠ 0 := by
    by_contra! hrs
    have he := congrArg (fun V : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ => V i₀ i₀) hright
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at he
    simp [hrs] at he
  obtain ⟨j, hrow⟩ := hrow
  refine ⟨j.val, j.isLt, ?_⟩
  change (tableBlocks G D F).C (T.label (Sum.inr ())) (T.label (Sum.inl j)) ≠ 0
  rw [GateBlocks.C_at_charge _ (T.valid (Sum.inr ())) (T.valid (Sum.inl j))]
  change extendContact (chosenBlock G D F m).label (chosenBlock G D F m).gate _ _ ≠ 0
  rw [hblock]
  rw [extendContact_active T.label T.gate (Sum.inr ()) (Sum.inl j)]
  change phasedContact (fallbackCols d F m) (G.mix m) (Sum.inr ()) (Sum.inl j) ≠ 0
  rw [phasedContact_nonzero_read _ _ (fallbackCols_rows d F m), Matrix.mul_apply,
    Finset.sum_eq_single i₀]
  · let z := IdleLaw.mass s m * IdleLaw.mass s m
    have hz : 0 < z := mul_pos (mul_pos (Nat.cast_pos.mpr hm) G.spacing_pos)
      (mul_pos (Nat.cast_pos.mpr hm) G.spacing_pos)
    have hp : 0 < Γ F .scalar 0 z :=
      (div_pos (by positivity) (by positivity)).trans_le (QG.Scalar.Barriers.gamma_monopole_static F hz)
    change (if i₀.val = 0 then (Real.sqrt (Γ F .scalar 0 z) : ℂ) else 0) * G.mix m i₀ j ≠ 0
    rw [ite_eq_left rfl]
    exact mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr hp).ne') hrow
  · intro i _ hi
    rw [show fallbackCols d F m () i = 0 from ite_eq_right (fun h => hi (Fin.ext h)), zero_mul]
  · simp

/-- All canonical charge sectors, with the same right mixer used by the
ordinary columns and the phase-corrected zero port. -/
def stationaryGates : Gates F d where
  slots := D
  mix := G.mix
  one := fun m => Matrix.mem_unitaryGroup_iff'.mp (G.unitary m)
  C := (tableBlocks G D F).C
  symmetric := (tableBlocks G D F).C_symmetric
  charge := fun _ _ hv _ h => (tableBlocks G D F).C_charge hv h
  unitary := fun _ _ _ hv hu => (tableBlocks G D F).C_columns hu hv
  ground := table_ground G D F
  positive := table_positive G D F
  last := table_terminal G D F
  extend := table_fallback G D F

/-- The physical gates exist for every family of right mixers on each
mesh above one common threshold. Their slots use the same cavity
allocation on every appearance of the participating list. -/
theorem exists_stationaryGates_largeMass (Amax Cmax xMin : ℝ)
    (hAmax : 0 ≤ Amax) (hxMin : 0 < xMin) :
    ∃ M₀ : ℝ, ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
      d.A ≤ Amax → d.C ≤ Cmax → xMin ≤ d.x₀ →
      ∀ (F : Barrier) (U : ∀ m, Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ),
      (∀ m, U m ∈ Matrix.unitaryGroup (Fin (dimension d m)) ℂ) →
      ∃ (hM : 0 < s.2.1) (hL : 0 < length₂ s) (g : Gates F d),
        g.slots = stationaryAllocation hM hL ∧ g.mix = U := by
  obtain ⟨Mfit, hfit⟩ := terminalFit_largeMass Amax Cmax hAmax
  obtain ⟨Msep, hsep⟩ := terminal_not_main_largeMass Cmax xMin hxMin
  refine ⟨max (Real.exp 1) (max Mfit Msep), fun {s} hs d hA hC hx F U hU => ?_⟩
  have hM : 0 < s.2.1 := (Real.exp_pos _).trans_le ((le_max_left _ _).trans hs)
  have hlog : 1 ≤ Real.log s.2.1 := by
    have h := Real.log_le_log (Real.exp_pos 1) ((le_max_left _ _).trans hs)
    rwa [Real.log_exp] at h
  have hL : 0 < length₂ s := pow_pos (zero_lt_one.trans_le hlog) _
  let G : StationaryContactData d :=
    ⟨div_pos (by positivity) (mul_pos hM hL), hM, U, hU,
      hsep ((le_max_right _ _).trans ((le_max_right _ _).trans hs)) d hC hx,
      hfit ((le_max_left _ _).trans ((le_max_right _ _).trans hs)) d hA hC⟩
  exact ⟨hM, hL, stationaryGates G (stationaryAllocation hM hL) F, rfl, rfl⟩

end QG.Scalar.Microscopic
