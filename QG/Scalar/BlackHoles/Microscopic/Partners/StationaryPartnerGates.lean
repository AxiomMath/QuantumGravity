import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryEscape
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerVacuumThinning
import QG.Canonical.BlackHoles.PartnerWalk

/-! The finite matrices and address labels of the stationary contact, and the
ordinary contact with the partner transmission in the same phase decomposition. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical Matrix BigOperators ComplexConjugate

namespace QG.Scalar.Microscopic

open private vacuum attachVacuum BlockAt BlockAt.I BlockAt.label BlockAt.valid BlockAt.gate
  BlockAt.unitary BlockAt.symmetric unitary_decEq_congr
  ordinaryBlock terminalBlock terminalLabel fallbackBlock fallbackLabel fallbackWord fallbackCols
  groundBlock chosenBlock tableBlocks table_fallback ordinary_pos boundary_pos boundary_not_low finalWords
  finalWords_trigger word_ne_zero_of_index from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
open private ordinary_vacuum_eq terminal_vacuum_eq fallback_vacuum_eq residual_nonneg
  residual_le_one from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryEscape
open private physicalColumns physicalColumns_rows physicalColumns_mass from
  QG.Scalar.BlackHoles.Microscopic.Residence.OrdinaryContact
open private difference vacuumInclusion vacuumColumn stack from QG.Scalar.BlackHoles.Microscopic.Residence.ContactReflection
open private contactResidual realColumns realColumns_gram realColumns_zero rowPhase
  rowDiagonal_unitary from QG.Scalar.BlackHoles.Microscopic.Residence.ContactPhases

variable {s : IdleLaw.Setting} {d : Mesh s}
variable (G : StationaryContactData d) (D : Allocation d) (F : Barrier)

/-- The finite blocks whose address completion is literally the stationary gate. -/
def stationaryGateBlocks : GateBlocks d := tableBlocks G D F

theorem stationaryGateBlocks_read (u v : Address) :
    (stationaryGates G D F).C u v = (stationaryGateBlocks G D F).C u v := rfl

private theorem stationaryGate_read_of_block {m : ℕ} (B : BlockAt d m)
    (hB : chosenBlock G D F m = B) {u v : Address}
    (hu : acceptable d m u) (hv : acceptable d m v) :
    (stationaryGates G D F).C u v = extendContact (BlockAt.label B) (BlockAt.gate B) u v := by
  change (tableBlocks G D F).C u v = _
  rw [GateBlocks.C_at_charge _ hu hv]
  change extendContact (BlockAt.label (chosenBlock G D F m))
    (BlockAt.gate (chosenBlock G D F m)) u v = _
  rw [hB]

private theorem stationaryGate_active_of_block {m : ℕ} (B : BlockAt d m)
    (hB : chosenBlock G D F m = B) (i j : BlockAt.I B) :
    (stationaryGates G D F).C (BlockAt.label B i) (BlockAt.label B j) =
      BlockAt.gate B i j :=
  (stationaryGate_read_of_block G D F B hB (BlockAt.valid B i) (BlockAt.valid B j)).trans
    (extendContact_active _ _ i j)

/-- The ordinary finite axes are the vacuum rows and the canonical
nonempty outgoing addresses. -/
def stationaryOrdinaryLabel (m : ℕ) : Fin (dimension d m) ⊕ OrdinaryOutgoing D m ↪ Address :=
  attachVacuum d ⟨Subtype.val, Subtype.val_injective⟩ (fun b => b.property.2.1)

@[simp] theorem stationaryOrdinaryLabel_vacuum {m : ℕ} (i : Fin (dimension d m)) :
    stationaryOrdinaryLabel D m (.inl i) = (m, i.val, 0) := rfl

@[simp] theorem stationaryOrdinaryLabel_outgoing {m : ℕ} (b : OrdinaryOutgoing D m) :
    stationaryOrdinaryLabel D m (.inr b) = b.val := rfl

theorem stationaryOrdinary_completion {m : ℕ} (hm : main d m ∨ lowRange d m)
    {u v : Address} (hu : acceptable d m u) (hv : acceptable d m v) :
    (stationaryGates G D F).C u v =
      extendContact (stationaryOrdinaryLabel D m) (ordinaryContact D F m (G.mix m)) u v := by
  let B := ordinaryBlock d D F m (G.mix m) (G.unitary m) G.spacing_pos (ordinary_pos G hm)
  have hB : chosenBlock G D F m = B := by simp [chosenBlock, hm, B]
  exact stationaryGate_read_of_block G D F B hB hu hv

theorem stationaryOrdinary_read {m : ℕ} (hm : main d m ∨ lowRange d m)
    (i j : Fin (dimension d m) ⊕ OrdinaryOutgoing D m) :
    (stationaryGates G D F).C (stationaryOrdinaryLabel D m i) (stationaryOrdinaryLabel D m j) =
      ordinaryContact D F m (G.mix m) i j := by
  let B := ordinaryBlock d D F m (G.mix m) (G.unitary m) G.spacing_pos (ordinary_pos G hm)
  have hB : chosenBlock G D F m = B := by simp [chosenBlock, hm, B]
  exact stationaryGate_active_of_block G D F B hB i j

/-- The particular terminal word bank chosen by the stationary gate. -/
def stationaryTerminalWords {m : ℕ} (hb : boundary d m) :
    Fin (dimension d m) ↪ {ν : IdleLaw.Word // terminal d m ν} :=
  finalWords G hb

/-- The terminal finite axes are vacuum rows and ground addresses carrying
their corresponding terminal words. -/
def stationaryTerminalLabel {m : ℕ} (hb : boundary d m) :
    Fin (dimension d m) ⊕ Fin (dimension d m) ↪ Address :=
  attachVacuum d (terminalLabel d (stationaryTerminalWords G hb))
    (fun i => word_ne_zero_of_index (boundary_pos G hb) (stationaryTerminalWords G hb i).property.1)

@[simp] theorem stationaryTerminalLabel_vacuum {m : ℕ} (hb : boundary d m)
    (i : Fin (dimension d m)) :
    stationaryTerminalLabel G hb (.inl i) = (m, i.val, 0) := rfl

@[simp] theorem stationaryTerminalLabel_outgoing {m : ℕ} (hb : boundary d m)
    (i : Fin (dimension d m)) :
    stationaryTerminalLabel G hb (.inr i) = (0, 0, (stationaryTerminalWords G hb i).val) := rfl

theorem stationaryTerminal_trigger {m : ℕ} (hb : boundary d m) (i : Fin (dimension d m)) :
    allTrigger F m (stationaryTerminalWords G hb i).val s ∈ Set.Icc (0 : ℝ) 1 :=
  finalWords_trigger G F hb i

private def stationaryTerminalBlock {m : ℕ} (hb : boundary d m) : BlockAt d m :=
  terminalBlock d F (boundary_pos G hb) (finalWords G hb) (finalWords_trigger G F hb)

private theorem chosenBlock_terminal {m : ℕ} (hb : boundary d m) :
    chosenBlock G D F m = stationaryTerminalBlock G F hb := by
  simp [chosenBlock, G.terminal_separate m hb, boundary_not_low hb, hb, stationaryTerminalBlock]

theorem stationaryTerminal_completion {m : ℕ} (hb : boundary d m)
    {u v : Address} (hu : acceptable d m u) (hv : acceptable d m v) :
    (stationaryGates G D F).C u v =
      extendContact (stationaryTerminalLabel G hb)
        (terminalContact fun i => allTrigger F m (stationaryTerminalWords G hb i).val s) u v :=
  stationaryGate_read_of_block G D F _ (chosenBlock_terminal G D F hb) hu hv

theorem stationaryTerminal_read {m : ℕ} (hb : boundary d m)
    (i j : Fin (dimension d m) ⊕ Fin (dimension d m)) :
    (stationaryGates G D F).C (stationaryTerminalLabel G hb i) (stationaryTerminalLabel G hb j) =
      (terminalContact fun k => allTrigger F m (stationaryTerminalWords G hb k).val s) i j :=
  stationaryGate_active_of_block G D F _ (chosenBlock_terminal G D F hb) i j

theorem stationaryTerminal_outgoing_active {m : ℕ} (hb : boundary d m)
    (i : Fin (dimension d m)) :
    (stationaryGates G D F).C (stationaryTerminalLabel G hb (.inr i)) (m, i.val, 0) ≠ 0 := by
  rw [← stationaryTerminalLabel_vacuum G hb i, stationaryTerminal_read G D F hb,
    terminalContact_outgoing, ite_eq_left rfl]
  exact Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (terminal_trigger_pos G (boundary_pos G hb)
      (stationaryTerminalWords G hb i).property)).ne'

/-- The fallback finite axes are the vacuum rows and the single
ground address carrying a monopole at the whole source level. -/
def stationaryFallbackLabel {m : ℕ} (hm : 0 < m) :
    Fin (dimension d m) ⊕ Unit ↪ Address :=
  attachVacuum d (fallbackLabel m)
    (fun _ => word_ne_zero_of_index hm (by simp [fallbackLabel, fallbackWord, index]))

@[simp] theorem stationaryFallbackLabel_vacuum {m : ℕ} (hm : 0 < m)
    (i : Fin (dimension d m)) :
    stationaryFallbackLabel (d := d) hm (.inl i) = (m, i.val, 0) := rfl

@[simp] theorem stationaryFallbackLabel_outgoing {m : ℕ} (hm : 0 < m) (u : Unit) :
    stationaryFallbackLabel (d := d) hm (.inr u) = (0, 0, Finsupp.single (monopole, m) 1) := rfl

/-- The fallback has the canonical single outgoing row before right mixing. -/
def stationaryFallbackContact (m : ℕ) :
    Matrix (Fin (dimension d m) ⊕ Unit) (Fin (dimension d m) ⊕ Unit) ℂ :=
  phasedContact (fallbackCols d F m) (G.mix m)

theorem stationaryFallback_unitary {m : ℕ} (hm : 0 < m) :
    stationaryFallbackContact G F m ∈ Matrix.unitaryGroup (Fin (dimension d m) ⊕ Unit) ℂ ∧
      (stationaryFallbackContact G F m)ᵀ = stationaryFallbackContact G F m := by
  let B := fallbackBlock d F hm G.spacing_pos (G.mix m) (G.unitary m)
  refine ⟨?_, BlockAt.symmetric B⟩
  convert BlockAt.unitary B using 1
  exact unitary_decEq_congr _ _ _

private theorem chosenBlock_fallback {m : ℕ} (hm : 0 < m)
    (ho : ¬ (main d m ∨ lowRange d m)) (hb : ¬ boundary d m) :
    chosenBlock G D F m = fallbackBlock d F hm G.spacing_pos (G.mix m) (G.unitary m) := by
  simp [chosenBlock, hm, ho, hb]

theorem stationaryFallback_completion {m : ℕ} (hm : 0 < m)
    (ho : ¬ (main d m ∨ lowRange d m)) (hb : ¬ boundary d m)
    {u v : Address} (hu : acceptable d m u) (hv : acceptable d m v) :
    (stationaryGates G D F).C u v =
      extendContact (stationaryFallbackLabel hm) (stationaryFallbackContact G F m) u v :=
  stationaryGate_read_of_block G D F _ (chosenBlock_fallback G D F hm ho hb) hu hv

theorem stationaryFallback_read {m : ℕ} (hm : 0 < m)
    (ho : ¬ (main d m ∨ lowRange d m)) (hb : ¬ boundary d m)
    (i j : Fin (dimension d m) ⊕ Unit) :
    (stationaryGates G D F).C (stationaryFallbackLabel hm i) (stationaryFallbackLabel hm j) =
      stationaryFallbackContact G F m i j :=
  stationaryGate_active_of_block G D F _ (chosenBlock_fallback G D F hm ho hb) i j

private theorem chosenBlock_ground : chosenBlock G D F 0 = groundBlock d 0 := by
  have ho : ¬ (main d 0 ∨ lowRange d 0) := fun h => Nat.lt_irrefl 0 (ordinary_pos G h)
  have hb : ¬ boundary d 0 := fun h => Nat.lt_irrefl 0 (boundary_pos G h)
  simp [chosenBlock, ho, hb]

theorem stationaryGround_index : IsEmpty ((stationaryGateBlocks G D F).Index 0) := by
  change IsEmpty (BlockAt.I (chosenBlock G D F 0))
  rw [chosenBlock_ground]
  exact (inferInstance : IsEmpty (Fin 0))

/-- The ground charge block has no active axes. Its read comes from the
identity on unused addresses. -/
theorem stationaryGround_read {u v : Address} (hu : acceptable d 0 u) (hv : acceptable d 0 v) :
    (stationaryGates G D F).C u v = if u = v then 1 else 0 := by
  rw [stationaryGate_read_of_block G D F _ (chosenBlock_ground G D F) hu hv]
  have hout : u ∉ Set.range (BlockAt.label (groundBlock d 0)) := by
    rintro ⟨i, _⟩
    exact Fin.elim0 i
  have h := extendContact_outside_left _ (BlockAt.gate (groundBlock d 0)) hout v
  by_cases huv : u = v <;> simpa [huv] using h

theorem stationaryOrdinary_vacuum {m : ℕ} (hm : main d m ∨ lowRange d m) :
    stationaryVacuum (stationaryGates G D F) m =
      contactZeroBlock (ordinaryVacuumResidual D F m) (G.mix m) :=
  ordinary_vacuum_eq G D hm

theorem stationaryTerminal_vacuum {m : ℕ} (hb : boundary d m) :
    stationaryVacuum (stationaryGates G D F) m =
      Matrix.diagonal (fun i => (Real.sqrt (1 - allTrigger F m
        (stationaryTerminalWords G hb i).val s) : ℂ)) :=
  terminal_vacuum_eq G D hb

/-- The unmixed fallback vacuum amplitude on each source axis. -/
def stationaryFallbackResidual (m : ℕ) : Fin (dimension d m) → ℝ :=
  contactResidual (fallbackCols d F m)

theorem stationaryFallback_vacuum {m : ℕ} (hm : 0 < m)
    (ho : ¬ (main d m ∨ lowRange d m)) (hb : ¬ boundary d m) :
    stationaryVacuum (stationaryGates G D F) m =
      contactZeroBlock (stationaryFallbackResidual (d := d) F m) (G.mix m) :=
  fallback_vacuum_eq G D hm ho hb

theorem stationaryGround_vacuum :
    stationaryVacuum (stationaryGates G D F) 0 = 1 := by
  ext i j
  have hd : dimension d 0 = 1 := by simp [IdleLaw.dimension, Driven.dim]
  have hi : i.val = 0 := by have := i.isLt; omega
  have hj : j.val = 0 := by have := j.isLt; omega
  have hij : i = j := Fin.ext (hi.trans hj.symm)
  subst j
  rw [Matrix.one_apply_eq]
  change (stationaryGates G D F).C (0, i.val, 0) (0, i.val, 0) = 1
  rw [hi]
  exact (stationaryGates G D F).ground

/-- The ordinary finite matrix at a crossing source with transmission τ.
Use the original row phases even at zero transmission. -/
def stationaryThinnedOrdinary (m : ℕ) (τ : ℝ) :
    Matrix (Fin (dimension d m) ⊕ OrdinaryOutgoing D m)
      (Fin (dimension d m) ⊕ OrdinaryOutgoing D m) ℂ :=
  let A := physicalColumns D F m
  partnerThinnedContact (ordinaryVacuumResidual D F m) (realColumns A) (G.mix m)
    (Matrix.diagonal (rowPhase A)) τ

private theorem ordinaryResidual_bounds (m : ℕ) (i : Fin (dimension d m)) :
    ordinaryVacuumResidual D F m i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨residual_nonneg _ _, residual_le_one _ _⟩

theorem stationaryThinnedOrdinary_unitary {m : ℕ} (hm : main d m ∨ lowRange d m)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    stationaryThinnedOrdinary G D F m τ ∈
      Matrix.unitaryGroup (Fin (dimension d m) ⊕ OrdinaryOutgoing D m) ℂ ∧
    (stationaryThinnedOrdinary G D F m τ)ᵀ = stationaryThinnedOrdinary G D F m τ := by
  exact partnerThinnedContact_unitary (by intro k i; simp [realColumns])
    (realColumns_gram _ (physicalColumns_rows D F m)
      (physicalColumns_mass D F G.spacing_pos (ordinary_pos G hm)))
    (G.unitary m) (rowDiagonal_unitary _) hτ

theorem stationaryThinnedOrdinary_vacuum {m : ℕ} {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    (stationaryThinnedOrdinary G D F m τ).toBlocks₁₁ =
      contactZeroBlock (fun i => partnerResidual (ordinaryVacuumResidual D F m i) τ) (G.mix m) :=
  partnerThinnedContact_vacuum (ordinaryResidual_bounds D F m) (realColumns_zero _)
    (G.mix m) _ hτ

theorem stationaryThinnedOrdinary_outgoing {m : ℕ} {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1)
    (b : OrdinaryOutgoing D m) (j : Fin (dimension d m)) :
    stationaryThinnedOrdinary G D F m τ (.inr b) (.inl j) =
      (Real.sqrt τ : ℂ) * ordinaryContact D F m (G.mix m) (.inr b) (.inl j) :=
  partnerThinnedContact_nonempty (ordinaryResidual_bounds D F m) (realColumns_zero _)
    (G.mix m) _ hτ b j

/-- At transmission one the entire finite stationary matrix is recovered. -/
theorem stationaryThinnedOrdinary_one (m : ℕ) :
    stationaryThinnedOrdinary G D F m 1 = ordinaryContact D F m (G.mix m) := by
  have hc (i : Fin (dimension d m)) : partnerResidual (contactResidual (physicalColumns D F m) i) 1 =
      contactResidual (physicalColumns D F m) i := by
    simpa only [partnerResidual, sub_self, one_mul, zero_add, Real.sqrt_sq_eq_abs] using
      abs_of_nonneg (residual_nonneg (physicalColumns D F m) i)
  simp [stationaryThinnedOrdinary, partnerThinnedContact, hc, ordinaryContact, phasedContact,
    ordinaryVacuumResidual]

/-- The common coherent-return parameters on ordinary source levels, with
basis the adjoint of the physical mixer and survival the squared residual. -/
def stationaryPartnerReturn : PartnerWalk.Return d where
  basis := fun m => (G.mix m)ᴴ
  unitary := by
    intro m
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp (Unitary.star_mem (G.unitary m))
  survival := fun m i => (ordinaryVacuumResidual D F m i) ^ 2
  bounds := by
    intro m i
    obtain ⟨h₀, h₁⟩ := ordinaryResidual_bounds D F m i
    exact ⟨sq_nonneg _, by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) h₀]⟩

theorem stationaryPartnerReturn_entry (m : ℕ) (τ : ℝ) (j k : Fin (dimension d m)) :
    (stationaryPartnerReturn G D F).entry m τ j k =
      contactZeroBlock (fun i => partnerResidual (ordinaryVacuumResidual D F m i) τ) (G.mix m) j k := by
  rw [contactZeroBlock, Matrix.mul_apply]
  simp [PartnerWalk.Return.entry, stationaryPartnerReturn, partnerResidual, Matrix.mul_diagonal]

theorem stationaryThinnedOrdinary_return {m : ℕ} {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1)
    (j k : Fin (dimension d m)) :
    stationaryThinnedOrdinary G D F m τ (.inl j) (.inl k) =
      (stationaryPartnerReturn G D F).entry m τ j k := by
  rw [stationaryPartnerReturn_entry, ← stationaryThinnedOrdinary_vacuum G D F hτ]
  rfl

theorem stationaryOrdinary_return {m : ℕ} (hm : main d m ∨ lowRange d m)
    (j k : Fin (dimension d m)) :
    (stationaryGates G D F).C (m, j.val, 0) (m, k.val, 0) =
      (stationaryPartnerReturn G D F).entry m 1 j k := by
  rw [← stationaryOrdinaryLabel_vacuum D j, ← stationaryOrdinaryLabel_vacuum D k,
    stationaryOrdinary_read G D F hm, ← stationaryThinnedOrdinary_one G D F m]
  exact stationaryThinnedOrdinary_return G D F (by simp) j k

private theorem mixedReciprocalContact_inactive {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (c : ι → ℝ) (A : Matrix κ ι ℂ) (U : Matrix ι ι ℂ) (v : κ → ℂ) (b : κ)
    (hA : ∀ i, A b i = 0) (hv : v b = 1) (k : ι ⊕ κ) :
    mixedReciprocalContact c A U (Matrix.diagonal v) k (.inr b) =
      (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) k (.inr b) := by
  let W : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks U 0 0 (Matrix.diagonal v)
  let R := reciprocalContact c A
  have hR (i : ι ⊕ κ) : R i (.inr b) = (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) i (.inr b) := by
    simp [R, reciprocalContact, Matrix.mul_apply, Matrix.transpose_apply,
      difference, vacuumInclusion, vacuumColumn, stack, hA]
  have hW (i : ι ⊕ κ) : W i (.inr b) = (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) i (.inr b) := by
    rcases i with i | i
    · simp [W]
    · by_cases he : i = b <;> simp [W, Matrix.one_apply, he, hv]
  have hWt (i : ι ⊕ κ) : Wᵀ i (.inr b) = (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) i (.inr b) := by
    rcases i with i | i
    · simp [W]
    · by_cases he : i = b <;>
        simp [W, Matrix.one_apply, he, Ne.symm, hv]
  change (Wᵀ * R * W) k (.inr b) = _
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hRW (i : ι ⊕ κ) : (R * W) i (.inr b) =
      (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) i (.inr b) := by
    rw [Matrix.mul_apply]
    simp only [hW, ← Matrix.mul_apply, Matrix.mul_one, hR]
  simp only [hRW, ← Matrix.mul_apply, Matrix.mul_one, hWt]

private theorem ordinaryColumns_inactive {m : ℕ} (hm : main d m ∨ lowRange d m)
    (b : OrdinaryOutgoing D m)
    (h : ∀ j : Fin (dimension d m), (stationaryGates G D F).C b.val (m, j.val, 0) = 0) :
    ∀ i, physicalColumns D F m b i = 0 := by
  let A := physicalColumns D F m
  have hrow : A b ᵥ* G.mix m = 0 := by
    funext j
    have hj := h j
    change (stationaryGates G D F).C (stationaryOrdinaryLabel D m (.inr b))
      (stationaryOrdinaryLabel D m (.inl j)) = 0 at hj
    rw [stationaryOrdinary_read G D F hm, ordinaryContact,
      phasedContact_nonzero_read _ _ (physicalColumns_rows D F m)] at hj
    exact hj
  have hright : G.mix m * (G.mix m)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (G.unitary m)
  have he : A b = 0 := by
    have he := congrArg (fun r => r ᵥ* (G.mix m)ᴴ) hrow
    rwa [Matrix.vecMul_vecMul, hright, Matrix.vecMul_one, Matrix.zero_vecMul] at he
  exact fun i => congrFun he i

/-- A receiving axis with zero actual read from every vacuum source is fixed
by every transmission in the same ordinary phase decomposition. -/
theorem stationaryThinnedOrdinary_inactive {m : ℕ} (hm : main d m ∨ lowRange d m)
    (b : OrdinaryOutgoing D m)
    (h : ∀ j : Fin (dimension d m), (stationaryGates G D F).C b.val (m, j.val, 0) = 0)
    (τ : ℝ) (k : Fin (dimension d m) ⊕ OrdinaryOutgoing D m) :
    stationaryThinnedOrdinary G D F m τ k (.inr b) =
      (1 : Matrix (Fin (dimension d m) ⊕ OrdinaryOutgoing D m)
        (Fin (dimension d m) ⊕ OrdinaryOutgoing D m) ℂ) k (.inr b) := by
  have hA := ordinaryColumns_inactive G D F hm b h
  let A := physicalColumns D F m
  have hzero (i : Fin (dimension d m)) : ((Real.sqrt τ : ℂ) • realColumns A) b i = 0 := by
    change (Real.sqrt τ : ℂ) * (‖physicalColumns D F m b i‖ : ℂ) = 0
    simp [hA]
  have hphase : rowPhase A b = 1 := by
    change rowPhase (physicalColumns D F m) b = 1
    simp [rowPhase, hA]
  simpa only [stationaryThinnedOrdinary, partnerThinnedContact, A] using
    mixedReciprocalContact_inactive (fun i => partnerResidual (ordinaryVacuumResidual D F m i) τ)
      ((Real.sqrt τ : ℂ) • realColumns A) (G.mix m) (rowPhase A) b hzero hphase k

theorem stationaryOrdinary_inactive {m : ℕ} (hm : main d m ∨ lowRange d m)
    (b : OrdinaryOutgoing D m)
    (h : ∀ j : Fin (dimension d m), (stationaryGates G D F).C b.val (m, j.val, 0) = 0)
    (k : Fin (dimension d m) ⊕ OrdinaryOutgoing D m) :
    ordinaryContact D F m (G.mix m) k (.inr b) =
      (1 : Matrix (Fin (dimension d m) ⊕ OrdinaryOutgoing D m)
        (Fin (dimension d m) ⊕ OrdinaryOutgoing D m) ℂ) k (.inr b) := by
  rw [← stationaryThinnedOrdinary_one G D F m]
  exact stationaryThinnedOrdinary_inactive G D F hm b h 1 k

/-- The fallback outgoing row has a nonzero actual stationary vacuum read. -/
theorem stationaryFallback_outgoing_active {m : ℕ} (hm : 0 < m)
    (ho : ¬ (main d m ∨ lowRange d m)) (hb : ¬ boundary d m) :
    ∃ j : Fin (dimension d m),
      (stationaryGates G D F).C (0, 0, Finsupp.single (monopole, m) 1) (m, j.val, 0) ≠ 0 := by
  obtain ⟨j, hj, h⟩ := table_fallback G D F m hm (fun h => ho (.inl h)) (fun h => ho (.inr h)) hb
  exact ⟨⟨j, hj⟩, h⟩

end QG.Scalar.Microscopic
