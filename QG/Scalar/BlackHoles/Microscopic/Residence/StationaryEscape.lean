import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitZeroBlock
import Mathlib.Analysis.SpecificLimits.Normed

/-! Vacuum blocks of the canonical contact on all charge levels. -/

noncomputable section

open Filter Matrix QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical BigOperators Topology ComplexConjugate Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

set_option maxHeartbeats 900000

open private vacuum vacuum_valid attachVacuum BlockAt ordinaryBlock terminalWord_positive
  dimension_pos terminalBlock terminalLabel word_ne_zero_of_index fallbackWord
  fallbackCols fallbackBlock chosenBlock tableBlocks
  ordinary_pos boundary_pos boundary_not_low finalWords finalWords_trigger fallbackLabel BlockAt.I BlockAt.label BlockAt.gate from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
open private contactResidual columnMass from QG.Scalar.BlackHoles.Microscopic.Residence.ContactPhases
open private physicalColumns physicalColumns_mass from QG.Scalar.BlackHoles.Microscopic.Residence.OrdinaryContact
open private terminalTransmit monopoleGamma_mem from QG.Scalar.BlackHoles.Microscopic.Partners.TerminalContact

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- Vacuum incidence and vacuum output at the same charge on the
literal `Gates.C` matrix. -/
def stationaryVacuum (g : Gates F d) (m : ℕ) : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ :=
  fun i j => g.C (vacuum d m i) (vacuum d m j)

private theorem stationaryVacuum_apply (G : StationaryContactData d) (D : Allocation d) (m : ℕ)
    {κ : Type} (e : κ ↪ Address) (he : ∀ k, (e k).2.2 ≠ 0) (A : BlockAt d m)
    (hA : chosenBlock G D F m = A) (i j : Fin (dimension d m))
    (entry : Fin (dimension d m) ⊕ κ → BlockAt.I A)
    (hl : ∀ k, BlockAt.label A (entry k) = attachVacuum d e he k) :
    stationaryVacuum (stationaryGates G D F) m i j = BlockAt.gate A (entry (.inl i)) (entry (.inl j)) := by
  change (tableBlocks G D F).C (vacuum d m i) (vacuum d m j) = _
  rw [GateBlocks.C_at_charge _ (vacuum_valid d m i) (vacuum_valid d m j)]
  change extendContact (BlockAt.label (chosenBlock G D F m)) (BlockAt.gate (chosenBlock G D F m)) _ _ = _
  rw [hA, ← show BlockAt.label A (entry (.inl i)) = vacuum d m i from hl (.inl i),
    ← show BlockAt.label A (entry (.inl j)) = vacuum d m j from hl (.inl j),
    extendContact_active]

private theorem residual_nonneg {ι κ : Type*} [Fintype κ]
    (A : Matrix κ ι ℂ) (i : ι) : 0 ≤ contactResidual A i :=
  Real.sqrt_nonneg _

private theorem residual_le_one {ι κ : Type*} [Fintype κ]
    (A : Matrix κ ι ℂ) (i : ι) : contactResidual A i ≤ 1 := by
  rw [contactResidual, Real.sqrt_le_iff]
  have h : 0 ≤ columnMass A i := Finset.sum_nonneg (fun k _ => sq_nonneg ‖A k i‖)
  exact ⟨zero_le_one, by linarith⟩

private theorem residual_lt_one {ι κ : Type*} [Fintype κ]
    (A : Matrix κ ι ℂ) {i : ι} {k : κ} (h : A k i ≠ 0) : contactResidual A i < 1 := by
  have hp : 0 < columnMass A i := (sq_pos_of_pos (norm_pos_iff.mpr h)).trans_le
    (Finset.single_le_sum (f := fun k => ‖A k i‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k))
  change Real.sqrt (1 - columnMass A i) < 1
  apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr
  nlinarith

/-- The loss coordinate in the identity-basis part of the reciprocal
ordinary contact, before the common physical right mixer. -/
def ordinaryVacuumResidual (D : Allocation d) (F : Barrier) (m : ℕ) : Fin (dimension d m) → ℝ :=
  contactResidual (physicalColumns D F m)

/-- A retained nonempty ordinary word gives a strict loss axis in the
exact canonical unmixed contact, if its all-transmitted amplitude is nonzero. -/
theorem ordinary_vacuum_loss_axis (D : Allocation d) {m k : ℕ} {ν : IdleLaw.Word}
    (hν : reaches D m ν k) (hne : ν ≠ 0) (ht : emitted s F m ν ν ≠ 0) :
    ∃ i : Fin (dimension d m), ordinaryVacuumResidual D F m i < 1 := by
  let i : Fin (dimension d m) := ⟨_, D.range _ _ _ _ hν.1⟩
  let b : OrdinaryOutgoing D m :=
    ⟨contactAddress D m k ν ν, contactAddress_acceptable D hν.1 le_rfl, hne, hν.1.1⟩
  refine ⟨i, residual_lt_one _ (k := b) ?_⟩
  change IdleLaw.amplitude D F m _ _ ≠ 0
  rw [amplitude_contactAddress D F hν le_rfl]
  exact ht

/-- A retained one-particle monopole establishes the radiating axis via
the lower bound on transmission at its actual barrier frequency. -/
theorem ordinary_monopole_loss_axis (D : Allocation d) {m j : ℕ}
    (hs : 0 < spacing s) (hm : 0 < m) (hj : (monopole, j) ∈ D.I m)
    (hdebit : 10 * j ≤ m) (hres : 0 < residual d (D.I m) (m - j)) :
    ∃ i : Fin (dimension d m), ordinaryVacuumResidual D F m i < 1 := by
  let ν : IdleLaw.Word := Finsupp.single (monopole, j) 1
  have hpart : part ν (D.I m) := by
    simpa [IdleLaw.part, ν, Finsupp.support_single] using hj
  have hind : index ν = j := by simp [index, ν]
  have hv : reaches D m ν 0 := by
    refine ⟨⟨hpart, by rw [hind]; omega, ?_⟩, ?_⟩
    · simpa [hind] using hres
    · simpa [hind] using hdebit
  have hne : ν ≠ 0 := by simp [ν]
  apply ordinary_vacuum_loss_axis D hv hne
  rw [emitted, ite_eq_left le_rfl]
  have hz : 0 < IdleLaw.mass s m * IdleLaw.mass s j :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hm) hs)
      (mul_pos (Nat.cast_pos.mpr ((D.bands m (monopole, j)).mp hj).1) hs)
  have hp : 0 < Γ F .scalar 0 (IdleLaw.mass s m * IdleLaw.mass s j) :=
    (div_pos (by positivity) (by positivity)).trans_le (QG.Scalar.Barriers.gamma_monopole_static F hz)
  have hn : trans F monopole (IdleLaw.mass s m * IdleLaw.mass s j) ≠ 0 := by
    intro he
    change 0 < ‖trans F monopole (IdleLaw.mass s m * IdleLaw.mass s j)‖ ^ 2 at hp
    simp [he] at hp
  simpa [ν, Finsupp.prod_single_index, scattering] using hn

private theorem ordinary_vacuum_eq (G : StationaryContactData d) (D : Allocation d) {m : ℕ}
    (hm : main d m ∨ lowRange d m) :
    stationaryVacuum (stationaryGates G D F) m =
      contactZeroBlock (contactResidual (physicalColumns D F m)) (G.mix m) := by
  let T := ordinaryBlock d D F m (G.mix m) (G.unitary m) G.spacing_pos (ordinary_pos G hm)
  have hT : chosenBlock G D F m = T := by simp [chosenBlock, hm, T]
  ext i j
  have hentry := stationaryVacuum_apply G D m ⟨Subtype.val, Subtype.val_injective⟩
    (fun (b : OrdinaryOutgoing D m) => b.property.2.1) T hT i j id (fun _ => rfl)
  change stationaryVacuum (stationaryGates G D F) m i j =
    (ordinaryContact D F m (G.mix m)).toBlocks₁₁ i j at hentry
  rw [hentry, ordinaryContact, phasedContact_zero_read]
  rfl

/-- The ordinary charge block drains in operator norm with the
same mixer selected for the physical read tests. -/
theorem ordinary_vacuum_power_decay (G : StationaryContactData d) (D : Allocation d)
    {m : ℕ} (hm : main d m ∨ lowRange d m) {i : Fin (dimension d m)}
    (hl : ordinaryVacuumResidual D F m i < 1)
    (ho : observesEigenvectors (G.mix m * (G.mix m)ᵀ) i) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop,
      ‖stationaryVacuum (stationaryGates G D F) m ^ n‖ ≤ r ^ n := by
  rw [ordinary_vacuum_eq G D hm]
  exact contactZeroBlock_power_decay (contactResidual (physicalColumns D F m)) (G.mix m)
    (G.unitary m) (residual_nonneg _) (residual_le_one _) hl ho

/-- The all-transmitted probability of any canonical terminal word is
strictly positive. Every support bin has positive frequency. -/
theorem terminal_trigger_pos (G : StationaryContactData d) {m : ℕ}
    (hm : 0 < m) {ν : IdleLaw.Word} (hν : terminal d m ν) : 0 < allTrigger F m ν s := by
  unfold allTrigger Finsupp.prod
  refine Finset.prod_pos fun b hb => pow_pos ?_ _
  have hz : 0 < IdleLaw.mass s m * IdleLaw.mass s b.2 :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hm) G.spacing_pos)
      (mul_pos (Nat.cast_pos.mpr (terminalWord_positive d hν b hb)) G.spacing_pos)
  obtain ⟨f, hf, _⟩ := F.solutions b.1.type b.1.degree b.1.high _ hz
  have ha : f.A ≠ 0 := by
    intro he
    have hflux := f.flux
    simp [he] at hflux
    linarith [sq_nonneg ‖f.B‖]
  change 0 < ‖(F.A b.1.type b.1.degree _)⁻¹‖ ^ 2
  rw [hf]
  exact sq_pos_of_pos (norm_pos_iff.mpr (inv_ne_zero ha))

private theorem terminal_vacuum_eq (G : StationaryContactData d) (D : Allocation d) {m : ℕ}
    (hb : boundary d m) :
    stationaryVacuum (stationaryGates G D F) m =
      diagonal (fun i => (Real.sqrt (1 - allTrigger F m (finalWords G hb i).val s) : ℂ)) := by
  let t (i : Fin (dimension d m)) := allTrigger F m (finalWords G hb i).val s
  let T := terminalBlock d F (boundary_pos G hb) (finalWords G hb) (finalWords_trigger G F hb)
  have hT : chosenBlock G D F m = T := by
    simp [chosenBlock, G.terminal_separate m hb, boundary_not_low hb, hb, T]
  ext i j
  have hentry := stationaryVacuum_apply G D m (terminalLabel d (finalWords G hb))
    (fun i => word_ne_zero_of_index (boundary_pos G hb) (finalWords G hb i).property.1)
    T hT i j id (fun _ => rfl)
  change stationaryVacuum (stationaryGates G D F) m i j =
    (terminalContact t).toBlocks₁₁ i j at hentry
  have hr (k) : contactResidual (terminalTransmit t) k = Real.sqrt (1 - t k) := by
    have hs : columnMass (terminalTransmit t) k = t k := by
      unfold columnMass
      rw [Finset.sum_eq_single k, terminalTransmit, diagonal_apply_eq, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (finalWords_trigger G F hb k).1]
      · intro l _ hl
        simp [terminalTransmit, diagonal_apply_ne _ hl]
      · simp
    rw [contactResidual, hs]
  rw [hentry, terminalContact, phasedContact_zero_read, transpose_one, one_mul, mul_one]
  simp only [hr, t]

/-- Every terminal charge level drains by its actual diagonal
all-trigger contact, independently of the supplied mixer. -/
theorem terminal_vacuum_power_decay (G : StationaryContactData d) (D : Allocation d)
    {m : ℕ} (hb : boundary d m) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop,
      ‖stationaryVacuum (stationaryGates G D F) m ^ n‖ ≤ r ^ n := by
  let : Nonempty (Fin (dimension d m)) := ⟨⟨0, dimension_pos d m⟩⟩
  rw [terminal_vacuum_eq G D hb]
  apply visitMatrix_power_decay
  intro z hz
  rw [spectrum_diagonal] at hz
  obtain ⟨i, rfl⟩ := hz
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr
  have h : 0 < allTrigger F m (finalWords G hb i).val s :=
    terminal_trigger_pos G (boundary_pos G hb) (finalWords G hb i).property
  linarith

private theorem fallback_vacuum_eq (G : StationaryContactData d) (D : Allocation d) {m : ℕ}
    (hm : 0 < m) (ho : ¬ (main d m ∨ lowRange d m)) (hb : ¬ boundary d m) :
    stationaryVacuum (stationaryGates G D F) m =
      contactZeroBlock (contactResidual (fallbackCols d F m)) (G.mix m) := by
  let T := fallbackBlock d F hm G.spacing_pos (G.mix m) (G.unitary m)
  have hT : chosenBlock G D F m = T := by simp [chosenBlock, ho, hb, hm, T]
  ext i j
  have hentry := stationaryVacuum_apply G D m (fallbackLabel m)
    (fun _ => word_ne_zero_of_index hm (by simp [fallbackLabel, fallbackWord, index]))
    T hT i j id (fun _ => rfl)
  change stationaryVacuum (stationaryGates G D F) m i j =
    (phasedContact (fallbackCols d F m) (G.mix m)).toBlocks₁₁ i j at hentry
  rw [hentry, phasedContact_zero_read]
  rfl

/-- Even outside the finite tested menu, the canonical positive level
uses its supplied mixer and has a strict loss on the first axis. -/
theorem fallback_vacuum_power_decay (G : StationaryContactData d) (D : Allocation d) {m : ℕ}
    (hm : 0 < m) (ho : ¬ (main d m ∨ lowRange d m)) (hb : ¬ boundary d m)
    (hobs : observesEigenvectors (G.mix m * (G.mix m)ᵀ) ⟨0, dimension_pos d m⟩) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop,
      ‖stationaryVacuum (stationaryGates G D F) m ^ n‖ ≤ r ^ n := by
  let A := fallbackCols d F m
  let i : Fin (dimension d m) := ⟨0, dimension_pos d m⟩
  rw [fallback_vacuum_eq G D hm ho hb]
  apply contactZeroBlock_power_decay _ _ (G.unitary m) (residual_nonneg _) (residual_le_one _)
    (a := i) _ hobs
  have hz : 0 < IdleLaw.mass s m * IdleLaw.mass s m :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hm) G.spacing_pos) (mul_pos (Nat.cast_pos.mpr hm) G.spacing_pos)
  have h : 0 < Γ F .scalar 0 (IdleLaw.mass s m * IdleLaw.mass s m) :=
    (div_pos (by positivity) (by positivity)).trans_le (QG.Scalar.Barriers.gamma_monopole_static F hz)
  apply residual_lt_one A (k := ())
  change (if i.val = 0 then (Real.sqrt (Γ F .scalar 0 (IdleLaw.mass s m * IdleLaw.mass s m)) : ℂ)
    else 0) ≠ 0
  rw [ite_eq_left rfl]
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne'

end QG.Scalar.Microscopic
