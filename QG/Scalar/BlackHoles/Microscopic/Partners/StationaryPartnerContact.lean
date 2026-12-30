import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerGateEmbedding

/-! The ordinary, terminal, fallback and ground finite matrices of
the actual stationary partner contact. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace Matrix

namespace QG.Scalar.Microscopic

open private vacuum_valid terminalWord_positive word_ne_zero_of_index
  dimension_zero boundary_pos fallback_valid from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable (P : PartnerPorts.Data x H F d D)
variable (G : StationaryContactData d) (A : Allocation d)

variable (separated : ∀ m (j : Fin (dimension d m)) (a : IdleLaw.Address),
  PartnerWalk.crossing s m a.1 → (stationaryGates G A F).C a (m,j.val,0) ≠ 0 →
    PartnerWalk.disjointLines P a.2.2)

private def ordinaryOutAddress (m : ℕ) : StationaryActiveOutgoing G A F m ↪ IdleLaw.Address :=
  Function.Embedding.inr.trans (stationaryOrdinaryReducedLabel G A F m)

def stationaryPartnerOrdinaryLevel {m : ℕ} (hm : main d m ∨ lowRange d m) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) : PartnerLevelGate P (stationaryGates G A F) m :=
  partnerGateOfAddress P (ordinaryOutAddress G A m) (fun j => j.val.property.1)
    (fun j hc =>
      let ⟨k,hk⟩ := stationaryActiveOutgoing_read G A F j
      separated m k _ hc hk)
    (stationaryThinnedOrdinaryReduced G A F m τ)
    (stationaryThinnedOrdinaryReduced_unitary G A F hm hτ).1
    (stationaryThinnedOrdinaryReduced_unitary G A F hm hτ).2
    (fun j => j.val.property.2.1)
    (stationaryActiveOutgoing_read G A F)

private def terminalOutAddress {m : ℕ} (hb : boundary d m) :
    Fin (dimension d m) ↪ IdleLaw.Address :=
  Function.Embedding.inr.trans (stationaryTerminalLabel G hb)

def stationaryPartnerTerminalLevel {m : ℕ} (hb : boundary d m) :
    PartnerLevelGate P (stationaryGates G A F) m := by
  let e := terminalOutAddress G hb
  let t (i : Fin (dimension d m)) := allTrigger F m (stationaryTerminalWords G hb i).val s
  have hv (i : Fin (dimension d m)) : acceptable d m (e i) := by
    change acceptable d m (0,0,(stationaryTerminalWords G hb i).val)
    exact ⟨by simpa using (stationaryTerminalWords G hb i).property.1,
      by simp [dimension_zero], terminalWord_positive d (stationaryTerminalWords G hb i).property⟩
  have hu := terminalContact_unitary t (stationaryTerminal_trigger G F hb)
  exact partnerGateOfAddress P e hv
    (fun i hc => separated m i _ hc (stationaryTerminal_outgoing_active G A F hb i))
    (terminalContact t) hu.1 hu.2
    (fun i => word_ne_zero_of_index (boundary_pos G hb) (stationaryTerminalWords G hb i).property.1)
    (fun i => ⟨i, stationaryTerminal_outgoing_active G A F hb i⟩)

private def fallbackOutAddress {m : ℕ} (hm : 0 < m) : Unit ↪ IdleLaw.Address :=
  Function.Embedding.inr.trans (stationaryFallbackLabel (d := d) hm)

def stationaryPartnerFallbackLevel {m : ℕ} (hm : 0 < m)
    (ho : ¬ (main d m ∨ lowRange d m)) (hb : ¬ boundary d m) :
    PartnerLevelGate P (stationaryGates G A F) m := by
  let e := fallbackOutAddress (d := d) hm
  have hn (i : Unit) : (e i).2.2 ≠ 0 :=
    word_ne_zero_of_index hm (by simp [e, fallbackOutAddress, index])
  have ha (i : Unit) : ∃ k : Fin (dimension d m),
      (stationaryGates G A F).C (e i) (m,k.val,0) ≠ 0 := by
    cases i
    exact stationaryFallback_outgoing_active G A F hm ho hb
  exact partnerGateOfAddress P e (fun _ => fallback_valid d hm)
    (fun i hc => let ⟨k,hk⟩ := ha i; separated m k _ hc hk)
    (stationaryFallbackContact G F m) (stationaryFallback_unitary G F hm).1
    (stationaryFallback_unitary G F hm).2 hn ha

/-- The ground has one ordinary body row, the absent partner, and no
outgoing axis. -/
def stationaryPartnerGroundLevel : PartnerLevelGate P (stationaryGates G A F) 0 where
  Out := Fin 0
  finite := inferInstance
  output := ⟨Fin.elim0, fun i _ _ => i.elim0⟩
  nonempty i := i.elim0
  active i := i.elim0
  gate := 1
  unitary := by
    classical
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_one, Matrix.one_mul]
  symmetric := Matrix.transpose_one

/-- The only change from comparison to physical contact is the
ordinary matrix's common transmission at each charged level. -/
def stationaryPartnerLevels (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1) (m : ℕ) :
    PartnerLevelGate P (stationaryGates G A F) m :=
  if ho : main d m ∨ lowRange d m then stationaryPartnerOrdinaryLevel P G A separated ho (hτ m)
  else if hb : boundary d m then stationaryPartnerTerminalLevel P G A separated hb
  else if hm : 0 < m then stationaryPartnerFallbackLevel P G A separated hm ho hb
  else (Nat.eq_zero_of_not_pos hm).symm ▸ stationaryPartnerGroundLevel P G A

theorem stationaryPartnerLevels_ordinary (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1)
    {m : ℕ} (hm : main d m ∨ lowRange d m) :
    stationaryPartnerLevels P G A separated τ hτ m =
      stationaryPartnerOrdinaryLevel P G A separated hm (hτ m) := by
  rw [stationaryPartnerLevels, dite_eq_left hm]

theorem partnerCrosses_ordinary (hbottom : d.C * Real.sqrt (length₂ s) ≤ threshold s)
    (htop : (10/9 : ℝ) * threshold s ≤ 2 * s.2.1) {m : ℕ} (hm : PartnerPorts.crosses s m) :
    main d m ∨ lowRange d m := by
  by_cases h : d.x₀ * s.2.1 ≤ IdleLaw.mass s m
  · exact Or.inl ⟨h,hm.2.trans htop⟩
  · exact Or.inr ⟨hbottom.trans_lt hm.1, lt_of_not_ge h⟩

theorem stationaryPartnerOrdinaryLevel_vacuum {m : ℕ} (hm : main d m ∨ lowRange d m) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) (i j : PartnerLevelRows d D m) :
    (stationaryPartnerOrdinaryLevel P G A separated hm hτ).gate (.inl i) (.inl j) =
      if i.2 = j.2 then (stationaryPartnerReturn G A F).entry m τ i.1 j.1 else 0 := by
  change stationaryLabeledContact _ (stationaryThinnedOrdinaryReduced G A F m τ)
    (.inl i.1,i.2) (.inl j.1,j.2) = _
  rw [stationaryLabeledContact_read, stationaryThinnedOrdinaryReduced_vacuum G A F hτ]

end QG.Scalar.Microscopic
