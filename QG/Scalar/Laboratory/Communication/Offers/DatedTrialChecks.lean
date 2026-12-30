import QG.Scalar.Laboratory.Communication.Offers.DatedColumns
import QG.Scalar.Laboratory.Communication.Offers.DatedReadWriter
import QG.Scalar.Laboratory.Communication.Offers.DatedTrialResidual
import QG.Scalar.Laboratory.Communication.Offers.PilotReadVacancy

/-! The dated branch estimates give the original supplementary checks. -/

noncomputable section

open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory.TrialOffer

open ScalarModel ScalarModel.Lab Canonical.Timing

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}
  {ε t a δ : ℝ} {z : Check} {direct : Bool} {ρ : State x.H}
  {J : Unitary x.H x.H} {G : ℝ → Unitary x.H x.H}
  {E : Equipment w (physicalS j) n}

local notation "S" => physicalS j

private theorem checked_of_datedWriter {β : Type} [Fintype β]
    {press : β → (StageIndex n → ℕ) → StageIndex n → ℕ}
    (o : TrialOffer E z direct ρ t press) (install : Program → State x.H)
    (C : Canonical.Timing.Circle E.D S ε (PresetTable.means E install (.inr z))
      (PresetTable.gates E install (.inr z)) (PresetTable.slots E install (.inr z)))
    (hUse : uses C (StageParity.drive E.D S)) (hG : GateDerivative C G)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge E.modes J) (hδ : 0 ≤ δ) (hCard : Fintype.card β ≤ 32)
    (zero : β) (T : β → Iso x.H x.H)
    (hT : ∀ l r, l ≠ r → ∀ u v, ⟪T l u, T r v⟫_ℂ = 0)
    (read : Channel x.H (Register Report)) (ideal : Pull (Register β) (Register Report))
    (inputs : Set (State (Register β)))
    (hRead : ∀ l r b d, (MainRailVacant b ∧ TrialRecordsVacant z b) →
      (MainRailVacant d ∧ TrialRecordsVacant z d) → ∀ u v B,
      ⟪T l (E.D.V b u), read.pull B (T r (E.D.V d v))⟫_ℂ =
        ⟪ket l, ideal B (ket r)⟫_ℂ * ⟪E.D.V b u, E.D.V d v⟫_ℂ)
    (hBranches : DatedBranches E.D j (PresetTable.means E install (.inr z)) J G ρ
      t a δ z.site.accept o.compared.write (freshBranch o.fresh))
    (hWriter : let y := PresetTable.means E install (.inr z)
      let V := x.F.D (datedPilotLabel E.modes y (a / S))
      (∀ i ∉ StageLayout.pilotModes n, y i (a / S) = 0) →
      (∀ ξ, V (trialColumnAt G S t a ξ) = trialColumnAt G S t a (V ξ)) →
      ∀ v ∈ range (E.D.V 0), ∀ l (accept : Bool),
        J (V (trialColumnAt G S t a
          (idealPilotRow z.site.accept (o.compared.write l) l v (if accept then none else some l)))) =
        if accept = z.site.accept then T (if accept then l else zero) (V v) else 0) :
    o.fresh.checked z.site.accept zero read ideal (a - t) δ inputs := by
  obtain ⟨blank, hBlank, hError⟩ := hBranches
  let y := PresetTable.means E install (.inr z)
  let V := x.F.D (datedPilotLabel E.modes y (a / S))
  let σ := Witness.inFrame V blank
  have hσ (m : ℕ) : σ.vec m = V (blank.vec m) := rfl
  have hOff (i : StageIndex n) (hi : i ∉ StageLayout.pilotModes n) : y i (a / S) = 0 :=
    congrFun (PresetTable.means_eq_zero_off_pilots E install (.inr z) hi) _
  have hGate := datedPilot_trialColumnAt_commutes C hUse
    (PresetTable.gates_separated E install (.inr z)) J hJ (StageLayout.pilotModes n)
    (PresetTable.gates_avoid_pilots E install (.inr z)) y t a hOff hG
  obtain ⟨P, _, hP, hFix⟩ := trialReadVacancy_projection E.D z
  have hStock (m : ℕ) : P (σ.vec m) = σ.vec m :=
    hFix y _ hOff (blank.vec m) (hBlank m)
  have hActual (m : ℕ) : o.fresh.supply.stock.vec m = bareColumn ρ j t m := by
    rw [o.stock_eq]
    change x.wait ((t + S) * c.length) (ρ.vec m) = _
    rw [mul_comm]
    rfl
  have hResidual := trialDatedResidual_sqrt_le_of_centreColumnError (n := n)
    o.fresh z.site.accept zero T σ (a - t) hδ hCard (by
      intro l accept
      dsimp only
      have hIdeal := funext fun m => hWriter hOff hGate (blank.vec m) (hBlank m) l accept
      have h := hError l accept
      dsimp only at h hIdeal
      rw [hIdeal] at h
      simpa only [hActual, hσ, V] using h)
  refine freshTrial_checked_of_vacant E.D.toColumns {b | MainRailVacant b ∧ TrialRecordsVacant z b}
    P ?_ o.fresh z.site.accept zero T hT σ hStock read ideal (a - t) δ inputs hRead hResidual
  intro b u
  by_cases hb : MainRailVacant b ∧ TrialRecordsVacant z b
  · simp only [Set.mem_ofPred_eq, hP, ite_eq_left hb]
  · simp only [Set.mem_ofPred_eq, hP, ite_eq_right hb]

/-- For a pressed trial the dated flag estimates give the fresh check
whenever the read has its prescribed entries on the vacant occupations. -/
theorem pressed_checked_of_datedBranches {I : Rails (StageIndex n)}
    (o : TrialOffer E z direct ρ t (pressed I)) (install : Program → State x.H)
    (C : Canonical.Timing.Circle E.D S ε (PresetTable.means E install (.inr z))
      (PresetTable.gates E install (.inr z)) (PresetTable.slots E install (.inr z)))
    (hUse : uses C (StageParity.drive E.D S)) (hG : GateDerivative C G)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge E.modes J) (hδ : 0 ≤ δ) (hI : live I)
    (hRails : ∀ i ∈ StageLayout.pilotModes n, i ∉ range (Function.uncurry I))
    (read : Channel x.H (Register Report)) (ideal : Pull (Register Lab.Letter) (Register Report))
    (inputs : Set (State (Register Lab.Letter)))
    (hRead : let T := trialReadPressed E.D I hI G S t a J
      ∀ l r b d, (MainRailVacant b ∧ TrialRecordsVacant z b) →
        (MainRailVacant d ∧ TrialRecordsVacant z d) → ∀ u v B,
        ⟪T l (E.D.V b u), read.pull B (T r (E.D.V d v))⟫_ℂ =
          ⟪ket l, ideal B (ket r)⟫_ℂ * ⟪E.D.V b u, E.D.V d v⟫_ℂ)
    (hBranches : DatedBranches E.D j (PresetTable.means E install (.inr z)) J G ρ
      t a δ z.site.accept o.compared.write (freshBranch o.fresh)) :
    o.fresh.checked z.site.accept (0, 0) read ideal (a - t) δ inputs := by
  have hCard : Fintype.card Lab.Letter ≤ 32 := by
    norm_num [Lab.Letter, Fintype.card_prod, Fintype.card_fin]
  exact o.checked_of_datedWriter install C hUse hG hJ hδ hCard (0, 0)
    (trialReadPressed E.D I hI G S t a J)
    (fun _ _ hne u v => trialReadPressed_orthogonal E.D I hI G S t a J hne u v)
    read ideal inputs hRead hBranches
    (fun hOff hGate _ hv l accept => datedTrialReadPressed_idealPilotRow E.D I hI hRails
      hJ hOff hGate o.compared.write o.compared.doubles hv z.site.accept accept l)

/-- For a record trial the rejection branch uses the ready record, and
the dated flag estimates give the fresh check for the prescribed read. -/
theorem record_checked_of_datedBranches {R : Writers (StageIndex n)} {last : Bool}
    (o : TrialOffer E z direct ρ t (loadRecord R last)) (install : Program → State x.H)
    (C : Canonical.Timing.Circle E.D S ε (PresetTable.means E install (.inr z))
      (PresetTable.gates E install (.inr z)) (PresetTable.slots E install (.inr z)))
    (hUse : uses C (StageParity.drive E.D S)) (hG : GateDerivative C G)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge E.modes J) (hδ : 0 ≤ δ)
    (hR : Function.Injective (Function.uncurry (R last)))
    (hRecords : ∀ i ∈ StageLayout.pilotModes n, i ∉ recordAddresses R last)
    (read : Channel x.H (Register Report)) (ideal : Pull (Register Lab.Flag) (Register Report))
    (inputs : Set (State (Register Lab.Flag)))
    (hRead : let T := trialReadRecordWriter E.D R last hR G S t a J
      ∀ l r b d, (MainRailVacant b ∧ TrialRecordsVacant z b) →
        (MainRailVacant d ∧ TrialRecordsVacant z d) → ∀ u v B,
        ⟪T l (E.D.V b u), read.pull B (T r (E.D.V d v))⟫_ℂ =
          ⟪ket l, ideal B (ket r)⟫_ℂ * ⟪E.D.V b u, E.D.V d v⟫_ℂ)
    (hBranches : DatedBranches E.D j (PresetTable.means E install (.inr z)) J G ρ
      t a δ z.site.accept o.compared.write (freshBranch o.fresh)) :
    o.fresh.checked z.site.accept none read ideal (a - t) δ inputs := by
  have hCard : Fintype.card Lab.Flag ≤ 32 := by
    norm_num [Lab.Flag, Lab.Letter, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  exact o.checked_of_datedWriter install C hUse hG hJ hδ hCard none
    (trialReadRecordWriter E.D R last hR G S t a J)
    (fun _ _ hne u v => trialReadRecordWriter_orthogonal E.D R last hR G S t a J hne u v)
    read ideal inputs hRead hBranches
    (fun hOff hGate _ hv l accept => datedTrialReadRecord_idealPilotRow E.D R last hR hRecords
      hJ hOff hGate o.compared.write o.compared.doubles hv z.site.accept accept l)

end QG.Scalar.Measurements.Laboratory.TrialOffer
