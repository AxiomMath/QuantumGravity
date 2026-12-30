import QG.Scalar.Laboratory.Communication.Offers.TrialOffers

/-! The supplementary shot table, using the same fresh offers and trial
grids as the local calibration tests. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.Equipment

open ScalarModel ScalarModel.Lab Canonical.Timing

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}
variable (E : Equipment w (physicalS j) n) (install : Program → State x.H)

local notation "T" => E.apparatus install
local notation "S" => physicalS j

/-- The start is the original trial stock. Each field pullback comes from
the exact waited-stock offer selected by the port and entrance. -/
def trialShots (ρ : Check → State x.H) (z : Check) (direct : Bool) (t : ℝ) : TrialShot x :=
  let stop := z.whenRead S n .second + window S n
  match z.port with
  | .standby => trialShot (E.standbyOffer install z direct (ρ z) t).fresh Lab.allowed (ρ z) t stop
  | .paired => trialShot (E.pairedOffer install z direct (ρ z) t).fresh Lab.allowed (ρ z) t stop
  | .memory last => trialShot (E.memoryOffer install z last (ρ z) t).fresh Lab.allowed (ρ z) t stop
  | .record last => trialShot (E.recordOffer install z last (ρ z) t).fresh Set.univ (ρ z) t stop

theorem trialShots_standby (ρ : Check → State x.H) (z : Check) (hz : z.port = .standby)
    (direct : Bool) (t : ℝ) :
    E.trialShots install ρ z direct t =
      trialShot (E.standbyOffer install z direct (ρ z) t).fresh Lab.allowed (ρ z) t
        (z.whenRead S n .second + window S n) := by
  simp only [trialShots, hz]

theorem trialShots_paired (ρ : Check → State x.H) (z : Check) (hz : z.port = .paired)
    (direct : Bool) (t : ℝ) :
    E.trialShots install ρ z direct t =
      trialShot (E.pairedOffer install z direct (ρ z) t).fresh Lab.allowed (ρ z) t
        (z.whenRead S n .second + window S n) := by
  simp only [trialShots, hz]

theorem trialShots_memory (ρ : Check → State x.H) (z : Check) (last : Bool)
    (hz : z.port = .memory last) (direct : Bool) (t : ℝ) :
    E.trialShots install ρ z direct t =
      trialShot (E.memoryOffer install z last (ρ z) t).fresh Lab.allowed (ρ z) t
        (z.whenRead S n .second + window S n) := by
  simp only [trialShots, hz]

theorem trialShots_record (ρ : Check → State x.H) (z : Check) (last : Bool)
    (hz : z.port = .record last) (direct : Bool) (t : ℝ) :
    E.trialShots install ρ z direct t =
      trialShot (E.recordOffer install z last (ρ z) t).fresh Set.univ (ρ z) t
        (z.whenRead S n .second + window S n) := by
  simp only [trialShots, hz]

private theorem trialSlots_disjoint_working (z : Check) (direct : Bool) (h : z.alternative direct) :
    Disjoint ((E.trialGrid z).slots direct)
      (places (wiring T S n) z.site n ∪
        (if z.port = .paired then range (Function.uncurry (StageLayout.side (z.site.trial == .sender)))
          else ∅)) :=
  ((E.trial_geometry install z).2.2.2 direct h).2.1

theorem standbyOffer_disjoint (z : Check) (hz : z.port = .standby) (direct : Bool) :
    Disjoint ((E.trialGrid z).slots direct)
      (range (Function.uncurry ((T).station (if direct then 1 else 0)))) := by
  have hAlt : z.alternative direct := by simp [Check.alternative, hz]
  have hStation : (if direct then 1 else 0) ≤ n := by
    cases direct
    · exact Nat.zero_le n
    · exact E.positive
  apply (trialSlots_disjoint_working E install z direct hAlt).mono_right
  intro i hi
  have hChain : i ∈ ⋃ k ≤ n, range (Function.uncurry ((wiring T S n).chain k)) :=
    mem_iUnion.mpr ⟨if direct then 1 else 0, mem_iUnion.mpr ⟨hStation, hi⟩⟩
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hChain))))

private theorem portAddresses_subset_places (z : Check) (k : Use) :
    range (Function.uncurry ((T).rails z.site k)) ⊆ places (wiring T S n) z.site n :=
  fun _ hi => Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hi⟩))

theorem pairedOffer_disjoint (z : Check) (hz : z.port = .paired) (direct : Bool) :
    Disjoint ((E.trialGrid z).slots direct)
      (range (Function.uncurry
        (if direct then (T).rails z.site .entry else StageLayout.side (z.site.trial == .sender)))) := by
  have hAlt : z.alternative direct := by simp [Check.alternative, hz]
  apply (trialSlots_disjoint_working E install z direct hAlt).mono_right
  cases direct
  · intro i hi
    apply Or.inr
    rw [hz, ite_eq_left rfl]
    exact hi
  · exact fun _ hi => Or.inl (portAddresses_subset_places E install z .entry hi)

theorem memoryOffer_disjoint (z : Check) (last : Bool) (hz : z.port = .memory last) :
    Disjoint ((E.trialGrid z).slots true)
      (range (Function.uncurry ((T).rails z.site (if last then .second else .first)))) := by
  have hAlt : z.alternative true := by simp [Check.alternative, hz]
  exact (trialSlots_disjoint_working E install z true hAlt).mono_right
    (fun _ hi => Or.inl (portAddresses_subset_places E install z (if last then .second else .first) hi))

theorem recordOffer_disjoint (z : Check) (last : Bool) (hz : z.port = .record last) :
    Disjoint ((E.trialGrid z).slots true) (recordAddresses ((T).write z.site) last) := by
  have hAlt : z.alternative true := by simp [Check.alternative, hz]
  apply (trialSlots_disjoint_working E install z true hAlt).mono_right
  rintro i ⟨⟨b, k⟩, rfl⟩
  exact Or.inl (Or.inr ⟨(last, b, k), rfl⟩)

end QG.Scalar.Measurements.Laboratory.Equipment
