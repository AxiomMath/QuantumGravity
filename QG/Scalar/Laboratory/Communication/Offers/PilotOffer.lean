import QG.Scalar.Laboratory.Communication.Offers.PilotAddresses
import QG.Scalar.Laboratory.Communication.Offers.PilotDecision

/-! The ideal rows at a dated pilot displacement on the all-zero ordinary column. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
  {n : ℕ} {A : OscFrame w (StageIndex n)}

/-- The ideal offer flags preserve pilot vacancy and approximate the actual
ordinary rows after the dated displacement of an all-zero input. -/
structure PilotOffer (D : Ordinary A) (y : Means (StageIndex n)) (S t : ℝ)
    (enabled : Bool) {β : Type} (write : β → Iso x.H x.H)
    (Q : β → Option β → Op x.H) : Prop where
  vacant : ∀ (l : β) (f : Option β) (v : x.H.E), v ∈ Set.range (D.V 0) →
    let z := idealPilotRow enabled (write l) l v f
    ∀ i ∈ StageLayout.pilotModes n, z ∈ zeroOccupation D.toColumns i
  error : ∀ (l : β) (f : Option β) (v : x.H.E), v ∈ Set.range (D.V 0) →
    let z := idealPilotRow enabled (write l) l v f
    let U := x.F.D (datedPilotLabel A y (t / S))
    ‖Q l f (U v) - U z‖ ≤ Real.sqrt (90 / (n : ℝ) ^ 28) * ‖v‖

private theorem PilotOffer.of_writer (D : Ordinary A) (y : Means (StageIndex n))
    (S t : ℝ) (enabled : Bool) {β : Type} (write : β → Iso x.H x.H)
    (Q : β → Option β → Op x.H)
    (F : β → StageIndex n → ℕ)
    (hWrite : ∀ l u, write l (D.V 0 u) = D.V (F l) u)
    (hFixed : ∀ l i, i ∈ StageLayout.pilotModes n → F l i = 0)
    (hCommute : ∀ l, Commute (write l).toContinuousLinearMap
      (unitaryOp (x.F.D (datedPilotLabel A y (t / S)))))
    (hRow : ∀ (l : β) (f : Option β) (v : x.H.E), v ∈ Set.range (D.V 0) →
      let U := x.F.D (datedPilotLabel A y (t / S))
      ‖Q l f (U v) - idealPilotRow enabled (write l) l (U v) f‖ ≤
        Real.sqrt (90 / (n : ℝ) ^ 28) * ‖v‖) :
    PilotOffer D y S t enabled write Q := by
  constructor
  · rintro l f v ⟨u, rfl⟩
    dsimp only
    intro i hi
    have hInput : D.V 0 u ∈ zeroOccupation D.toColumns i :=
      column_mem_zeroOccupation D.toColumns (a := 0) rfl u
    have hWritten : write l (D.V 0 u) ∈ zeroOccupation D.toColumns i := by
      rw [hWrite]
      exact column_mem_zeroOccupation D.toColumns (hFixed l i hi) u
    cases f with
    | none => cases enabled <;> simp [idealPilotRow, hWritten]
    | some k => by_cases h : k = l <;> cases enabled <;> simp [idealPilotRow, h, hInput]
  · intro l f v hv
    let U := x.F.D (datedPilotLabel A y (t / S))
    have hW : write l (U v) = U (write l v) :=
      DFunLike.congr_fun (hCommute l).eq v
    have hIdeal : idealPilotRow enabled (write l) l (U v) f =
        U (idealPilotRow enabled (write l) l v f) := by
      cases f with
      | none => cases enabled <;> simp [idealPilotRow, hW]
      | some k => by_cases h : k = l <;> cases enabled <;> simp [idealPilotRow, h]
    change ‖Q l f (U v) - U (idealPilotRow enabled (write l) l v f)‖ ≤ _
    rw [← hIdeal]
    exact hRow l f v hv

end QG.Scalar.Measurements.Laboratory
