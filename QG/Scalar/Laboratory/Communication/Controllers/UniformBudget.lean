import QG.Scalar.Laboratory.Communication.Controllers.JointPriceWait
import QG.Scalar.Laboratory.Communication.Controllers.UniformTransfer
import QG.Scalar.Laboratory.Communication.Controllers.UniformReady
import QG.Scalar.Laboratory.Communication.Controllers.ScoredCalendar
import QG.Scalar.Laboratory.Communication.Offers.RunBounds

/-! Fix every graph loss and scalar price used by a stage. A continuation
will satisfy the two directional bounds eventually in the stage index.
The dyad threshold at this stage is independent of the continuation. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {c : Constants} {k : ℕ}

/-- Both prices refer to the actual registered spectral map. -/
def Registration.priced (r : Registration c) (P Q : JointPrice) : Prop :=
  P.Controls c (r.x.J.trans r.x.energyMap) ∧ Q.Controls c (r.x.J.trans r.x.energyMap).symm

/-- Stage readiness, tested before placement and the two signed waits. -/
def StageDesign.Eligible (A : StageDesign (baseField c) k) (b : Budget k)
    (P Q : JointPrice) (j : ℕ) : Prop :=
  ‖carry (A.E.B.scaling (physicalS j)) A.K.d‖ ≤ physicalS j ∧
    ∀ r : Registration c, r.priced P Q →
      ∀ {m : ℕ}, m ≤ graphOrder k → ChargeResidualBound r.x m ((k : ℝ) + 1) →
        (r.design A).K.Ready (r.design A).encoding r.field r.assigned b j ∧
        (r.design A).Transferable b j (transferCost (linkCount k))

theorem StageDesign.uniform_budget (A : StageDesign (baseField c) k)
    (hS : A.E.B = completedSectors) (P Q : JointPrice) :
    ∃ b : Budget k, ∀ᶠ j in atTop, A.Eligible b P Q j := by
  let R := P.trans Q
  let m₀ := 2 * graphOrder k
  let p := R.input m₀
  let m₁ := openingDepth (linkCount k) (meterDepth (StageIndex (linkCount k))) p
  let l := R.input m₁
  obtain ⟨ξ, hξ, hTransfer⟩ := A.uniform_transferable (B := 10000 * pilotTail k)
    (mul_pos (by norm_num) (pilotTail_pos k))
  obtain ⟨ζ, hζ, hReady⟩ := A.uniform_ready hS ((k : ℝ) + 1) p l
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨b, hb⟩ := exists_budget_below k (lt_min hξ hζ)
  obtain ⟨radius, bound, hRun⟩ := hReady b (hb.trans (min_le_right _ _))
  let paid := { b with radius := radius, dimension := bound }
  have hEnough (m : ℕ) : ∀ᶠ j : ℕ in atTop, (R.price m)^2 ≤ (j : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  refine ⟨paid, ?_⟩
  filter_upwards [A.K.eventually_scaledDrive_norm, hTransfer paid (hb.trans (min_le_left _ _)),
    hRun, hEnough m₀, hEnough m₁] with j hDrive hTest hTables h₀ h₁
  refine ⟨hDrive, ?_⟩
  intro r hPrice m hm hResidual
  have hWait : WaitBound r.x A.E.B j m₀ p := by
    rw [hS]
    exact r.pricedWait hPrice.1 hPrice.2 m₀ h₀
  have hOpen : WaitBound r.x A.E.B j m₁ l := by
    rw [hS]
    exact r.pricedWait hPrice.1 hPrice.2 m₁ h₁
  exact ⟨hTables r hWait hOpen hm hResidual, hTest r⟩

end QG.Scalar.Measurements.Laboratory
