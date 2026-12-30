import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingChronologicalRank

/-! Transfer of two directional errors to the installed phase pair. -/

noncomputable section
open Set

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical Canonical.Stations
open QG.Scalar.Laboratory.PilotGrazingSecantExtension QG.Scalar.Laboratory.PilotChordInverse
  QG.Scalar.Laboratory.PilotGrazingChronologicalRank
open ScalarModel.Stations (Record)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {T : PilotPlan w P N L C} {S : History → Tangent}

theorem pilotGrazingPairError (r : Record) {l : Fin 3} (hC : 0 < C)
    (hK : 0 < T.K (leftArm l)) (φ ψ : Param → ℝ) (u v : Param) {μ : ℝ}
    (agrees : EqOn (fun z => (φ z,ψ z)) (phasePair S T r (leftArm l) (rightArm l))
      (domain T l r)) :
    let β := (T.predict (leftArm l) r).val
    let F := phasePair S T r (leftArm l) (rightArm l)
    let K := T.K (leftArm l)
    DifferentiableAt ℝ φ β → DifferentiableAt ℝ ψ β → DifferentiableAt ℝ F β →
    (∀ a : Param, ‖fderiv ℝ φ β a - K * rowApply u a‖ ≤ μ*K*‖a‖) →
    (∀ a : Param, ‖fderiv ℝ ψ β a - K * rowApply v a‖ ≤ μ*K*‖a‖) →
    ∀ a : Param, ‖fderiv ℝ F β a - K • ((rowApply u a,rowApply v a) : Param)‖ ≤ μ*K*‖a‖ := by
  intro β F K hφ hψ hF hLeft hRight a
  have hEq := extension_fderiv_at_prediction (S := S) (T := T) r hC hK agrees
    (hφ.prodMk hψ) hF
  change fderiv ℝ (fun z => (φ z, ψ z)) β = fderiv ℝ F β at hEq
  rw [← hEq, hφ.fderiv_prodMk hψ]
  exact max_le (hLeft a) (hRight a)

end QG.Scalar.Measurements.Stations
