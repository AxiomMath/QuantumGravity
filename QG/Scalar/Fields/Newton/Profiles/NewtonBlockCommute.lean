import QG.Scalar.Fields.Newton.Profiles.NewtonBlockAction

/-! An applied commutator bound for the rounded coarse trial projection. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering QG.Spectral
open private projected_block_action from QG.Scalar.Fields.Newton.Profiles.NewtonBlockAction

set_option autoImplicit false

/-- A rounded projection supported below `2 * b` preserves the full trial
domain and its applied commutator is controlled by the rounding and square
errors. -/
theorem newton_block_commute {c : Constants} (x : Realized c)
    {C : ℕ → Op x.H} {a ζ : ℝ} (D : TrialShellBounds x.F.energy C a ζ)
    {b : ℝ} (hb : 0 < b) (s : ℝ) (P R : Op x.H) {ε : ℝ} :
    let B := D.compression (32 * b)
    let T := coarseTrialEnergy x b B s
    Commute T P → Canonical.CellFrame.IsProjection R →
      x.F.energy.P (Iic (2 * b)) * R = R → ‖R - P‖ ≤ ε →
      ‖T‖ ≤ 33 * b → ‖(s : ℂ) • (B * B)‖ ≤ Real.exp (-b) →
      ∀ {v w : x.H.E}, Graph D.operator v w →
        ∃ z, Graph D.operator (R v) z ∧
          ‖z - R w‖ ≤ (66 * b * ε + 2 * Real.exp (-b)) * ‖v‖ := by
  intro B T hTP hR hcut hε hT hs v w hv
  let A := coarseFreeEnergy x b + B
  let K := (s : ℂ) • (B * B)
  have hRw : R w = R (A v) := projected_block_action x D hb R hR.1 hcut hv
  have hTdef : T = A + K := rfl
  have hcomm : A * R - R * A =
      (T * (R - P) - (R - P) * T) - (K * R - R * K) := by
    calc
      _ = (T * R - R * T) - (K * R - R * K) := by rw [hTdef]; noncomm_ring
      _ = _ := by
        rw [mul_sub T R P, sub_mul R P T, hTP.eq]
        abel
  have hRnorm : ‖R‖ ≤ 1 := (show IsStarProjection R from ⟨hR.2, hR.1⟩).norm_le _
  have commBound {U V : Op x.H} {p q : ℝ} (hp : ‖U‖ ≤ p) (hq : ‖V‖ ≤ q) :
      ‖U * V - V * U‖ ≤ 2 * p * q := by
    calc
      _ ≤ ‖U * V‖ + ‖V * U‖ := norm_sub_le _ _
      _ ≤ p * q + q * p := add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul hp hq (norm_nonneg _) ((norm_nonneg _).trans hp)))
        ((norm_mul_le _ _).trans (mul_le_mul hq hp (norm_nonneg _) ((norm_nonneg _).trans hq)))
      _ = _ := by ring
  have hRound : ‖T * (R - P) - (R - P) * T‖ ≤ 66 * b * ε := by
    calc
      _ ≤ 2 * (33 * b) * ε := commBound hT hε
      _ = _ := by ring
  have hSquare : ‖K * R - R * K‖ ≤ 2 * Real.exp (-b) := by
    have hK : ‖K‖ ≤ Real.exp (-b) := hs
    simpa only [mul_one] using commBound hK hRnorm
  refine ⟨A (R v), newton_block_action x D hb (R v) (DFunLike.congr_fun hcut v), ?_⟩
  rw [hRw]
  change ‖(A * R - R * A) v‖ ≤ _
  refine (A * R - R * A).le_of_opNorm_le ?_ v
  rw [hcomm]
  exact (norm_sub_le _ _).trans (add_le_add hRound hSquare)

end QG.Scalar.Fields
