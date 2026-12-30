import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadHigh
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadHigh

/-! Simultaneous cutoffs on the displaced broad column, in laboratory units. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields

set_option autoImplicit false

theorem BroadInputs.cuts {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {L R D : ℕ → ℝ} {v : ℕ → x.H.E} {a : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (ha : BroadCentre c L a) (h : BroadInputs x L R D v)
    {δ ξ p : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) (hp : 0 < p) :
    ∀ᶠ n in atTop, ∃ u : x.H.E,
      ‖pulseLabFrame x S (L n) (a n) (v n) - u‖ ≤ (L n)^(-p)*D n ∧
      ‖u‖ ≤ D n ∧ RareReturnLegCap x ((L n)^(-(57/100) : ℝ)) u ∧
      boundedEnergy x ((L n)^(201/200 : ℝ)) u ∧
      BroadHighCap x ((L n)^δ / L n) ((L n)^ξ * R n / L n) u := by
  have hp' := add_pos hp one_pos
  filter_upwards [hL.eventually_ge_atTop 3, h.high S hF hL ha hδ hξ hp',
    h.cut S hF hL ha (p+1) hp'] with n hn high cut
  obtain ⟨u, hu, _, huHigh⟩ := high
  obtain ⟨w, hw, hwD, hwLeg, hwEnergy⟩ := cut
  have hl : 0 < L n := by linarith
  have hu' : ‖pulseLabFrame x S (L n) (a n) (v n) - x.F.scaling (L n) u‖ ≤
      (L n)^(-(p+1))*D n := by
    change ‖x.F.scaling (L n) (S.displacement (a n) (v n)) - x.F.scaling (L n) u‖ ≤ _
    rwa [← map_sub, LinearIsometryEquiv.norm_map]
  obtain ⟨z, hz, hz'⟩ :=
    broadHigh_inter S hF hu' hw (huHigh.scale hl) hwD hwLeg hwEnergy
  refine ⟨z, hz.trans ?_, hz'⟩
  calc
    _ ≤ L n * ((L n)^(-(p+1))*D n) :=
      mul_le_mul_of_nonneg_right hn (mul_nonneg (Real.rpow_nonneg hl.le _)
        ((norm_nonneg _).trans hwD))
    _ = _ := by
      rw [← mul_assoc]
      conv_lhs => lhs; lhs; rw [← Real.rpow_one (L n)]
      rw [← Real.rpow_add hl, show (1:ℝ) + -(p+1) = -p by ring]

end QG.Scalar.Dynamics.Radiation
