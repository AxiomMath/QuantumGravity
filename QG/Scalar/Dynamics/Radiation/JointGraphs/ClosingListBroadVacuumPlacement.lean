import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuum
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTransfer
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJoint

/-! Rapid Hilbert comparison and its application to square-cap placements. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Einstein QG.Spectral
open private graphBound_to_norm_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {L : ℕ → ℝ}

/-- A rapid comparison admits an expansion with the zero correction. -/
theorem BroadVacuum.of_rapid {U V : ℕ → Unitary x.H x.H}
    (_hL : Tendsto L atTop atTop) (hT : FittedTangentAt S V atTop)
    (hForward : ∀ v, JointColumn (S.jointEnergy c.hbar 1) L v →
      JointColumn (S.jointEnergy c.hbar 1) L (fun n => V n (v n)))
    (hBackward : ∀ v, JointColumn (S.jointEnergy c.hbar 1) L v →
      JointColumn (S.jointEnergy c.hbar 1) L (fun n => (V n).symm (v n)))
    (hRapid : ∀ v, JointColumn (S.jointEnergy c.hbar 1) L v → ∀ a > (0 : ℝ),
      ∀ᶠ n in atTop, ‖U n (v n) - V n (v n)‖ ≤ (L n)^(-a)) :
    BroadVacuum x S L U := by
  refine ⟨V, hT, hForward, hBackward, ?_⟩
  intro v hv a ha
  refine ⟨fun n => v n - v n, hv.sub hv, ?_⟩
  simpa only [sub_self, smul_zero, sub_zero] using hRapid v hv a ha

/-- A placement fixing a strict square cap is rapidly close to the identity
on every joint column in a broad moving frame. -/
theorem BroadVacuumTransfer.square (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {U : Unitary x.H x.H} (hU : GraphControl x.F.energy U) {r : ℝ} (hr : 0 < r)
    (hFix : ∀ v, QG.Scalar.Integration.SquareCap x r v → U v = v)
    (hL : Tendsto L atTop atTop) {a : ℕ → Amp} (ha : BroadCentre c L a) :
    BroadVacuumTransfer x S L a a (fun _ => U) := by
  obtain ⟨ε, hε, hPlacement⟩ := movingPlacement_reached_graph S hF U hU hr hFix
  obtain ⟨M, hM, ha⟩ := ha
  apply BroadVacuum.of_rapid hL (fittedTangentAt_refl S atTop) (fun _ hv => hv) (fun _ hv => hv)
  intro v hv p hp
  obtain ⟨j, hj⟩ := exists_nat_gt (p + 1)
  obtain ⟨k, _, hPrice⟩ := hPlacement M hM 0 j
  have hEnergy (m : ℕ) : ∀ᶠ n in atTop, x.F.energy.graphBound m (v n) (L n) := by
    simpa only [hF, Real.rpow_one] using jointColumn_energy v S hL hv m 1 one_pos
  have hScale (l : ℝ) : x.F.scaling l = S.scaling l := by rw [hF]; rfl
  filter_upwards [hL.eventually hPrice, ha ε hε, hL.eventually_ge_atTop 1, hEnergy 0, hEnergy k]
    with n hPrice ⟨y, hy, hY, hAmp, hSmall, ha⟩ hn hNorm hTop
  have hRadius : (1 : ℝ) ≤ (L n)^(9/10 : ℝ) := Real.one_le_rpow hn (by norm_num)
  have hvN : ‖v n‖ ≤ L n :=
    graphBound_to_norm_rare (x := x) (by simpa only [Nat.cast_zero] using hNorm)
  have hTop' : x.F.energy.graphBound k (v n) (L n * (1 : ℝ)^k) := by
    simpa only [one_pow, mul_one] using hTop
  have hErr := (hPrice hy hY hAmp hSmall le_rfl hRadius hvN hTop').1
  let D := pulseLabFrame x S (L n) (a n)
  change ‖D.symm (U (D (v n))) - v n‖ ≤ _
  have hFrame : D = (S.displacement (L n • toAmp c y)).trans (S.scaling (L n)) := by
    simp only [D, pulseLabFrame, hScale, ha]
  rw [hFrame]
  refine (graphBound_to_norm_rare (x := x) (by simpa only [Nat.cast_zero] using hErr)).trans ?_
  calc
    (L n)^(-(j : ℝ)) * L n = (L n)^(-(j : ℝ)) * (L n)^(1 : ℝ) := by rw [Real.rpow_one]
    _ = (L n)^(-(j : ℝ) + 1) := (Real.rpow_add (zero_lt_one.trans_le hn) _ _).symm
    _ ≤ (L n)^(-p) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)

end QG.Scalar.Dynamics.Radiation
