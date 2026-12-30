import QG.Scalar.Scattering.LowerClock.LowerGainSummation
import QG.Scalar.Scattering.Shifts.HardShiftPowers
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialJointCommutation
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialLowerWeight
import QG.Spectral.Continuous

/-! Count decay and homogeneous small-energy control for the installed hard shift. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Fields Canonical Recognition QG.Spectral

open private hardShiftGatedFlow_numberDisplacement from QG.Scalar.Scattering.Shifts.HardShiftPowers
open private coarseFreeEnergy_commutes_of_events from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialJointCommutation
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private rareReturn_group_symm from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialWeightedFlow
open private hardShiftHomogeneousGraph_of_cut from QG.Scalar.Scattering.Shifts.HardShiftReverseEnergy
open private boundedSmul from QG.Spectral.Continuous

variable {c : Constants} {B : ℝ}

private theorem lowerGain_number_graph_slice {x : Realized c} {r : ℕ} {v z : x.H.E}
    (hz : Graph (x.F.number.power (r : ℝ)) v z) (n : ℕ) :
    x.F.number.P {(n : ℝ)} z =
      powerSymbol (r : ℝ) (n : ℝ) • x.F.number.P {(n : ℝ)} v := by
  let S : Set ℝ := {(n : ℝ)}
  let a := powerSymbol (r : ℝ) (n : ℝ)
  have hS : MeasurableSet S := measurableSet_singleton _
  have he : ind S * powerSymbol (r : ℝ) = a • ind S := by
    funext e
    by_cases hs : e ∈ S
    · have h : e = (n : ℝ) := hs
      subst e
      simp [S, a, ind]
    · simp [ind, hs]
  have hcut := boundedAfterGraph (powerMeas (r : ℝ)) (indBB hS) hz
  rw [boundedInd x.F.number hS, he] at hcut
  have hgraph := graphBounded x.F.number (bbSmul a (indBB hS)) v
  rw [boundedSmul x.F.number a (indBB hS), boundedInd x.F.number hS] at hgraph
  exact graphUnique hcut hgraph

/-- The hard-shift displacement has arbitrary inverse-power input count
decay, obtained from the output number powers of its adjoint. -/
theorem lowerGain_shift_decay (x : Realized c) (hB : 0 < B) (hsmall : B ≤ c.mass/2) (t : ℝ) :
    let U := unitaryOp ((hardShiftGatedFlow (x := x) hB hsmall).run t)
    LowerCountDecay x (U - 1) := by
  let F := hardShiftGatedFlow (x := x) hB hsmall
  let Z := unitaryOp (F.run t) - 1
  have hsymm : (F.run t).symm = F.run (-t) := by
    ext v
    exact rareReturn_group_symm F t v
  have hstar : Z.adjoint = unitaryOp (F.run (-t)) - 1 := by
    change star (unitaryOp (F.run t) - 1) = _
    rw [star_sub, star_one,
      show star (unitaryOp (F.run t)) = unitaryOp (F.run t).symm from (F.run t).adjoint_eq_symm,
      hsymm]
  change LowerCountDecay x Z
  intro r
  obtain ⟨C, hC, hbound⟩ :=
    hardShiftGatedFlow_numberDisplacement (x := x) hB hsmall (-t) (r : ℝ) (Nat.cast_nonneg _)
  refine ⟨C, hC, ?_⟩
  intro n u hu
  let P := x.F.number.P {(n : ℝ)}
  let D := ((n : ℝ)+1)^r
  have hD : 0 < D := by dsimp only [D]; positivity
  have hP : IsSelfAdjoint P := x.F.number.symm _ (measurableSet_singleton _)
  have hnorm : ‖P * Z.adjoint‖ ≤ C / D := by
    apply (P * Z.adjoint).opNorm_le_bound (div_nonneg hC hD.le)
    intro v
    obtain ⟨z, hz, hn⟩ := hbound v
    have hz' : Graph (x.F.number.power (r : ℝ)) (Z.adjoint v) z := by
      rw [hstar]
      exact hz
    have hslice := lowerGain_number_graph_slice hz' n
    have ha : ‖powerSymbol (r : ℝ) (n : ℝ)‖ = D := by
      rw [powerSymbol, Real.rpow_natCast, Complex.norm_real, add_comm (1 : ℝ)]
      exact abs_of_nonneg hD.le
    have hineq : D * ‖(P * Z.adjoint) v‖ ≤ C * ‖v‖ := by
      calc
        _ = ‖P z‖ := by rw [hslice, norm_smul, ha]; rfl
        _ ≤ ‖z‖ := (fromSpectral x.F.number).toEvents.contract (measurableSet_singleton _) z
        _ ≤ _ := hn
    calc
      _ ≤ C * ‖v‖ / D := (le_div_iff₀ hD).mpr ((mul_comm _ _).le.trans hineq)
      _ = _ := by ring
  have hnorm' : ‖Z * P‖ ≤ C / D := by
    rw [← norm_star (Z * P), star_mul, hP.star_eq]
    exact hnorm
  calc
    ‖Z u‖ = ‖(Z * P) u‖ := by change ‖Z u‖ = ‖Z (P u)‖; rw [hu]
    _ ≤ _ := (Z * P).le_of_opNorm_le hnorm' u

/-- The commutator with the bounded coarse free energy retains every
inverse count power after any fixed left power of that energy. -/
theorem lowerGain_shift_comm_decay (x : Realized c) (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (t : ℝ) (i : ℕ) :
    let U := unitaryOp ((hardShiftGatedFlow (x := x) hB hsmall).run t)
    let T := coarseFreeEnergy x (B/32)
    LowerCountDecay x (T^i * (T * U - U * T)) := by
  let U := unitaryOp ((hardShiftGatedFlow (x := x) hB hsmall).run t)
  let T := coarseFreeEnergy x (B/32)
  let Z := U - 1
  change LowerCountDecay x (T^i * (T * U - U * T))
  intro r
  obtain ⟨C, hC, hdecay⟩ := lowerGain_shift_decay x hB hsmall t r
  refine ⟨‖T^i‖ * (2 * ‖T‖ * C), by positivity, ?_⟩
  intro n u hu
  let P := x.F.number.P {(n : ℝ)}
  let D := ((n : ℝ)+1)^r
  have hD : 0 < D := by dsimp only [D]; positivity
  have hcomm : Commute T P := coarseFreeEnergy_commutes_of_events x (div_pos hB (by norm_num))
    P (fun _ hS => (energy_number_commute x hS (measurableSet_singleton _)).symm)
  have hTu : P (T u) = T u := by
    have hc : T (P u) = P (T u) := DFunLike.congr_fun hcomm.eq u
    rw [hu] at hc
    exact hc.symm
  have hsplit : T * U - U * T = T * Z - Z * T := by
    dsimp only [Z]
    rw [mul_sub, sub_mul, mul_one, one_mul]
    abel
  rw [hsplit]
  have hleft : ‖T (Z u)‖ ≤ ‖T‖ * (C / D * ‖u‖) :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hdecay n hu) (norm_nonneg _))
  have hright : ‖Z (T u)‖ ≤ (C / D) * (‖T‖ * ‖u‖) :=
    (hdecay n hTu).trans (mul_le_mul_of_nonneg_left (T.le_opNorm _) (div_nonneg hC hD.le))
  change ‖(T^i) (T (Z u) - Z (T u))‖ ≤ _
  calc
    _ ≤ ‖T^i‖ * ‖T (Z u) - Z (T u)‖ := (T^i).le_opNorm _
    _ ≤ ‖T^i‖ * (‖T‖ * (C / D * ‖u‖) + (C / D) * (‖T‖ * ‖u‖)) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hleft hright)) (norm_nonneg _)
    _ = _ := by change _ = (‖T^i‖ * (2 * ‖T‖ * C)) / D * ‖u‖; ring

/-- A positive installed homogeneous weight of the shift displacement
gains its full energy power on each small input sublevel. -/
theorem lowerGain_shift_weight_small (x : Realized c) (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (t : ℝ) {q : ℝ} (hq : 0 < q) :
    let U := unitaryOp ((hardShiftGatedFlow (x := x) hB hsmall).run t)
    LowerEnergyBound x (rareReturn_lowerWeight x B q * (U - 1)) q := by
  let F := hardShiftGatedFlow (x := x) hB hsmall
  let W := rareReturn_lowerWeight x B q
  let K := Real.exp ((2 : ℝ)^q * (|t| * ‖hardShiftGatedSkew (x := x) hB hsmall‖))
  have hK : 0 ≤ K := Real.exp_nonneg _
  refine ⟨B, hB, K+1, by positivity, ?_⟩
  intro h hh n u hu _
  obtain ⟨w, hw, hwn⟩ := hardShiftHomogeneousGraph_of_cut hh.1.le hq.le hu
  obtain ⟨z, hz, hzn⟩ := rareReturn_hardShift_flow_preserves_homogeneous hB hsmall hq t hw
  change ‖W (F.run t u - u)‖ ≤ _
  rw [map_sub]
  have hW₁ : ‖W (F.run t u)‖ ≤ K * (h^q * ‖u‖) :=
    (rareReturn_lowerWeight_le_graph hq.le hz).trans
      (hzn.trans (mul_le_mul_of_nonneg_left hwn hK))
  have hW₀ : ‖W u‖ ≤ h^q * ‖u‖ := (rareReturn_lowerWeight_le_graph hq.le hw).trans hwn
  calc
    _ ≤ K * (h^q * ‖u‖) + h^q * ‖u‖ := (norm_sub_le _ _).trans (add_le_add hW₁ hW₀)
    _ = (K+1) * 1 * h^q * ‖u‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by positivity)) (Real.rpow_nonneg hh.1.le _))
      (norm_nonneg _)

end QG.Scalar.Scattering
