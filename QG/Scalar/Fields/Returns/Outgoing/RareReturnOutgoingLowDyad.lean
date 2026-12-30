import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut

/-! Removing the subpower loss on the bounded-count low outgoing dyads. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private outgoing_graph_add from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDyadic
open private outgoing_graph_sub from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingBoundedCounts
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

variable {c : Constants} {x : Realized c}

/-- The signed free comparison restored with the same label that was
removed from the reached word. -/
def rareReturnOutgoingRestored (d : History) (S : Sectors x.H) (g : ℕ → Amp)
    (n : ℕ) (v : x.H.E) : x.H.E :=
  S.displacement (g n) (x.F.free (duration d) v)

private theorem outgoing_restored_dyad (d : History) (S : Sectors x.H) (g : ℕ → Amp)
    {n : ℕ} {R cap p C : ℝ} (hR : 1 ≤ R) (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hBound : ∀ v z, Graph (x.F.energy.power p) v z →
      x.F.energy.graphBound p (rareReturnOutgoingRestored d S g n v) (C * ‖z‖))
    {v : x.H.E} (hv : rareReturnOutgoingBand x.F.energy v R cap) :
    x.F.energy.graphBound p (rareReturnOutgoingRestored d S g n v)
      ((C * (2 : ℝ)^p) * R^p * ‖v‖) := by
  have hE := (freeOrbit x.F c.quantum).positive
  have hCap : ∀ᵐ e ∂x.F.energy.law v, e ≤ 2*R-1 :=
    hv.mono fun e he => by linarith [he.2.1]
  obtain ⟨z, hz, hzN⟩ := positivePower_of_upper_support _ hE hp
    (show 0 ≤ 2*R-1 by linarith) hCap
  obtain ⟨y, hy, hyN⟩ := hBound v z hz
  refine ⟨y, hy, hyN.trans ?_⟩
  rw [show 1+(2*R-1) = 2*R by ring, Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ))
    (zero_le_one.trans hR)] at hzN
  exact (mul_le_mul_of_nonneg_left hzN hC).trans_eq (by ring)

private theorem outgoing_uniform_ball_rate {L b G : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hb : BoundedCounts L b) (hG : subpower atTop L G 0) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ R : ℝ, 1 ≤ R → R ≤ (L n)^(1/100 : ℝ) →
      |G n| * (|b n| * R + (L n)^(-(2 : ℝ))*R^3) ≤ K * (L n)^(-(1/4 : ℝ)) := by
  obtain ⟨B, hB⟩ := hb
  let A := max B 0 + 1
  refine ⟨A+1, by dsimp [A]; positivity, ?_⟩
  filter_upwards [hL.eventually (eventually_ge_atTop 1), hG (1/8) (by norm_num)]
    with n hLn hGn
  intro R hR hLow
  have hLp : 0 < L n := zero_lt_one.trans_le hLn
  have hRoot : Real.sqrt (L n) * |b n| ≤ A := by
    have hSq : (Real.sqrt (L n) * |b n|)^2 ≤ B := by
      rw [mul_pow, Real.sq_sqrt hLp.le, sq_abs]
      exact hB n
    dsimp only [A]
    nlinarith only [hSq, le_max_left B 0, sq_nonneg (Real.sqrt (L n)*|b n|-(1/2 : ℝ))]
  have hbRate : |b n| ≤ A * (L n)^(-(1/2 : ℝ)) := by
    rw [Real.rpow_neg hLp.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.2 hLp), mul_comm]
    exact hRoot
  have hR' : R ≤ (L n)^(1/8 : ℝ) := hLow.trans
    (Real.rpow_le_rpow_of_exponent_le hLn (by norm_num))
  have hFirst : |b n| * R ≤ A * (L n)^(-(3/8 : ℝ)) := by
    refine (mul_le_mul hbRate hR' (zero_le_one.trans hR) (by dsimp [A]; positivity)).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add hLp, show -(1/2 : ℝ) + 1/8 = -(3/8) by norm_num]
  have hSecond : (L n)^(-(2 : ℝ))*R^3 ≤ (L n)^(-(3/8 : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hR) hR' 3)
      (by positivity)).trans ?_
    rw [← Real.rpow_mul_natCast hLp.le, ← Real.rpow_add hLp]
    exact Real.rpow_le_rpow_of_exponent_le hLn (by norm_num)
  rw [zero_add] at hGn
  calc
    _ ≤ (L n)^(1/8 : ℝ) * ((A+1) * (L n)^(-(3/8 : ℝ))) := by
      apply mul_le_mul hGn _ (by positivity) (by positivity)
      exact (add_le_add hFirst hSecond).trans_eq (by ring)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hLp, show (1/8 : ℝ) + -(3/8) = -(1/4) by norm_num]

/-- The uniform-ball norm estimate and the full output-band bound at order
`2*m` suffice for the low field of `RareReturnOutgoingPrices`. The
restored comparison uses the actual registered amplitude. The midpoint
estimate applies to the difference after restoring this displacement. -/
theorem rareReturn_outgoing_low_of_normalized (w : Field x) (d : History)
    (L b γ : ℕ → ℝ) (S : Sectors x.H) (g : ℕ → Amp)
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b) {m : ℝ} (hm : 0 ≤ m)
    (hRestored : ∀ p ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ v z : x.H.E,
      Graph (x.F.energy.power p) v z → x.F.energy.graphBound p
        (rareReturnOutgoingRestored d S g n v) (C * ‖z‖))
    {G B : ℕ → ℝ} (hG : subpower atTop L G 0) (hB : subpower atTop L B 0)
    (hBall : ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
      ‖(S.displacement (g n)).symm (rareReturnOutgoingActual w d L b γ n v) -
        x.F.free (duration d) v‖ ≤
        |G n| * (|b n| * (2 : ℝ)^j + (L n)^(-(2 : ℝ))*((2 : ℝ)^j)^3) * ‖v‖)
    (hBand : ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(9/10 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
      x.F.energy.graphBound (2*m) (rareReturnOutgoingActual w d L b γ n v)
        (|B n| * ((2 : ℝ)^j)^(2*m) * ‖v‖)) :
    ∃ C₀ ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
      x.F.energy.graphBound m (rareReturnOutgoingActual w d L b γ n v)
        (C₀ * ((2 : ℝ)^j)^m * ‖v‖) := by
  obtain ⟨K, hK, hRate⟩ := outgoing_uniform_ball_rate hL hb hG
  obtain ⟨C, hC, hCGraph⟩ := hRestored m hm
  obtain ⟨D, hD, hDGraph⟩ := hRestored (2*m) (by positivity)
  let M := C * (2 : ℝ)^m
  let N := D * (2 : ℝ)^(2*m)
  refine ⟨M + Real.sqrt (K * (1+N)), by dsimp [M]; positivity, ?_⟩
  filter_upwards [hBall, hBand, hCGraph, hDGraph, hRate, hB (1/8) (by norm_num),
    hL.eventually (eventually_ge_atTop 1)] with n hBall hBand hCGraph hDGraph hRate hB hLn
  intro j hj v hv
  let R : ℝ := (2 : ℝ)^j
  let u := rareReturnOutgoingActual w d L b γ n v
  let a := rareReturnOutgoingRestored d S g n v
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hLp : 0 < L n := zero_lt_one.trans_le hLn
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hUpper : R ≤ (L n)^(9/10 : ℝ) := hj.trans
    (Real.rpow_le_rpow_of_exponent_le hLn (by norm_num))
  have hSmall : ‖u-a‖ ≤ K * (L n)^(-(1/4 : ℝ)) * ‖v‖ := by
    have hEq : (S.displacement (g n)).symm (u-a) =
        (S.displacement (g n)).symm u - x.F.free (duration d) v := by
      rw [map_sub, show a = S.displacement (g n) (x.F.free (duration d) v) from rfl,
        LinearIsometryEquiv.symm_apply_apply]
    rw [← (S.displacement (g n)).symm.norm_map (u-a), hEq]
    exact (hBall j hj v hv).trans (mul_le_mul_of_nonneg_right (hRate R hR hj) (norm_nonneg _))
  obtain ⟨z, hz, hzN⟩ := outgoing_graph_sub x.F.energy
    (hBand j hUpper v hv) (outgoing_restored_dyad d S g hR (by positivity) hD hDGraph hv)
  change ‖z‖ ≤ |B n| * R^(2*m) * ‖v‖ + N * R^(2*m) * ‖v‖ at hzN
  have hHigh : ‖z‖ ≤ ((1+N) * (L n)^(1/8 : ℝ)) * (R^(2*m) * ‖v‖) := by
    rw [zero_add] at hB
    have hGrow : 1 ≤ (L n)^(1/8 : ℝ) := Real.one_le_rpow hLn (by norm_num)
    refine hzN.trans ?_
    rw [show |B n| * R^(2*m) * ‖v‖ + N * R^(2*m) * ‖v‖ =
      (|B n|+N) * (R^(2*m) * ‖v‖) by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      |B n|+N ≤ (L n)^(1/8 : ℝ) + N * (L n)^(1/8 : ℝ) :=
        add_le_add hB (le_mul_of_one_le_right hN hGrow)
      _ = _ := by ring
  have hZero : Graph (x.F.energy.power 0) (u-a) (u-a) := (powerZero _ _ _).mpr rfl
  obtain ⟨y, hy, hyN⟩ := powerMidpoint (freeOrbit x.F c.quantum).positive
    (show 0 ≤ 2*m by positivity) hZero hz
  rw [show (0+2*m)/2 = m by ring] at hy
  have hSmallGraph : ‖y‖ ≤ Real.sqrt (K * (1+N)) * R^m * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    refine hyN.trans ((mul_le_mul hSmall hHigh (norm_nonneg _) (by positivity)).trans ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      ← Real.rpow_mul_natCast hRpos.le, show m * (2 : ℕ) = 2*m by push_cast; ring]
    calc
      _ = (K * (1+N)) * (R^(2*m) * ‖v‖^2) * (L n)^(-(1/8 : ℝ)) := by
        rw [show -(1/8 : ℝ) = -(1/4) + 1/8 by norm_num, Real.rpow_add hLp]
        ring
      _ ≤ _ := (mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos hLn (by norm_num))).trans_eq (by ring)
  have hJoin := outgoing_graph_add x.F.energy ⟨y, hy, hSmallGraph⟩
    (outgoing_restored_dyad d S g hR hm hC hCGraph hv)
  change x.F.energy.graphBound m (u-a+a) _ at hJoin
  rw [sub_add_cancel, show Real.sqrt (K * (1+N)) * R^m * ‖v‖ + M * R^m * ‖v‖ =
    (M + Real.sqrt (K * (1+N))) * R^m * ‖v‖ by ring] at hJoin
  exact hJoin

end QG.Scalar.Fields
