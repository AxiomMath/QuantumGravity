import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabels
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadEnergy

/-! Simultaneous laboratory energy and leg cuts at a bounded orbit centre. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition QG.Spectral Fields Radiation

open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
open private softLabel_size softLabel_unscaled from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private radialSubpower_const from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private outgoing_scaling_absorbs_moment from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingTailMoments

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

private theorem orbit_lab_weight (c : Constants) {l M : ℝ} {y : Amp} {m : ℕ}
    (hl : 0 ≤ l) (hy : SmoothEnergy y) (hM : xNorm m y ≤ M) :
    Amplitude (weightAmp (softConcentrationWeight c m) (l • toAmp c y)) ∧
      normAmp (weightAmp (softConcentrationWeight c m) (l • toAmp c y)) ≤ l * (2^m * M) := by
  obtain ⟨hw, hwN⟩ := softLabel_unscaled c hy m
  rw [weightAmp_real_smul]
  refine ⟨line_valid hw l, ?_⟩
  rw [normAmp_real_smul _ hw, abs_of_nonneg hl]
  exact mul_le_mul_of_nonneg_left (hwN.trans (mul_le_mul_of_nonneg_left hM (by positivity))) hl

private theorem orbit_lab_legs {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {L R D : ℕ → ℝ} {v : ℕ → x.H.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y) (h : BroadInputs x L R D v)
    (p : ℝ) (hp : 0 < p) :
    ∀ᶠ n in atTop, ∃ u : x.H.E, ‖pulseLabFrame x S (L n) (L n • toAmp c (y n)) (v n) - u‖ ≤ (L n)^(-p)*D n ∧
      ‖u‖ ≤ D n ∧ RareReturnLegCap x ((L n)^(-(57/100) : ℝ)) u := by
  obtain ⟨k,hk⟩ := exists_nat_ge (50*(p+1))
  obtain ⟨j,hj⟩ := exists_nat_ge (p+1)
  have hk₀ : 0 ≤ (k : ℝ) := by linarith
  obtain ⟨M, _, hBound⟩ := hy.bounded
  let A (m : ℕ) (_ : ℝ) := (2 : ℝ)^m*M m
  have hA (m : ℕ) : subpower atTop id (A m) 0 := radialSubpower_const _
  have hLeg := softLeg_highLeg S hF (by norm_num : (0 : ℝ) < 43/100) A hA j
  filter_upwards [hL.eventually_ge_atTop 3, h.1, h.2 k, hy.smooth, hBound,
    hL.eventually hLeg] with n hn hInput hGraph hSmooth hBound hLeg
  obtain ⟨hR,hRmax,hNorm⟩ := hInput
  obtain ⟨z,hz,hzN⟩ := hGraph
  let l := L n
  let B := l^(43/100 : ℝ)
  let E := x.F.energy
  let vCut := E.P (Iic B) (v n)
  have hl : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 3).trans hn
  have hlpos := zero_lt_one.trans_le hl
  have hBpos : 0 < B := Real.rpow_pos_of_pos hlpos _
  have hD₀ := (norm_nonneg (v n)).trans hNorm
  have hR₀ := zero_le_one.trans hR
  have hCap : boundedEnergy x B vCut := by
    change (E.P (Iic B) * E.P (Iic B)) (v n) = vCut
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hCutNorm : ‖vCut‖ ≤ D n :=
    (response_projection_contract E measurableSet_Iic _).trans hNorm
  have hSplit : v n - vCut = E.P (Ioi B) (v n) := by
    apply sub_eq_iff_eq_add.2
    simpa only [vCut, E, compl_Iic, add_comm] using
      (response_projection_complement (x := x) (Iic B) measurableSet_Iic (v n)).symm
  have hFactor : B^(-(k : ℝ))*(l^(41/100 : ℝ))^k = l^(-(k : ℝ)/50) := by
    dsimp only [B]
    rw [← Real.rpow_natCast (l^(41/100 : ℝ)) k, ← Real.rpow_mul hlpos.le,
      ← Real.rpow_mul hlpos.le, ← Real.rpow_add hlpos]
    congr 1
    ring
  have hTail : ‖v n - vCut‖ ≤ (2*l^(-(p+1)))*D n := by
    rw [hSplit]
    refine (softFlight_high_tail E hk₀ hBpos.le hz).trans ?_
    calc
      _ ≤ B^(-(k : ℝ))*(2*D n*(l^(41/100 : ℝ))^k) := by
        apply mul_le_mul (Real.rpow_le_rpow_of_nonpos hBpos (by linarith) (neg_nonpos.mpr hk₀))
          _ (norm_nonneg _) (Real.rpow_nonneg hBpos.le _)
        exact hzN.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀ hRmax k) (by positivity))
      _ = (2*l^(-(k : ℝ)/50))*D n := by rw [← hFactor]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl (by linarith)) (by norm_num)) hD₀
  have hSize : l^2 ≤ l^(3 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hWeights (m : ℕ) :
      Amplitude (weightAmp (softConcentrationWeight c m) (L n • toAmp c (y n))) ∧
      normAmp (weightAmp (softConcentrationWeight c m) (L n • toAmp c (y n))) ≤ Real.sqrt (l^2)*A m l := by
    rw [Real.sqrt_sq hlpos.le]
    exact orbit_lab_weight c hlpos.le hSmooth.1 (hBound m)
  obtain ⟨w,hwDist,hwNorm,hwLeg⟩ :=
    hLeg (B := B) (d := l^2) le_rfl hSize (line_valid hSmooth.2 l) hWeights hCap
  have hLegScale : B/l = l^(-(57/100) : ℝ) := by
    dsimp only [B]
    rw [← Real.rpow_sub_one hlpos.ne']
    norm_num
  have hScaled := softLeg_scale hlpos hwLeg
  rw [hLegScale] at hScaled
  refine ⟨x.F.scaling l w, ?_, by simpa only [LinearIsometryEquiv.norm_map, hwNorm] using hCutNorm, hScaled⟩
  change ‖x.F.scaling l (S.displacement (L n • toAmp c (y n)) (v n)) - x.F.scaling l w‖ ≤ _
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  have hLegPrice : ‖S.displacement (L n • toAmp c (y n)) vCut - w‖ ≤ l^(-(p+1))*D n :=
    hwDist.trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hl (neg_le_neg hj)) hCutNorm
      (norm_nonneg _) (Real.rpow_nonneg hlpos.le _))
  have hAbsorb : 3*l^(-(p+1)) ≤ l^(-p) := calc
    _ ≤ l*l^(-(p+1)) := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hlpos.le _)
    _ = _ := by
      nth_rw 1 [← Real.rpow_one l]
      rw [← Real.rpow_add hlpos]
      congr 1
      ring
  calc
    _ ≤ ‖S.displacement (L n • toAmp c (y n)) (v n) - S.displacement (L n • toAmp c (y n)) vCut‖ +
        ‖S.displacement (L n • toAmp c (y n)) vCut - w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (2*l^(-(p+1)))*D n + l^(-(p+1))*D n := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
      exact add_le_add hTail hLegPrice
    _ = (3*l^(-(p+1)))*D n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hAbsorb hD₀

private theorem orbit_lab_moment {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {L R D : ℕ → ℝ} {v : ℕ → x.H.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y) (h : BroadInputs x L R D v)
    (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop,
      x.F.energy.graphBound m (pulseLabFrame x S (L n) (L n • toAmp c (y n)) (v n)) (C*D n*(L n)^m) := by
  obtain ⟨M, _, hBound⟩ := hy.bounded
  obtain ⟨C,hC,hDisp⟩ := softBall_displacement (c := c) S m
  let A := (2 : ℝ)^(m+2)*M (m+2)
  let K := max 2 (max (1+(M 0)^2) (A^2))
  have hK : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left ..)
  refine ⟨(2 : ℝ)^m*(1+2*C*K^m), by positivity [zero_le_one.trans hK, zero_le_one.trans hC], ?_⟩
  filter_upwards [hL.eventually_ge_atTop 1, h.1, h.2 m, hy.smooth, hBound]
    with n hn hInput hGraph hSmooth hBound
  obtain ⟨hR,hRmax,hNorm⟩ := hInput
  let l := L n
  let ρ := K*l^2
  have hlpos : 0 < l := zero_lt_one.trans_le hn
  have hD₀ := (norm_nonneg _).trans hNorm
  have hρ : 1 ≤ ρ := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hn)
  have hRad : R n ≤ ρ := calc
    _ ≤ l^(41/100 : ℝ) := hRmax
    _ ≤ l^2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) hK
  have haAmp : Amplitude (L n • toAmp c (y n)) := line_valid hSmooth.2 l
  have hMean : 1 + (pairAmp (L n • toAmp c (y n)) (weightAmp (fun k => c.hbar*‖k‖) (L n • toAmp c (y n)))).re ≤ ρ := by
    rw [softLabel_size c hSmooth.1 hlpos.le]
    have hy₀ := hBound 0
    rw [Geometry.Dirichlet.xNorm_zero_eq_normAmp] at hy₀
    calc
      _ ≤ l^2 + l^2*(M 0)^2 := add_le_add (one_le_pow₀ hn)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hy₀ 2) (sq_nonneg _))
      _ = (1+(M 0)^2)*l^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (sq_nonneg _)
  have hWeight : Amplitude (weightAmp (softConcentrationWeight c (m+2)) (L n • toAmp c (y n))) ∧
      normAmp (weightAmp (softConcentrationWeight c (m+2)) (L n • toAmp c (y n))) ≤ Real.sqrt ρ := by
    obtain ⟨hw, hwN⟩ := orbit_lab_weight c hlpos.le hSmooth.1 (hBound (m+2))
    refine ⟨hw, hwN.trans ?_⟩
    change l*A ≤ Real.sqrt ρ
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, mul_comm (l^2)]
    exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (sq_nonneg _)
  have hIncident : (S.fock c.hbar).energy.graphBound m (v n) (2*D n*ρ^m) := by
    rw [← hF]
    obtain ⟨z,hz,hzN⟩ := hGraph
    exact ⟨z,hz,hzN.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hR) hRad m) (by positivity))⟩
  have hNorm' : ‖v n‖ ≤ 2*D n := hNorm.trans (le_mul_of_one_le_left hD₀ (by norm_num))
  obtain ⟨z,hz,hzN⟩ := (hDisp hρ haAmp hMean hWeight.1 hWeight.2 hNorm' hIncident).1
  obtain ⟨w,hw,hwN⟩ := outgoing_scaling_absorbs_moment S hlpos m hz
  have hScale : x.F.scaling l = S.scaling l := by rw [hF]; rfl
  have hRhoInv : l⁻¹*ρ = K*l := by dsimp only [ρ]; field_simp [hlpos.ne']
  have hPrice : l⁻¹^(m : ℝ)*‖z‖ ≤ (2*C*K^m)*(D n*l^m) := by
    rw [Real.rpow_natCast]
    calc
      _ ≤ l⁻¹^m*(C*(2*D n)*ρ^m) := mul_le_mul_of_nonneg_left hzN (by positivity)
      _ = C*(2*D n)*(l⁻¹*ρ)^m := by rw [mul_pow]; ring
      _ = _ := by rw [hRhoInv, mul_pow]; ring
  have hDispNorm : ‖S.displacement (L n • toAmp c (y n)) (v n)‖ ≤ D n*l^m := by
    rw [LinearIsometryEquiv.norm_map]
    exact hNorm.trans (le_mul_of_one_le_right hD₀ (one_le_pow₀ hn))
  change x.F.energy.graphBound m (x.F.scaling l (S.displacement (L n • toAmp c (y n)) (v n))) _
  rw [hScale, hF]
  refine ⟨w,hw,hwN.trans ?_⟩
  rw [Real.rpow_natCast (2 : ℝ) m]
  calc
    _ ≤ (2 : ℝ)^m*(D n*l^m + (2*C*K^m)*(D n*l^m)) :=
      mul_le_mul_of_nonneg_left (add_le_add hDispNorm hPrice) (by positivity)
    _ = _ := by change _ = (2 : ℝ)^m*(1+2*C*K^m)*D n*l^m; ring

/-- The displaced laboratory column admits a simultaneous leg and total energy
cut with arbitrary inverse-power accuracy. -/
theorem OrbitLabels.cut {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {L R D : ℕ → ℝ} {v : ℕ → x.H.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y) (h : BroadInputs x L R D v)
    (p : ℝ) (hp : 0 < p) :
    ∀ᶠ n in atTop, ∃ u : x.H.E,
      ‖pulseLabFrame x S (L n) (L n • toAmp c (y n)) (v n) - u‖ ≤ (L n)^(-p)*D n ∧
      ‖u‖ ≤ D n ∧ RareReturnLegCap x ((L n)^(-(57/100) : ℝ)) u ∧
      boundedEnergy x ((L n)^(201/200 : ℝ)) u := by
  obtain ⟨m,hm⟩ := exists_nat_ge (200*(p+2))
  obtain ⟨C,hC,hMoment⟩ := orbit_lab_moment S hF hL hy h m
  have hLeg := orbit_lab_legs S hF hL hy h (p+1) (by linarith)
  filter_upwards [hL.eventually_ge_atTop 2, hL.eventually_ge_atTop C, hMoment, hLeg]
    with n hn hLarge hMoment hLeg
  let l := L n
  let B := l^(201/200 : ℝ)
  let E := x.F.energy
  let P := E.P (Iic B)
  let u := pulseLabFrame x S l (L n • toAmp c (y n)) (v n)
  obtain ⟨w,hwDist,hwNorm,hwLeg⟩ := hLeg
  obtain ⟨z,hz,hzN⟩ := hMoment
  have hl : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hn
  have hlpos := zero_lt_one.trans_le hl
  have hBpos : 0 < B := Real.rpow_pos_of_pos hlpos _
  have hD₀ := (norm_nonneg _).trans hwNorm
  have hSplit : u - P u = E.P (Ioi B) u := by
    apply sub_eq_iff_eq_add.2
    simpa only [P, E, compl_Iic, add_comm] using
      (response_projection_complement (x := x) (Iic B) measurableSet_Iic u).symm
  have hFactor : B^(-(m : ℝ))*l^m = l^(-(m : ℝ)/200) := by
    dsimp only [B]
    rw [← Real.rpow_natCast l, ← Real.rpow_mul hlpos.le, ← Real.rpow_add hlpos]
    congr 1
    ring
  have hTail : ‖u - P u‖ ≤ l^(-(p+1))*D n := by
    rw [hSplit]
    have hm₀ : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    refine (softFlight_high_tail E hm₀ hBpos.le hz).trans ?_
    calc
      _ ≤ B^(-(m : ℝ))*(C*D n*l^m) := mul_le_mul
        (Real.rpow_le_rpow_of_nonpos hBpos (by linarith) (neg_nonpos.mpr hm₀))
        hzN (norm_nonneg _) (Real.rpow_nonneg hBpos.le _)
      _ = C*l^(-(m : ℝ)/200)*D n := by rw [← hFactor]; ring
      _ ≤ l*l^(-(m : ℝ)/200)*D n := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hlpos.le _)) hD₀
      _ = l^(1-(m : ℝ)/200)*D n := by
        nth_rw 1 [← Real.rpow_one l]
        rw [← Real.rpow_add hlpos, sub_eq_add_neg, neg_div]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hl (by linarith)) hD₀
  have hContract (q : x.H.E) : ‖P q‖ ≤ ‖q‖ :=
    response_projection_contract E measurableSet_Iic q
  refine ⟨P w, ?_, (hContract w).trans hwNorm, hwLeg.projection measurableSet_Iic, ?_⟩
  · change ‖u - P w‖ ≤ _
    have hNear : ‖P u - P w‖ ≤ l^(-(p+1))*D n := by
      rw [← map_sub]
      exact (hContract _).trans hwDist
    have hAbsorb : 2*l^(-(p+1)) ≤ l^(-p) := calc
      _ ≤ l*l^(-(p+1)) := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hlpos.le _)
      _ = _ := by
        nth_rw 1 [← Real.rpow_one l]
        rw [← Real.rpow_add hlpos]
        congr 1
        ring
    calc
      _ ≤ ‖u - P u‖ + ‖P u - P w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ l^(-(p+1))*D n + l^(-(p+1))*D n := add_le_add hTail hNear
      _ = (2*l^(-(p+1)))*D n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAbsorb hD₀
  · change (E.P (Iic B) * E.P (Iic B)) w = P w
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]

end QG.Scalar.Dynamics.Einstein
