import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingPrice
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftHomogeneous

/-! The comoving power price from homogeneous control below a fixed laboratory energy. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Scattering
open private response_projection_supported response_projection_contract
  from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail
open private scaling_homogeneous_power from QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalRestoreScale
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered

set_option autoImplicit false

/-- Below the laboratory floor use the homogeneous bound at the output
order. Above it a higher incident order pays its own dilation cost. -/
theorem comovingPrice_of_homogeneous {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (U : Unitary x.H x.H)
    {d : ℝ} (hd : 0 < d) (hLow : QG.Scalar.Dynamics.Radiation.ClosingListHomogeneous (x := x) U d)
    (hControl : ScalarModel.GraphControl x.F.energy U) : ComovingPrice x U := by
  intro m
  let E := x.F.energy
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨A, hA, hLow⟩ := hLow m hm
  obtain ⟨q, B, _, hB, hHigh⟩ := hControl m hm
  let k := max m ⌈q⌉₊
  have hmk : m ≤ k := le_max_left _ _
  have hqk : q ≤ (k : ℝ) := (Nat.le_ceil q).trans (Nat.cast_le.mpr (le_max_right _ _))
  let D : ℝ := (1 + d⁻¹)^k
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let C : ℝ := 2^m * (1 + A + B*D)
  refine ⟨k, hmk, C, ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      ((le_add_of_nonneg_right hA).trans (le_add_of_nonneg_right (mul_nonneg hB.le hD)))
  intro L R M hR hRL hM v hIn
  have hR₀ := zero_le_one.trans hR
  have hL := hR.trans hRL
  have hLp := zero_lt_one.trans_le hL
  let W := S.scaling L
  let lo := E.P (Iic d) (W v)
  let hi := E.P (Ioi d) (W v)
  have hlo : boundedEnergy x d lo := by
    change (E.P (Iic d) * E.P (Iic d)) (W v) = lo
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  let g (j : ℕ) := radialFockEnergySymbol 0 (j : ℝ)
  have hgm : Measurable (g m) := radialFockEnergySymbol_measurable 0 m
  have hgk : Measurable (g k) := radialFockEnergySymbol_measurable 0 k
  obtain ⟨w, hw, hwN⟩ := hIn m hmk
  obtain ⟨z, hz, hzN⟩ := hIn k le_rfl
  have hv : ‖v‖ ≤ M := by
    obtain ⟨a, ha, haN⟩ := hIn 0 (Nat.zero_le _)
    simp only [Nat.cast_zero] at ha
    rw [← (powerZero E _ _).mp ha, pow_zero, one_mul] at haN
    exact haN
  obtain ⟨w', hw', hw'N⟩ := scaling_homogeneous_power S hF hLp hm hw
  obtain ⟨z', hz', hz'N⟩ := scaling_homogeneous_power S hF hLp (Nat.cast_nonneg k) hz
  obtain ⟨a, ha, haN⟩ := hLow hlo (projectionGraph measurableSet_Iic hgm hw')
  obtain ⟨y, hy, hyN⟩ := graphOfDomination (powerMeas q) hgk
    (projectionGraph measurableSet_Ioi hgk hz') hD (by
      filter_upwards [response_projection_supported E (measurableSet_Ioi (a := d)) (W v)]
        with e he
      have he' : d < e := he
      have he₀ := (hd.trans he').le
      have hRatio : 1 ≤ d⁻¹ * e := by
        rw [inv_mul_eq_div, one_le_div hd]
        exact he'.le
      simp only [g, D, powerSymbol, radialFockEnergySymbol, zero_add, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg he₀ k),
        Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one he₀) _), Real.rpow_natCast]
      calc
        (1 + e)^q ≤ (1 + e)^(k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right he₀) hqk
        _ = (1 + e)^k := Real.rpow_natCast _ _
        _ ≤ ((1 + d⁻¹)*e)^k := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = (1 + d⁻¹)^k * e^k := mul_pow _ _ _)
  obtain ⟨b', hb', hb'N⟩ := closing_apply_graphControl hHigh hy
  obtain ⟨b, hb, hbN⟩ := graphOfDomination hgm (powerMeas m) hb' zero_le_one
    ((positiveAE hE _).mono fun e he => by
      simp only [g, powerSymbol, radialFockEnergySymbol, zero_add, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg he _),
        Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one he) _), one_mul]
      exact Real.rpow_le_rpow he (le_add_of_nonneg_left zero_le_one) hm)
  have hab : Graph (E.mult (g m)) (U lo + U hi) (a + b) :=
    graphMem.mpr ((E.mult (g m)).graph.add_mem (graphMem.mp ha) (graphMem.mp hb))
  rw [← map_add, show lo + hi = W v from rareReturn_spectral_compl E d (W v)] at hab
  let r := R / L
  have hr₀ : 0 ≤ r := div_nonneg hR₀ hLp.le
  have hr₁ : r ≤ 1 := (div_le_one hLp).mpr hRL
  have hScale (j : ℕ) : (L^j)⁻¹ * (R^j * M) = r^j * M := by
    rw [show r = R/L from rfl, div_pow, div_eq_mul_inv]
    ring
  have haBound : ‖a‖ ≤ A * (r^m * M) := by
    rw [← hScale]
    exact haN.trans (mul_le_mul_of_nonneg_left
      ((response_projection_contract E measurableSet_Iic w').trans (hw'N.trans (by
        rw [Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left hwN (by positivity)))) hA)
  have hbBound : ‖b‖ ≤ (B*D) * (r^m * M) := by
    have hTail : ‖E.P (Ioi d) z'‖ ≤ (L^k)⁻¹ * (R^k * M) :=
      (response_projection_contract E measurableSet_Ioi z').trans (hz'N.trans (by
        rw [Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left hzN (by positivity)))
    rw [hScale] at hTail
    have hbN' : ‖b‖ ≤ ‖b'‖ := by simpa only [one_mul] using hbN
    calc
      _ ≤ B * (D * (r^k * M)) := hbN'.trans (hb'N.trans
        (mul_le_mul_of_nonneg_left (hyN.trans (mul_le_mul_of_nonneg_left hTail hD)) hB.le))
      _ = (B*D) * (r^k * M) := by ring
      _ ≤ (B*D) * (r^m * M) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr₀ hr₁ hmk) hM) (mul_nonneg hB.le hD)
  have hSum : ‖a+b‖ ≤ (A+B*D) * (r^m * M) := (norm_add_le _ _).trans (by
    rw [add_mul]
    exact add_le_add haBound hbBound)
  have hFscale : x.F.scaling = S.scaling := congrArg Fock.scaling hF
  change E.graphBound m ((x.F.scaling L).symm (U (x.F.scaling L v))) _
  rw [hFscale]
  change Graph (x.F.energy.mult (g m)) (U (W v)) (a+b) at hab
  rw [hF] at hab
  obtain ⟨out, hout, houtN⟩ := rareReturn_radial_comoving_of_homogeneous c S hLp hm hab
  rw [← hF] at hout
  refine ⟨out, hout, houtN.trans ?_⟩
  have hRestore : L^m * (r^m * M) = R^m * M := by
    rw [← mul_assoc, ← mul_pow, show L*r = R by
      dsimp only [r]
      rw [mul_comm, div_mul_cancel₀ _ hLp.ne']]
  have hNorm : ‖U (W v)‖ ≤ M := by
    simp only [W, LinearIsometryEquiv.norm_map]
    exact hv
  rw [Real.rpow_natCast, Real.rpow_natCast]
  calc
    _ ≤ 2^m * (M + L^m * ((A+B*D) * (r^m * M))) :=
      mul_le_mul_of_nonneg_left (add_le_add hNorm
        (mul_le_mul_of_nonneg_left hSum (by positivity))) (by positivity)
    _ = 2^m * (M + (A+B*D) * (R^m * M)) := by rw [mul_left_comm (L^m), hRestore]
    _ ≤ 2^m * (R^m * M + (A+B*D) * (R^m * M)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (le_mul_of_one_le_left hM (one_le_pow₀ hR)) le_rfl) (by positivity)
    _ = R^m * (C*M) := by dsimp only [C]; ring

end QG.Scalar.Fields
