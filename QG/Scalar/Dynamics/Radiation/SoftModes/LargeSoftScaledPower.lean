import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftPower
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingTailMoments
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

/-! Energy costs of the displaced column after dilation. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private outgoing_scaling_absorbs_moment from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingTailMoments
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight

variable {c : Constants} {x : Realized c}

/-- The physical graph grows as the corresponding power of the laboratory
centre, up to an arbitrarily small loss. The bound uses one fixed positive
label moment and is uniform on the full comoving energy ball E ≤ L. -/
theorem soft_scaled_power (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (N : ℕ) {ξ : ℝ} (hξ : 0 < ξ) {A : ℝ → ℝ} (hA : subpower atTop id A 0) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {d : ℝ}, L ≤ d → ∀ {g : Amp}, Amplitude g →
      1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re ≤ d →
      Amplitude (weightAmp (softConcentrationWeight c (N+2)) g) →
      normAmp (weightAmp (softConcentrationWeight c (N+2)) g) ≤ Real.sqrt d * A L →
      ∀ {v : x.H.E}, boundedEnergy x L v →
        x.F.energy.graphBound N (x.F.scaling L (S.displacement g v))
          (K * (d/L * L^ξ)^N * ‖v‖) := by
  obtain ⟨C,hC,hMove⟩ := soft_displacement_power (c := c) S N
  refine ⟨(2:ℝ)^N*(1+C), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_rpow_atTop hξ).eventually_ge_atTop 2,
    hA (ξ/2) (by positivity)] with L hL hLoss hA
  intro d hd g hg hCenter hw hwN v hv
  let R := d * L^ξ
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hd₀ := hL₀.trans_le hd
  have hBig : 1+L ≤ R := by
    calc
      _ ≤ d*2 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hLoss hd₀.le
  have hPay : d ≤ R := le_mul_of_one_le_right hd₀.le (by linarith)
  have hR := (hL.trans hd).trans hPay
  have hWeight : normAmp (weightAmp (softConcentrationWeight c (N+2)) g) ≤ Real.sqrt R := by
    refine hwN.trans ?_
    rw [show R = d*L^ξ from rfl, Real.sqrt_mul hd₀.le, Real.sqrt_eq_rpow (L^ξ),
      ← Real.rpow_mul hL₀.le, mul_one_div]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (by simpa only [id,zero_add] using hA)) (Real.sqrt_nonneg _)
  have hv' : (S.fock c.hbar).energy.P (Iic L) v = v := by
    simpa only [boundedEnergy, hF] using hv
  obtain ⟨z,hz,hzN⟩ := hMove hR (norm_nonneg v) hg (hCenter.trans hPay) hw hWeight
    (v := v) (fun p hp => by
      obtain ⟨y,hy,hyN⟩ := reached_wait_capped_power _ (S.energyScale c.quantum).nonnegative
        hL₀.le hp.1 hv'
      exact ⟨y,hy,hyN.trans ((mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) hBig hp.1) (norm_nonneg _)).trans_eq (mul_comm ..))⟩)
  obtain ⟨y,hy,hyN⟩ := outgoing_scaling_absorbs_moment (c := c) S hL₀ N hz
  rw [hF]
  refine ⟨y,hy,hyN.trans ?_⟩
  rw [LinearIsometryEquiv.norm_map, Real.rpow_natCast, Real.rpow_natCast]
  have hScale : 1 ≤ (d/L * L^ξ)^N := one_le_pow₀
    (one_le_mul_of_one_le_of_one_le ((one_le_div hL₀).mpr hd) (by linarith))
  calc
    _ ≤ (2:ℝ)^N * ((d/L * L^ξ)^N * ‖v‖ + L⁻¹^N * (C*R^N*‖v‖)) := by
      gcongr
      exact le_mul_of_one_le_left (norm_nonneg _) hScale
    _ = _ := by
      dsimp only [R]
      rw [div_eq_mul_inv]
      simp only [mul_pow]
      ring

/-- A displaced centre up to L cubed in comoving energy costs a rapid
tail at the much larger physical ceiling used by the upper insertion. -/
theorem soft_scaled_high_tail (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (A : ℕ → ℝ → ℝ) (hA : ∀ m, subpower atTop id (A m) 0) (j : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {g : Amp}, Amplitude g →
      let d := 1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re
      d ≤ L^(3 : ℝ) →
      (∀ m : ℕ, Amplitude (weightAmp (softConcentrationWeight c m) g) ∧
        normAmp (weightAmp (softConcentrationWeight c m) g) ≤ Real.sqrt d * A m L) →
      ∀ {v : x.H.E}, boundedEnergy x (L^(91/100 : ℝ)) v →
        ‖x.F.energy.P (Ioi (c.mass*L^3)) (x.F.scaling L (S.displacement g v))‖ ≤
          L^(-(j : ℝ))*‖v‖ := by
  let N := 2*(j+1)
  obtain ⟨K,hK,hGraph⟩ := soft_scaled_power S hF N (show (0:ℝ)<1/2 by norm_num)
    (A := fun L => |A (N+2) L|) (by simpa only [subpower,abs_abs] using hA (N+2))
  have hM := planck_pos c
  filter_upwards [hGraph, eventually_ge_atTop (1:ℝ), eventually_ge_atTop (c.mass^(-(N:ℝ))*K)]
    with L hGraph hL hPrice
  intro g hg d hd hw v hv
  have hL₀ := zero_lt_one.trans_le hL
  have hL3 : L ≤ L^(3:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1:ℝ) ≤ 3)
  have hL9 : L^(91/100:ℝ) ≤ L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (91/100:ℝ) ≤ 1)
  obtain ⟨z,hz,hzN⟩ := hGraph hL3 hg hd (hw (N+2)).1 (by
    refine (hw _).2.trans ?_
    calc
      _ ≤ Real.sqrt d * |A (N+2) L| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hd) (abs_nonneg _))
    (boundedEnergy_mono hL9 hv)
  have hCeil : 0 < c.mass*L^3 := by positivity
  refine (softFlight_high_tail _ (Nat.cast_nonneg _) hCeil.le hz).trans ?_
  calc
    _ ≤ (c.mass*L^3)^(-(N:ℝ)) * (K*(L^(3:ℝ)/L * L^(1/2:ℝ))^N*‖v‖) :=
      mul_le_mul (Real.rpow_le_rpow_of_nonpos hCeil (by linarith) (by simp))
        hzN (norm_nonneg _) (by positivity)
    _ = (c.mass^(-(N:ℝ))*K)*L^(-(j:ℝ)-1)*‖v‖ := by
      have hScale : L^(3:ℝ)/L * L^(1/2:ℝ) = L^(5/2:ℝ) := by
        conv_lhs => lhs; rhs; rw [← Real.rpow_one L]
        rw [← Real.rpow_sub hL₀, ← Real.rpow_add hL₀]
        norm_num
      rw [hScale, Real.mul_rpow hM.le (by positivity),
        ← Real.rpow_natCast L 3, ← Real.rpow_mul hL₀.le,
        ← Real.rpow_natCast (L^(5/2:ℝ)) N, ← Real.rpow_mul hL₀.le,
        show -(j:ℝ)-1 = ((3:ℕ):ℝ) * -(N:ℝ) + 5/2*(N:ℝ) by dsimp [N]; push_cast; ring,
        Real.rpow_add hL₀]
      ring
    _ ≤ L*L^(-(j:ℝ)-1)*‖v‖ := by gcongr
    _ = _ := by
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hL₀, show 1+(-(j:ℝ)-1) = -(j:ℝ) by ring]

end QG.Scalar.Dynamics.Radiation
