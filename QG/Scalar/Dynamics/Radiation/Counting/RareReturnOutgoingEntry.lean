import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingFirstKickCut
import QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationRegistration

/-! The bounded-count entrance on the original inverse field registration. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral
open Canonical.RadialDelay RadialRegistration
open private outgoing_centered_tail from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingFirstKickCut
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

variable {c : Constants} {x : Realized c} {factors : Factors x}

private theorem outgoing_entry_support (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L R cap : ℝ} (hL : 0 < L) {v : x.H.E}
    (hv : rareReturnOutgoingBand x.F.energy v R cap) :
    boundedEnergy x ((2*R-1)/L) (x.F.scaling L v) := by
  let E := x.F.energy
  let V := x.F.scaling L
  have hSupport : ∀ᵐ e ∂E.law v, e ∈ Iic (2*R-1) :=
    hv.mono fun e he => show e ≤ 2*R-1 by linarith [he.2.1]
  have hZero : E.law v (Ioi (2*R-1)) = 0 := by
    rw [← compl_Iic]
    exact ae_iff.mp hSupport
  have hProj : E.P (Iic (2*R-1)) v = v := by
    have h := rareReturn_spectral_compl E (2*R-1) v
    rw [(lawZero E measurableSet_Ioi v).mp hZero, add_zero] at h
    exact h
  have h := rareReturn_reached_comoving_cap S hF hL (2*R-1) (V v)
  rw [V.symm_apply_apply, hProj] at h
  exact h.symm

private theorem outgoing_entry_colour_norm (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (P : Unitary x.H x.H) {d L : ℝ} (hd : 0 < d) (hL : 0 < L)
    (hFix : ∀ u, boundedEnergy x d u → P u = u)
    (p : ℕ) {v z : x.H.E}
    (hz : Graph (x.F.energy.power p) ((x.F.scaling L).symm v) z) :
    ‖P.symm v - v‖ ≤ 2*(1+L*d)^(-(p : ℝ))*‖z‖ := by
  let E := x.F.energy
  let V := x.F.scaling L
  let v₀ := E.P (Iic d) v
  let v₁ := E.P (Ioi d) v
  have hv₀ : boundedEnergy x d v₀ :=
    DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E le_rfl).1 v
  have hP : P.symm v₀ = v₀ := P.symm_apply_eq.mpr (hFix _ hv₀).symm
  have hSplit : v₀+v₁ = v := rareReturn_spectral_compl E d v
  have hEq : V.symm v₀ = E.P (Iic (L*d)) (V.symm v) := by
    have h := rareReturn_reached_comoving_cap S hF hL (L*d) v
    rw [mul_div_cancel_left₀ d hL.ne'] at h
    exact (V.symm_apply_eq.mpr h.symm)
  have hHigh : V.symm v₁ = E.P (Ioi (L*d)) (V.symm v) := by
    have h := congrArg V.symm hSplit
    rw [map_add, hEq] at h
    exact add_left_cancel (h.trans (rareReturn_spectral_compl E (L*d) (V.symm v)).symm)
  have hDiff : P.symm v-v = P.symm v₁-v₁ := by
    conv_lhs => rw [← hSplit, map_add, hP]
    abel
  have hTail := outgoing_centered_tail (mul_nonneg hL.le hd.le) (Nat.cast_nonneg p) hz
  rw [← hHigh, V.symm.norm_map] at hTail
  rw [hDiff]
  calc
    _ ≤ ‖P.symm v₁‖ + ‖v₁‖ := norm_sub_le _ _
    _ = 2*‖v₁‖ := by rw [P.symm.norm_map, two_mul]
    _ ≤ 2*((1+L*d)^(-(p : ℝ))*‖z‖) := mul_le_mul_of_nonneg_left hTail (by norm_num)
    _ = _ := by ring

private theorem outgoing_entry_inverse_colour_power {N : ℕ} (C : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (windows : SplittingWindows N c) (hStart : 25 ≤ windows.d)
    (hCap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (Z : Unitary x.H x.H) (hZ : windows.Rotation C ramp ρ S Z) (p : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {L R cap : ℝ}, 1 ≤ L → 1 ≤ R → ∀ v : x.H.E,
      rareReturnOutgoingBand x.F.energy v R cap →
      x.F.energy.graphBound p ((x.F.scaling L).symm (Z.symm (x.F.scaling L v))) (K*R^p*‖v‖) := by
  obtain ⟨V, hProd, hInv, hFlow⟩ := rareReturn_splittingWindow_scaledFlows
    C ramp hρ hρ₀ hρ₁ windows hStart hCap S Z hZ
  obtain ⟨K,hK,hRun⟩ := hFlow p (Nat.cast_nonneg p)
  refine ⟨K*K*2^p,by positivity,?_⟩
  intro L R cap hL hR v hv
  have hL₀ := zero_lt_one.trans_le hL
  have hBound : ∀ᵐ e ∂x.F.energy.law v, e ≤ 2*R-1 :=
    hv.mono fun e he => by linarith [he.2.1]
  obtain ⟨w,hw,hwN⟩ := positivePower_of_upper_support x.F.energy (freeOrbit x.F c.quantum).positive
    (Nat.cast_nonneg p) (show 0 ≤ 2*R-1 by linarith) hBound
  rw [show 1+(2*R-1) = 2*R by ring, Real.rpow_natCast, mul_pow] at hwN
  rw [hF] at hw ⊢
  have hwLab : Graph ((S.fock (L*c.hbar)).energy.power p) (S.scaling L v) (S.scaling L w) :=
    (rareReturn_ordered_scaledGraph S c hL₀ p _ _).mpr
      (by simpa only [LinearIsometryEquiv.symm_apply_apply] using hw)
  have hDate : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl,by norm_num⟩
  obtain ⟨u,hu,huN⟩ := hRun hL 1 (-1) hDate hwLab
  obtain ⟨y,hy,hyN⟩ := hRun hL 0 (-1) hDate hu
  have hAction (a : x.H.E) : Z.symm a = V 0 (-1) (V 1 (-1) a) := by
    rw [hProd, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply, hInv, hInv]
  rw [hAction]
  refine rareReturn_ordered_scaledPrice S c hL₀ ⟨y,hy,hyN.trans ?_⟩
  rw [LinearIsometryEquiv.norm_map] at huN
  calc
    _ ≤ K*(K*(2^p*R^p*‖v‖)) := mul_le_mul_of_nonneg_left
      (huN.trans (mul_le_mul_of_nonneg_left hwN hK.le)) hK.le
    _ = _ := by ring

/-- The selected low particle and outer maps fix the physical entrance.
On the retained incident balls the inverse inner rotation has the same
comoving graph order as the original vector. Omitting the inverse
placement prefix costs every inverse scale power in Hilbert norm. -/
theorem rareReturn_outgoing_registered_entry {N : ℕ} (C : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (windows : SplittingWindows N c) (hStart : 25 ≤ windows.d)
    (hCap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (Z O : Unitary x.H x.H) (hZ : windows.Rotation C ramp ρ S Z)
    (hAssigned : Assigned x factors) (hReg : factors.regular = Z.trans O)
    {pack : Packets x} {collision : CollisionData} {W : Windows} {start : ℝ}
    (hCal : Calibrated pack collision factors W start)
    {d b₀ : ℝ} (hd : 0 < d) (hb₀ : 0 < b₀)
    (hPrefix : ∀ v, boundedEnergy x d v →
      factors.placement (factors.binding (factors.clockRotation.symm
        (factors.occupied (factors.emission v)))) = v)
    (hOuter : ∀ v, boundedEnergy x b₀ v → O v = v) (m j : ℕ) :
    ∃ K C₀ : ℝ, 0 ≤ K ∧ 0 ≤ C₀ ∧ ∀ᶠ L : ℝ in atTop,
      ∀ R : ℝ, 1 ≤ R → R ≤ L^(1/100 : ℝ) → ∀ cap : ℝ, ∀ v : x.H.E,
      rareReturnOutgoingBand x.F.energy v R cap →
      let V := x.F.scaling L
      x.F.energy.graphBound m (V.symm (Z.symm (V v))) (K*R^m*‖v‖) ∧
        ‖x.J.symm (V v) - Z.symm (V v)‖ ≤ C₀/L^j*‖v‖ := by
  let P := ((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
    factors.binding).trans factors.placement)
  let p := 2*j+1
  obtain ⟨K,hK,hMoment⟩ := outgoing_entry_inverse_colour_power C ramp hρ hρ₀ hρ₁ windows
    hStart hCap S hF Z hZ m
  obtain ⟨B,hB,hTail⟩ := outgoing_entry_inverse_colour_power C ramp hρ hρ₀ hρ₁ windows
    hStart hCap S hF Z hZ p
  refine ⟨K, 2*B*d^(-(p : ℝ)), hK, by positivity, ?_⟩
  have hFloor : Tendsto (fun L : ℝ => 2*L^(-(99/100) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 99/100)).const_mul 2
  filter_upwards [eventually_ge_atTop (1 : ℝ), hFloor.eventually_le_const (lt_min zero_lt_one hb₀)]
    with L hL hSmall
  intro R hR hRup cap v hv V
  have hL₀ := zero_lt_one.trans_le hL
  have hEdge : (2*R-1)/L ≤ min 1 b₀ := by
    calc
      _ ≤ (2*L^(1/100 : ℝ))/L := by gcongr; linarith
      _ = 2*L^(-(99/100) : ℝ) := by
        rw [mul_div_assoc,div_eq_mul_inv,← Real.rpow_neg_one,← Real.rpow_add hL₀]
        congr 2
        norm_num
      _ ≤ _ := hSmall
  have hvLab := boundedEnergy_mono hEdge (outgoing_entry_support S hF hL₀ hv)
  have hPart := (hCal.fixed (V v) (Or.inr (Or.inl
    (boundedEnergy_mono (min_le_left _ _) hvLab)))).1
  have hOut := hOuter (V v) (boundedEnergy_mono (min_le_right _ _) hvLab)
  have hEq : x.J.symm (V v) = P.symm (Z.symm (V v)) := by
    apply x.J.injective
    rw [x.J.apply_symm_apply, hAssigned.2.1, Factors.finalMap, hReg]
    change V v = factors.particle (O (Z (P (P.symm (Z.symm (V v))))))
    rw [P.apply_symm_apply, Z.apply_symm_apply, hOut, hPart]
  refine ⟨hMoment hL hR v hv, ?_⟩
  obtain ⟨z,hz,hzN⟩ := hTail hL hR v hv
  rw [hEq]
  refine (outgoing_entry_colour_norm S hF P hd hL₀ hPrefix p hz).trans ?_
  have hdL : 0 < L*d := mul_pos hL₀ hd
  have hPr : (L*d)^(-(p : ℝ))*R^p ≤ d^(-(p : ℝ))/L^j := by
    rw [← Real.rpow_natCast R, Real.mul_rpow hL₀.le hd.le]
    have hRp : R^(p : ℝ) ≤ L^((1/100 : ℝ)*p) := by
      rw [Real.rpow_mul hL₀.le]
      exact Real.rpow_le_rpow (zero_le_one.trans hR) hRup (Nat.cast_nonneg p)
    calc
      _ ≤ L^(-(p : ℝ))*d^(-(p : ℝ))*L^((1/100 : ℝ)*p) := by gcongr
      _ = d^(-(p : ℝ))*L^(-(99/100 : ℝ)*p) := by
        rw [mul_right_comm,← Real.rpow_add hL₀,
          show -(p : ℝ)+(1/100 : ℝ)*p = -(99/100 : ℝ)*p by ring, mul_comm]
      _ ≤ d^(-(p : ℝ))*L^(-(j : ℝ)) := by
        apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL _) (by positivity)
        dsimp [p]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) j]
      _ = _ := by
        rw [Real.rpow_neg hL₀.le, Real.rpow_natCast]
        exact (div_eq_mul_inv _ _).symm
  calc
    _ ≤ 2*(L*d)^(-(p : ℝ))*(B*R^p*‖v‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hdL
        (le_add_of_nonneg_left zero_le_one) (neg_nonpos.mpr (Nat.cast_nonneg p))) (by norm_num))
        hzN (norm_nonneg _) (by positivity)
    _ = 2*B*((L*d)^(-(p : ℝ))*R^p)*‖v‖ := by ring
    _ ≤ 2*B*(d^(-(p : ℝ))/L^j)*‖v‖ := by gcongr
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
