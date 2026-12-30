import QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftOrdinary
import QG.Scalar.Dynamics.Einstein.MarkedWords.UniformOrder
import QG.Spectral.Interpolate

/-! Uniform ordinary graph bounds at the shortened pre-binding probe time. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- At the inverse-square probe time the comoving increment stays bounded.
The shift (L-1) transports to the ordinary physical graph, and interpolation
retains the same constant at every intermediate order. -/
theorem OrdinaryBeforeBinding.probe {c : Constants}
    {U : ℝ → ℝ → Unitary completedHilbert completedHilbert}
    (h : OrdinaryBeforeBinding c completedSectors U) {p : ℝ} (hp : 0 < p) :
    UniformOrder (base c).F.energy (fun L => U L (L⁻¹ * L⁻¹)) p := by
  let E : Spectrum completedHilbert := (completedSectors.fock c.hbar).energy
  change UniformOrder E (fun L => U L (L⁻¹ * L⁻¹)) p
  have hE : E.nonnegative := (completedSectors.energyScale c.quantum).nonnegative
  let m := ⌈p⌉₊
  have hpm : p ≤ (m : ℝ) := Nat.le_ceil p
  have hm : 0 < (m : ℝ) := hp.trans_le hpm
  have hmNat : 0 < m := by exact_mod_cast hm
  obtain ⟨C, hC, hCost⟩ := h m hmNat 1 zero_lt_one
  let M := (C * 2) * (3 : ℝ)^m
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (by norm_num)) (one_le_pow₀ (by norm_num))
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  refine ⟨M, hM₀, fun L hL => ?_⟩
  let t := L⁻¹ * L⁻¹
  let D := completedSectors.scaling L
  let W := (D.trans (U L t)).trans D.symm
  let T := (U L t).toLinearIsometry.toContinuousLinearMap
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hInv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hInv₀ : 0 ≤ L⁻¹ := inv_nonneg.mpr hL₀.le
  have ht₀ : 0 ≤ t := mul_nonneg hInv₀ hInv₀
  have ht : t ≤ 1 :=
    (mul_le_mul hInv hInv hInv₀ zero_le_one).trans_eq (one_mul _)
  have hAbs : |t| ≤ 1 := (abs_of_nonneg ht₀).trans_le ht
  have hSize : L^2 * t^2 ≤ 1 := by
    calc
      L^2 * t^2 = t := by
        dsimp only [t]
        field_simp
      _ ≤ 1 := ht
  have hLsq : L ≤ L^2 := by nlinarith only [mul_nonneg hL₀.le (sub_nonneg.mpr hL)]
  have hGrowth : (1+L*t^2)^(1 : ℝ) ≤ 2 := by
    rw [Real.rpow_one]
    linarith only [(mul_le_mul_of_nonneg_right hLsq (sq_nonneg t)).trans hSize]
  have hCov (u : completedHilbert.E) : U L t (D u) = D (W u) :=
    (D.apply_symm_apply (U L t (D u))).symm
  have hComoving (u y : completedHilbert.E)
      (hy : Graph ((impulseShiftedEnergy E (L-1)).power m) u y) :
      (impulseShiftedEnergy E (L-1)).graphBound m (W u) (M * ‖y‖) := by
    have hInc : Measurable (fun e : ℝ => powerSymbol m (L+L^2*t^2+e)) :=
      (powerMeas m).comp (by fun_prop)
    have hBase : Measurable (fun e : ℝ => powerSymbol m (L-1+e)) :=
      (powerMeas m).comp (by fun_prop)
    obtain ⟨a, ha, haN⟩ := graphOfDomination hInc hBase
      ((impulseShiftedEnergy_graph E (L-1) m u y).mp hy)
      (show 0 ≤ (3 : ℝ)^m by positivity) (by
        filter_upwards [positiveAE hE u] with e he
        have hInc₀ : 0 ≤ 1+(L+L^2*t^2+e) := by positivity
        have hBase₀ : 0 ≤ 1+(L-1+e) := by linarith only [hL, he]
        have hDom : 1+(L+L^2*t^2+e) ≤ 3*(1+(L-1+e)) := by
          linarith only [hSize, hL, he]
        simp only [powerSymbol, Real.rpow_natCast, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg hInc₀ _), Real.norm_of_nonneg (pow_nonneg hBase₀ _)]
        exact (pow_le_pow_left₀ hInc₀ hDom m).trans_eq (mul_pow 3 (1+(L-1+e)) m))
    obtain ⟨b, hb, hbN⟩ := hCost L hL t hAbs L hL u a
      ((impulseShiftedEnergy_graph E (L+L^2*t^2) m u a).mpr ha)
    refine ⟨b, hb, hbN.trans ?_⟩
    calc
      _ ≤ (C*2)*‖a‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGrowth (zero_le_one.trans hC))
          (norm_nonneg _)
      _ ≤ (C*2)*((3 : ℝ)^m*‖y‖) := mul_le_mul_of_nonneg_left haN (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  have hEnd (v w : completedHilbert.E) (hw : Graph (E.power m) v w) :
      E.graphBound m (T v) (M * ‖w‖) := by
    have hw₀ : Graph ((impulseShiftedEnergy E 0).power m) v w :=
      (impulseShiftedEnergy_graph E 0 m v w).mpr (by
        simpa only [zero_add, Spectrum.power, powerSymbol] using hw)
    obtain ⟨y, hy, hyN⟩ := impulse_dilation_preserves (c := c) completedSectors hL
      (s := 0) le_rfl W (U L t) hCov (by simpa only [add_zero, mul_one] using hComoving) hw₀
    refine ⟨y, ?_, hyN⟩
    change Graph (E.power m) (U L t v) y
    simpa only [zero_add, Spectrum.power, powerSymbol] using
      (impulseShiftedEnergy_graph E 0 m _ _).mp hy
  have hNorm : ‖T‖ ≤ M := (U L t).toLinearIsometry.norm_toContinuousLinearMap_le.trans hM
  have hθ : p/(m : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hp.le hm.le, (div_le_one hm).mpr hpm⟩
  have hBound := powerGraphBoundInterpolate E E hE hE hm.le hm.le T hM₀
    hNorm hEnd (p/(m : ℝ)) hθ
  rwa [show (m : ℝ)*(p/(m : ℝ)) = p by field_simp] at hBound

end QG.Scalar.Dynamics.Radiation
