import QG.Scalar.Fields.Newton.Cubic.NewtonOpeningPower
import QG.Scalar.Fields.Returns.Closing.RareReturnComplementGraph

/-! Uniform ordinary graph control after any signed Newton wait. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Integration

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem newtonUnitPowerInterpolate {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    {v : H.E} (hv : ‖v‖ = 1) {p q K : ℝ} (hp : 0 ≤ p) (hq : 0 < q)
    (hpq : p ≤ q) (hK : 1 ≤ K) (hHigh : E.graphBound q v K) :
    E.graphBound p v (2 * K^(p/q)) := by
  have hLow (R : ℝ) (hR : 0 ≤ R) :
      E.graphBound p (E.P (Set.Icc 0 R) v) ((1+R)^p * 1) := by
    let U := Set.Icc (0 : ℝ) R
    have hU : MeasurableSet U := measurableSet_Icc
    have hProj : Graph (E.mult (ind U)) v (E.P U v) := by
      rw [← boundedInd E hU]
      exact graphBounded E (indBB hU) v
    have hDom : ∀ᵐ e ∂E.law v, ‖(powerSymbol p * ind U) e‖ ≤ (1+R)^p * ‖(1 : ℝ → ℂ) e‖ := by
      refine ae_of_all _ fun e => ?_
      by_cases he : e ∈ U
      · have he₀ : 0 ≤ e := he.1
        have heR : e ≤ R := he.2
        rw [Pi.mul_apply, show ind U e = 1 by simp [ind, he], mul_one]
        simp only [Pi.one_apply, norm_one, mul_one, powerSymbol, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1+e) _)]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hp
      · simp only [Pi.mul_apply, show ind U e = 0 by simp [ind, he], mul_zero, norm_zero,
          Pi.one_apply, norm_one, mul_one]
        exact Real.rpow_nonneg (by positivity) _
    obtain ⟨y, hy, hyN⟩ := graphOfDomination ((powerMeas p).mul (indBB hU).1)
      measurable_const (graphOne E v) (Real.rpow_nonneg (by positivity : 0 ≤ 1+R) p) hDom
    exact ⟨y, (graphProduct (indBB hU).1 (powerMeas p) hProj).mpr hy, by simpa only [hv] using hyN⟩
  simpa only [mul_one, div_one] using
    rareReturn_power_interpolate_split E hE hq hpq zero_lt_one hK hLow hHigh

/-- The signed wait preserves the physical graph, and the registered inverse
identification supplies the ordinary graph with loss exactly five thirds
up to an arbitrarily small power of length. -/
theorem newtonWait_compact_powerGraph {c : Constants} {x : Realized c}
    {factors : Factors x} (hAssigned : Assigned x factors) (hOrders : RegisteredCutOrders x)
    (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (D : Set Label) (hD : IsCompact D) (m : ℕ) :
    ∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ z ∈ D, ∀ t : ℝ,
      (S.fock c.hbar).energy.graphBound m (x.J.symm (x.wait t (launch w z L)))
        (L^(5*(m:ℝ)/3+δ)) := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  let p := lateInverseOrder (m : ℝ)
  have hp : 0 ≤ p := by dsimp [p, lateInverseOrder]; positivity
  let k : ℕ := 5*m+1
  have hk : 0 < (k : ℝ) := by dsimp [k]; positivity
  have hpk : p ≤ (k : ℝ) := by
    dsimp [p, k, lateInverseOrder]
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨C, hC, hInverse⟩ := hOrders.inverse m (Nat.cast_nonneg m)
  intro δ hδ
  have hLaunch := newtonOpening_compact_powerGraph hAssigned hOrders w A S B hx D hD k
    (δ/2) (half_pos hδ)
  have hAbsorb : ∀ᶠ L : ℝ in atTop, 2*C ≤ L^(δ/2) :=
    (tendsto_rpow_atTop (half_pos hδ)).eventually_ge_atTop _
  filter_upwards [hLaunch, hAbsorb, eventually_ge_atTop (1 : ℝ)] with L hLaunch hAbsorb hL
  intro z hz t
  have hL₀ := zero_lt_one.trans_le hL
  let v := launch w z L
  have hv : ‖v‖ = 1 := by
    rw [show v = launch w z L from rfl, launch, LinearIsometryEquiv.norm_map, vacuum_norm x]
  obtain ⟨y, hy, hyN⟩ := hLaunch z hz
  have hBudget : 1 ≤ L^((k:ℝ)+δ/2) := Real.one_le_rpow hL (by positivity)
  obtain ⟨a, ha, haN⟩ := newtonUnitPowerInterpolate x.D.energy
    (sharpReturn_trueEnergy_nonnegative x) hv hp hk hpk hBudget ⟨y, hy, hyN⟩
  have hExponent : ((k:ℝ)+δ/2)*(p/k) ≤ p+δ/2 := by
    have he : (k:ℝ)*(p/k) = p := by rw [mul_comm, div_mul_cancel₀ _ hk.ne']
    rw [add_mul, he]
    exact add_le_add le_rfl
      (mul_le_of_le_one_right (half_pos hδ).le ((div_le_one₀ hk).mpr hpk))
  have haN' : ‖a‖ ≤ 2 * L^(p+δ/2) := by
    refine haN.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_mul hL₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hL hExponent
  obtain ⟨hWait, hNorm⟩ := response_physical_wait_power_graph x t p ha
  obtain ⟨s, hs, hsN⟩ := hInverse _ _ hWait
  rw [hF] at hs
  refine ⟨s, hs, ?_⟩
  rw [hNorm] at hsN
  calc
    _ ≤ C * (2 * L^(p+δ/2)) := hsN.trans (mul_le_mul_of_nonneg_left haN' hC)
    _ = (2*C) * L^(p+δ/2) := by ring
    _ ≤ L^(δ/2) * L^(p+δ/2) :=
      mul_le_mul_of_nonneg_right hAbsorb (Real.rpow_nonneg hL₀.le _)
    _ = L^(5*(m:ℝ)/3+δ) := by
      rw [← Real.rpow_add hL₀]
      congr 1
      dsimp [p, lateInverseOrder]
      ring

end QG.Scalar.Fields
