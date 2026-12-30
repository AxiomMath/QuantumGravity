import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWindowLocalization
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight

/-! Exterior estimates through the final shell and its exact polar inverse. -/

noncomputable section

open QG.ScalarModel

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding.PressureFillingFinalWindow (windowOp)
open QG.Scalar.Binding.PressureFillingNeutralSpectral (translation)
open QG.Scalar.Binding.PressureFillingWindowLocalization (windowOp_read)
open QG.Scalar.Binding.PressureFillingWindowFourier (windowKernel)
open QG.Scalar.Binding.PressureFillingShortFlight (ordered_flight_polynomial)

variable {c : Constants} (x : Realized c) {H G : Hilbert}

/-- The width at the physical scale `a` supplies the collar power with equality. The power
in the bound can be taken in `a` directly. -/
theorem oneDate_window_collar_scale {a τ : ℝ} (ha : 0 < a) :
    a * a ^ (-1 + 2 * τ) = a ^ (2 * τ) := by
  calc
    _ = a ^ (1 : ℝ) * a ^ (-1 + 2 * τ) := by rw [Real.rpow_one]
    _ = a ^ (2 * τ) := by rw [← Real.rpow_add ha]; congr 1; ring

/-- With the manuscript's width in the scale `m`, a fixed lower bound on `a / m` only
reduces the collar exponent from `2τ` to `τ` once the scale is large. This matches the `R
:= m` hypothesis. -/
theorem oneDate_window_collar_of_comparable {a m τ q : ℝ}
    (hm : 0 < m) (hq : 0 < q) (hRatio : q ≤ a / m) (hLarge : q⁻¹ ≤ m ^ τ) :
    m ^ τ ≤ a * m ^ (-1 + 2 * τ) := by
  have hPow : m ^ (-1 + 2 * τ) = m⁻¹ * (m ^ τ * m ^ τ) := by
    rw [Real.rpow_add hm, Real.rpow_neg hm.le, Real.rpow_one, ← Real.rpow_add hm]
    congr 2
    ring
  have hMul : 1 ≤ (a / m) * m ^ τ := calc
    1 = q * q⁻¹ := (mul_inv_cancel₀ hq.ne').symm
    _ ≤ (a / m) * m ^ τ := mul_le_mul hRatio hLarge (inv_nonneg.mpr hq.le)
      (hq.le.trans hRatio)
  rw [hPow]
  calc
    m ^ τ = 1 * m ^ τ := (one_mul _).symm
    _ ≤ ((a / m) * m ^ τ) * m ^ τ :=
      mul_le_mul_of_nonneg_right hMul (Real.rpow_nonneg hm.le _)
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- An exact ordered-sector comparison transfers the lifted one-leg
operator estimates to a read on the original physical orbit. The ambient
chart may include every spectator, and its comparison is on the whole
coherent input. -/
theorem oneDate_shortFlight_exterior_ordered (read : Between H G)
    (legs : List (Op H × Op H)) (u : H.E) (v : G.E)
    {K A C : ℝ} (hK : 0 < K) (d N : ℕ)
    (hcount : (legs.length : ℝ) ≤ A * K ^ d) (hC : 0 ≤ C)
    (hLeg : ∀ leg ∈ legs, ‖leg.1‖ ≤ 1 ∧ ‖leg.2‖ ≤ 1 ∧
      ‖leg.1 - leg.2‖ ≤ C * (K ^ (N + d))⁻¹)
    (hOrbit : v = read ((legs.map Prod.fst).prod u))
    (hLocal : read ((legs.map Prod.snd).prod u) = 0) :
    ‖v‖ ≤ (‖read‖ * A * C * (K ^ N)⁻¹) * ‖u‖ := by
  let D : Op H := (legs.map Prod.fst).prod - (legs.map Prod.snd).prod
  have hD : ‖D‖ ≤ A * C * (K ^ N)⁻¹ :=
    ordered_flight_polynomial legs hK d N hcount hC hLeg
  have hRead : read (D u) = v := by
    change read ((legs.map Prod.fst).prod u - (legs.map Prod.snd).prod u) = v
    rw [map_sub, hLocal, sub_zero, hOrbit]
  calc
    _ = ‖read (D u)‖ := congrArg norm hRead.symm
    _ ≤ ‖read‖ * (A * C * (K ^ N)⁻¹ * ‖u‖) :=
      (read.le_opNorm _).trans (mul_le_mul_of_nonneg_left (D.le_of_opNorm_le hD _) (norm_nonneg _))
    _ = _ := by ring

/-- The exact windowed isometry has the short-flight exterior error of its
whole prewindow range plus the Fourier tail, multiplied by the actual
coefficient inverse norm. The estimate leaves the isometry and its exact
charge support intact. -/
theorem oneDate_window_polar_exterior {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (N : ℕ) :
    ∃ C ≥ 0, ∀ {K A σ e ε : ℝ}, 1 ≤ K → 0 < A → 0 < σ → K ^ δ ≤ A * σ → 0 ≤ ε →
      ∀ (read : Between x.H G) (V W : Iso H x.H) (P : Op H),
        (∀ u, W u = windowOp x e σ (V (P u))) →
        (∀ (t : ℝ) (y : Space3), |t| < ρ → ‖y‖ < ρ → ∀ u : H.E,
          ‖read (translation x (A • y) (x.F.free (-(A * c.length * t)) (V u)))‖ ≤ ε * ‖u‖) →
        ∀ u : H.E, ‖read (W u)‖ ≤
          (((∫ z, ‖windowKernel z‖) * ε + ‖read‖ * (C / K ^ N)) * ‖P‖) * ‖W u‖ := by
  obtain ⟨C, hC, hW⟩ := windowOp_read (E := G.E) x hδ hρ N
  refine ⟨C, hC, ?_⟩
  intro K A σ e ε hK hA hσ hScale hε read V W P hEq hShort u
  let L := (∫ z, ‖windowKernel z‖) * ε + ‖read‖ * (C / K ^ N)
  have hL : 0 ≤ L := by
    dsimp [L]
    exact add_nonneg (mul_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hε)
      (mul_nonneg (norm_nonneg _) (div_nonneg hC (pow_nonneg (zero_le_one.trans hK) _)))
  rw [hEq u]
  calc
    _ ≤ L * ‖V (P u)‖ :=
      hW hK hA hσ hScale read e (V (P u)) ε hε (fun t y ht hy => by
        rw [V.norm_map]
        exact hShort t y ht hy (P u))
    _ ≤ L * (‖P‖ * ‖u‖) := V.norm_map (P u) ▸
      mul_le_mul_of_nonneg_left (P.le_opNorm u) hL
    _ = _ := by rw [← hEq u, W.norm_map, mul_assoc]

end QG.Scalar.Laboratory
