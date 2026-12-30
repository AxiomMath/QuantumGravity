import QG.Scalar.Dynamics.Einstein.MarkedWords.FramePowers
import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeInterpolate

/-! True-energy powers of the cut frame and transfer of its centred charge. -/

noncomputable section
open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Spectral
open private cutFrame_symm_powers from QG.Scalar.Dynamics.Einstein.MarkedWords.FramePowers

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {L : ℕ → ℝ}

/-- The registered forward order transfers polynomial bounds on the cut frame
to each fixed power of the true energy. -/
theorem cutFrame_true_powers {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (w : Field x) (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (orders : QG.Scalar.Integration.RegisteredCutOrders x) (hL : Tendsto L atTop atTop)
    {y : ℕ → Amp} (hy : CentreMoments c L y)
    {v : ℕ → x.H.E} (hv : JointColumn (S.jointEnergy c.hbar 1) L v) :
    PolynomialColumn x.D.energy L (fun n => cutFrame w (L n) (y n) (v n)) := by
  intro m
  obtain ⟨a, hSource⟩ := cutFrame_symm_powers w hx hF hL hy hv m
  obtain ⟨C, hC, hForward⟩ := orders.forward m (Nat.cast_nonneg m)
  refine ⟨a + 1, ?_⟩
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hL.eventually_ge_atTop C, hSource]
    with n hLn hLarge hGraph
  obtain ⟨z, hz, hzn⟩ := hGraph
  obtain ⟨q, hq, hqn⟩ := hForward _ _ hz
  rw [x.J.apply_symm_apply] at hq
  refine ⟨q, hq, hqn.trans ((mul_le_mul_of_nonneg_left hzn hC).trans ?_)⟩
  rw [Real.rpow_add (zero_lt_one.trans_le hLn), Real.rpow_one, mul_comm ((L n)^a)]
  exact mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg (zero_le_one.trans hLn) _)

/-- A rapidly close comparison column supplies the same centred charge bound
up to an inverse dilation error, uniformly over centres of size at most L². -/
theorem charge_of_rapid {u v : ℕ → x.H.E} (hL : Tendsto L atTop atTop)
    (hPoly : PolynomialColumn x.D.energy L u)
    (hNear : ∀ p > (0 : ℝ), ∀ᶠ n in atTop, ‖u n - v n‖ ≤ L n ^ (-p)) :
    ∀ᶠ n in atTop, ∀ (C : Four) (M : ℝ), ‖C‖ ≤ (L n)^2 →
      Radiation.CenteredChargeBound x C (v n) M →
      Radiation.CenteredChargeBound x C (u n) (M + (L n)⁻¹) := by
  obtain ⟨a, hPower⟩ := hPoly 8
  let s := max 1 a
  let b := 2 + s
  have hs : 1 ≤ s := le_max_left _ _
  have ha : a ≤ s := le_max_right _ _
  have hb : 2 ≤ b := by dsimp only [b]; linarith
  have hk : 0 < b + 2 := by linarith
  filter_upwards [hL.eventually_ge_atTop (4 : ℝ), hPower, hNear (b + 2) hk]
    with n hFour hHigh hDiff
  let l := L n
  have hl : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 4).trans hFour
  have hlp := zero_lt_one.trans_le hl
  let U := l^b
  have hU : 1 ≤ U := Real.one_le_rpow hl (by linarith)
  have hCap : l^2 ≤ U := by
    rw [← Real.rpow_natCast l]
    exact Real.rpow_le_rpow_of_exponent_le hl (by simpa using hb)
  have hLowPrice : 2 * U * l^(-(b + 2)) = 2 * l^(-2 : ℝ) := by
    dsimp only [U]
    rw [mul_assoc, ← Real.rpow_add hlp, show b + -(b + 2) = (-2 : ℝ) by ring]
  have hHighPrice : 2 * U^(-(7 : ℝ)) * l^a ≤ 2 * l^(-2 : ℝ) := by
    dsimp only [U]
    rw [mul_assoc, ← Real.rpow_mul hlp.le, ← Real.rpow_add hlp]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.rpow_le_rpow_of_exponent_le hl
    dsimp only [b]
    linarith
  have hTotalPrice : 4 * l^(-2 : ℝ) ≤ l⁻¹ := by
    calc
      _ ≤ l * l^(-2 : ℝ) :=
        mul_le_mul_of_nonneg_right hFour (Real.rpow_nonneg hlp.le _)
      _ = _ := by
        nth_rw 1 [← Real.rpow_one l]
        rw [← Real.rpow_add hlp, show 1 + (-2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  intro C M hC hRef
  refine (Radiation.centeredCharge_of_eighth_compare hU (hC.trans hCap) hDiff hHigh hRef).mono ?_
  change 2 * U * l^(-(b + 2)) + M + 2 * U^(-(7 : ℝ)) * l^a ≤ M + l⁻¹
  rw [hLowPrice]
  calc
    _ ≤ 2 * l^(-2 : ℝ) + M + 2 * l^(-2 : ℝ) := add_le_add le_rfl hHighPrice
    _ = M + 4 * l^(-2 : ℝ) := by ring
    _ ≤ _ := add_le_add le_rfl hTotalPrice

end QG.Scalar.Dynamics.Einstein
