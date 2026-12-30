import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountEntrance
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonLastKickCentered

/-! The joint energy and number bound for the displacement-compensated
closing kick after removal of its exact scalar phase. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_annular_budget_bounds from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private freePrice_nat from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private radial_shear_ceiling_subpower from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOpening

variable {H : Hilbert} {c : Constants}

private theorem closing_joint_motion_sum {k a s y : ℝ} (hk : 0 ≤ k)
    (ha : 0 ≤ a) (hy : 0 ≤ y) :
    (k*a)*Real.exp 1*y + (k*s)*Real.exp 1*(Real.exp 1*y) ≤
      (Real.exp 2*k)*(a+s)*y := by
  have hExp : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  have hExp₂ : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
    rw [← Real.exp_add, show (1 : ℝ)+1 = 2 by norm_num]
  calc
    _ ≤ (k*a)*Real.exp 2*y + (k*s)*Real.exp 1*(Real.exp 1*y) :=
      add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hExp (mul_nonneg hk ha)) hy) le_rfl
    _ = _ := by rw [← hExp₂]; ring

set_option maxHeartbeats 950000 in
/-- On the full joint graph with one additional input order, the compensated
kick minus identity is bounded by a subpower factor times the sum of the
signed Wick strength in absolute value and the quadratic drift scale. -/
theorem rareReturn_closing_lastKick_joint_move (A : Shear c) (S : Sectors H)
    {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) (m : ℕ) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ ∀ᶠ L in atTop,
      ∀ (B : WhiteBasis) {q : Amp}, Amplitude q →
        (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift q) k = 0) →
        ‖shift q‖ ≤ L*N → ∀ {b : ℝ}, |L*b| ≤ 1 → ∀ {v y : H.E},
          Graph ((S.jointEnergy c.hbar 1).power ((m+1 : ℕ) : ℝ)) v y →
          let a := wave (1/c.hbar) (b^3 * (A.form (shift q)).r)
          let w := A.W S B (-((b : ℂ) • q)) (S.displacement ((b : ℂ) • q) (S.scaling L v))
          (S.jointEnergy c.hbar 1).graphBound m
            (a⁻¹ • (S.scaling L).symm w - v) (G L*(|b|+L*b^2)*‖y‖) := by
  obtain ⟨Cq, hCq, hQuad⟩ := relativeEntry_annular_quadratic_jointGraph A S hδ hM
  obtain ⟨Cd, hCd, hDrift⟩ := rareReturn_annular_drift A hδ hM
  obtain ⟨Cl, hCl, hLinear⟩ := relativeEntry_annular_comoving_joint_displacement S c.quantum
  let τ := 1/c.hbar
  let K := 2*(2+2/δ+(4*Real.pi/3)+2*(1+M))
  let n := 2*(m+3)+5
  let C := (Cq m+Cq (m+1))*N*|τ| + Cl m*3*Cd*|τ| *N^2
  let ell := rareReturn_annularLog δ
  let k (L : ℝ) := C*(K*ell L)^n
  have hK : 1 ≤ K := by
    dsimp only [K]
    linarith [show 0 ≤ 2/δ by positivity, Real.pi_pos]
  have hC : 0 ≤ C := by dsimp [C]; positivity [hCq m, hCq (m+1), hCl m]
  have hEll (L : ℝ) : 1 ≤ ell L := le_max_left _ _
  have hZ (L : ℝ) : 1 ≤ K*ell L := one_le_mul_of_one_le_of_one_le hK (hEll L)
  have hk (L : ℝ) : 0 ≤ k L := mul_nonneg hC (pow_nonneg (zero_le_one.trans (hZ L)) _)
  have hEllG : subpower atTop id ell 0 := by
    simpa only [ell, one_mul, max_eq_right (hEll _)] using
      (radial_shear_ceiling_subpower (B := 1) (by norm_num) hδ)
  have hkG : subpower atTop id k 0 := radialSubpower_mul (radialSubpower_const _) <|
    freePrice_nat (radialSubpower_mul (radialSubpower_const _) hEllG)
      (fun L => zero_le_one.trans (hZ L)) n
  refine ⟨fun L => Real.exp 2 * k L,
    radialSubpower_mul (radialSubpower_const _) hkG, ?_⟩
  filter_upwards [hkG 1 zero_lt_one, eventually_ge_atTop (1 : ℝ)] with L hkL hL
  intro B q hq hBand hNorm b hb v y hy a w
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hkL' : k L ≤ L := by
    simpa only [abs_of_nonneg (hk L), id_eq, zero_add, Real.rpow_one] using hkL
  have hSmall : L*|b| ≤ 1 := by simpa only [abs_mul, abs_of_pos hLp] using hb
  let s := L*b^2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hsB : s ≤ |b| := by
    dsimp [s]
    rw [← sq_abs b, pow_two, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hSmall (abs_nonneg _)).trans_eq (one_mul _)
  have hkb : k L*|b| ≤ 1 := (mul_le_mul_of_nonneg_right hkL' (abs_nonneg _)).trans hSmall
  have hks : k L*s ≤ 1 := (mul_le_mul_of_nonneg_left hsB (hk L)).trans hkb
  let ellL := ell L
  let r := δ/(2*ellL)
  let R := 2*(1+M)*ellL
  let Q := A.form (shift q)
  let P := Q.quadraticPart.pullback (dilationFrame hLp)
  let cost (j : ℕ) := Cq j * ((1+R)^(j+1) * (1+r^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3)*(R+1)^3) * R / (L*Real.sqrt (r^3)) * ‖shift q‖
  have hr : 0 < r := by dsimp [r]; positivity [zero_lt_one.trans_le (hEll L)]
  have hR : 0 ≤ R := by dsimp [R]; positivity [zero_le_one.trans (hEll L)]
  let E := S.jointEnergy c.hbar 1
  have hE := S.joint_nonnegative c.quantum zero_le_one
  have hControl : P.GraphControl S B E cost := hQuad hLp _ B hBand
  have hPrice (j : ℕ) (hj : j ≤ m+1) (hCj : Cq j ≤ Cq m+Cq (m+1)) :
      cost j * |τ| ≤ k L := by
    have hWeight := (response_annular_budget_bounds hδ hM (hEll L) j).1
    let W := ((1+R)^(j+1) * (1+r^(-1/2 : ℝ)))^2 *
      Real.sqrt ((4*Real.pi/3)*(R+1)^3) * R / Real.sqrt (r^3)
    change W ≤ (K*ell L)^(2*(j+2)+5) at hWeight
    have hW : 0 ≤ W := by dsimp [W]; positivity
    have hExponent : 2*(j+2)+5 ≤ n := by dsimp only [n]; omega
    have hW' : W ≤ (K*ell L)^n := hWeight.trans (pow_le_pow_right₀ (hZ L) hExponent)
    have hN' : ‖shift q‖/L ≤ N :=
      (div_le_iff₀ hLp).mpr (by simpa only [mul_comm] using hNorm)
    have hCsum : 0 ≤ Cq m+Cq (m+1) := add_nonneg (hCq m).le (hCq (m+1)).le
    have hCW : Cq j * W ≤ (Cq m+Cq (m+1))*(K*ell L)^n :=
      mul_le_mul hCj hW' hW hCsum
    have hCW₀ : 0 ≤ (Cq m+Cq (m+1))*(K*ell L)^n :=
      mul_nonneg hCsum (pow_nonneg (zero_le_one.trans (hZ L)) n)
    have hC' : (Cq m+Cq (m+1))*N*|τ| ≤ C := by
      dsimp only [C]
      exact le_add_of_nonneg_right (by positivity [hCl m, hCd])
    calc
      cost j * |τ| = Cq j * W * (‖shift q‖/L) * |τ| := by
        dsimp only [cost, W]
        field_simp [hLp.ne', (Real.sqrt_pos.2 (pow_pos hr _)).ne']
      _ ≤ (Cq m+Cq (m+1))*(K*ell L)^n*N*|τ| := mul_le_mul_of_nonneg_right
        (mul_le_mul hCW hN' (div_nonneg (norm_nonneg _) hLp.le) hCW₀) (abs_nonneg τ)
      _ = ((Cq m+Cq (m+1))*N*|τ|)*(K*ell L)^n := by ring
      _ ≤ k L := mul_le_mul_of_nonneg_right hC' (pow_nonneg (zero_le_one.trans (hZ L)) n)
  let t := τ*b
  let u := P.action S B t v
  let d := Q.drift τ
  obtain ⟨hd, hdN⟩ := (hDrift hLp (shift q) B hBand τ 0).1
  have hd' : ∀ᵐ k ∂volume, ¬(r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) → frameRep d k = 0 := by
    simpa only [d, Q, show r/L = δ/(2*L*ellL) by dsimp [r]; ring, ellL, ell] using hd
  let D := Cl m * ((1+R)^(m+1) * (1+r^(-3/4 : ℝ))) * ‖d‖
  have hD : D*b^2 ≤ k L*s := by
    have hNormD : ‖d‖ ≤ 3*Cd*|τ| *L*N^2*ellL^4 := by
      change ‖d‖ ≤ 3 * (Cd * ellL^4 / L) * |τ| * ‖shift q‖^2 at hdN
      refine hdN.trans ?_
      calc
        _ ≤ 3 * (Cd*ellL^4/L) * |τ| * (L*N)^2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hNorm _) (by positivity [hCd, hLp])
        _ = _ := by field_simp [hLp.ne']
    have hWeight := (response_annular_budget_bounds hδ hM (hEll L) m).2
    change (1+R)^(m+1) * (1+r^(-3/4 : ℝ)) * ellL^4 ≤ (K*ell L)^(m+6) at hWeight
    have hWeight' : (1+R)^(m+1) * (1+r^(-3/4 : ℝ)) * ellL^4 ≤ (K*ell L)^n :=
      hWeight.trans (pow_le_pow_right₀ (hZ L) (by dsimp [n]; omega))
    calc
      D*b^2 ≤ Cl m * ((1+R)^(m+1) * (1+r^(-3/4 : ℝ))) *
          (3*Cd*|τ| *L*N^2*ellL^4)*b^2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hNormD (by positivity [hCl m, hR, hr.le])) (sq_nonneg b)
      _ = (Cl m*3*Cd*|τ| *N^2) * ((1+R)^(m+1) * (1+r^(-3/4 : ℝ)) * ellL^4)*s := by
        dsimp only [s]
        ring
      _ ≤ k L*s := by
        have hDriftCost : Cl m*3*Cd*|τ| *N^2 ≤ C := by
          dsimp only [C]
          exact le_add_of_nonneg_left (by positivity [hCq m, hCq (m+1)])
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hDriftCost hWeight' (by positivity [hR, hr.le, zero_le_one.trans (hEll L)]) hC) hs
  have hTime (j : ℕ) (hj : j ≤ m+1) (hCj : Cq j ≤ Cq m+Cq (m+1)) :
      cost j*|t| ≤ k L*|b| := by
    rw [show t = τ*b from rfl, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hPrice j hj hCj) (abs_nonneg _)
  have hQm := hTime m (Nat.le_succ _) (le_add_of_nonneg_right (hCq _).le)
  have hQs := hTime (m+1) le_rfl (le_add_of_nonneg_left (hCq _).le)
  obtain ⟨z₁, hz₁, hz₁N⟩ := hControl.action_sub_bound hE m t hy
  obtain ⟨z₂, hz₂, hz₂N⟩ := hControl.action_bound hE (m+1) t hy
  obtain ⟨z₃, hz₃, hz₃N⟩ := hLinear B hLp hr hR d hd' m (b^2) hz₂
  let V := (S.scaling L).symm
  let U := V (S.M (b^2 • d) (S.scaling L u))
  change Graph (E.power m) (u-v) z₁ at hz₁
  change Graph (E.power m) (U-u) z₃ at hz₃
  have hEq : V w = a • U := by
    simpa only [w, V, a, U, u, t, d, Q, P, τ, neg_div, neg_neg] using
      (rareReturn_closing_lastKick_centered A S B hLp hq b v)
  have ha : a ≠ 0 := by dsimp [a, wave]; exact Complex.exp_ne_zero _
  change E.graphBound m (a⁻¹ • V w - v) _
  rw [hEq, smul_smul, inv_mul_cancel₀ ha, one_smul]
  refine ⟨z₁+z₃, ?_, ?_⟩
  · rw [show U-v = (u-v)+(U-u) by abel]
    exact graphMem.mpr ((E.power m).graph.add_mem (graphMem.mp hz₁) (graphMem.mp hz₃))
  change ‖z₁‖ ≤ |t| *Real.exp (cost m*|t|)*cost m*‖y‖ at hz₁N
  change ‖z₂‖ ≤ Real.exp (cost (m+1)*|t|)*‖y‖ at hz₂N
  change ‖z₃‖ ≤ |b^2| *Real.exp (D*|b^2|)*D*‖z₂‖ at hz₃N
  rw [abs_of_nonneg (sq_nonneg b)] at hz₃N
  have h₁ : ‖z₁‖ ≤ (k L*|b|)*Real.exp 1*‖y‖ := by
    refine hz₁N.trans ?_
    rw [show |t| *Real.exp (cost m*|t|)*cost m = (cost m*|t|)*Real.exp (cost m*|t|) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hQm (Real.exp_le_exp.mpr (hQm.trans hkb))
      (Real.exp_nonneg _) (mul_nonneg (hk L) (abs_nonneg _))) (norm_nonneg _)
  have h₂ := hz₂N.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (hQs.trans hkb)) (norm_nonneg _))
  have h₃ : ‖z₃‖ ≤ (k L*s)*Real.exp 1*(Real.exp 1*‖y‖) := by
    refine hz₃N.trans ?_
    rw [show b^2*Real.exp (D*b^2)*D = (D*b^2)*Real.exp (D*b^2) by ring]
    exact mul_le_mul (mul_le_mul hD (Real.exp_le_exp.mpr (hD.trans hks))
      (Real.exp_nonneg _) (mul_nonneg (hk L) hs)) h₂ (norm_nonneg _) (by positivity [hk L])
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₃).trans
    (closing_joint_motion_sum (s := s) (hk L) (abs_nonneg b) (norm_nonneg y)))

end QG.Scalar.Fields
