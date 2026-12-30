import QG.Scalar.Integration.Calibration.QuadraticEnergyDifference
import QG.Scalar.Fields.Transfers.MovingEnergyDilation
import QG.Scalar.Fields.Returns.Closing.RareReturnWickComoving

/-! Polynomial comoving graph control for the centered selected Wick factor. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private shiftedConjugate shiftedConjugate_eq thirdEnergyDifference
  from QG.Scalar.Integration.Calibration.QuadraticEnergyIteration

variable {H : Hilbert} {c : Constants}

private theorem selected_energyGraph_dilation (S : Sectors H) {L : ℝ} (hL : 0 < L)
    (v w : H.E) :
    let A := (S.fock c.hbar).energy
    let U := S.scaling L
    Graph A.operator v w ↔ Graph A.operator (U v) (U ((L⁻¹ : ℝ) • w)) := by
  intro A U
  let k (t : ℝ) := L * t
  have hk : Measurable k := measurable_const.mul measurable_id
  have hLaw (u : H.E) : A.law (U.symm u) = (marginal A hk).spectral.law u :=
    moving_free_energy_dilation_law c S hL u
  have hg := transferGraph hLaw freqMeas (U v) (U w)
  rw [U.symm_apply_apply, U.symm_apply_apply, marginalGraph A hk freqMeas] at hg
  have hs := scaledGraph A hL.ne' (U v) (U ((L⁻¹ : ℝ) • w))
  have he : (L : ℂ) • U ((L⁻¹ : ℝ) • w) = U w := by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul, Complex.coe_smul, smul_inv_smul₀ hL.ne']
  rw [he] at hs
  exact hg.symm.trans hs

private theorem selected_powerOne_dilation (S : Sectors H) {L : ℝ} (hL : 0 < L)
    (v w : H.E) :
    let A := (S.fock c.hbar).energy
    let U := S.scaling L
    Graph (A.power 1) v w →
      Graph (A.power 1) (U v) (U ((L⁻¹ : ℝ) • w + (1 - L⁻¹ : ℝ) • v)) := by
  intro A U hv
  have h₁ : Graph A.operator v (w - v) := (powerOne A v _).mp (by rwa [sub_add_cancel])
  have h₂ := (selected_energyGraph_dilation (c := c) S hL v (w - v)).mp h₁
  have h₃ := (powerOne A (U v) _).mpr h₂
  rw [← map_add] at h₃
  convert h₃ using 2
  module

/-- The exact pullback of the physical shear retains scalar third differences
of the first shifted comoving energy. -/
theorem selected_pullback_thirdScalar (E : Shear c) (S : Sectors H) (B : WhiteBasis)
    {L : ℝ} (hL : 0 < L) (d : realFrameSpace) {K₀ K : ℕ → ℝ}
    (hPhys : (E.form d).quadraticPart.GraphControl S B (S.fock c.hbar).energy K₀)
    (hCom : ((E.form d).quadraticPart.pullback (dilationFrame hL)).GraphControl
      S B (S.fock c.hbar).energy K) (r s : ℝ) :
    let A := (S.fock c.hbar).energy
    let Q := (E.form d).quadraticPart.pullback (dilationFrame hL)
    ∃ z : ℂ, ∀ v ∈ (A.power 1).domain, thirdEnergyDifference A (Q.action S B) r s v = z • v := by
  intro A Q
  let U := S.scaling L
  let P := (E.form d).quadraticPart
  let V := Q.action S B
  let W := P.action S B
  have hInter (t : ℝ) (v : H.E) : W t (U v) = U (V t v) :=
    U.symm_apply_eq.mp (P.action_pullback_dilation S B hL t v)
  obtain ⟨z, hz⟩ := wickEnergy_thirdScalar S B E d hPhys r s
  refine ⟨(L : ℂ) * z, fun v hv => ?_⟩
  have hu : U v ∈ (A.power 1).domain := by
    obtain ⟨y, hy⟩ := graphExists.mp hv
    exact (selected_powerOne_dilation (c := c) S hL v y hy).choose
  have hShift (t : ℝ) :
      U.symm (shiftedConjugate A W t (U v)) =
        (L⁻¹ : ℝ) • shiftedConjugate A V t v + (1 - L⁻¹ : ℝ) • v := by
    obtain ⟨y, hy⟩ := graphExists.mp hv
    obtain ⟨b, hb, _⟩ := hCom.action_bound (S.energyScale c.quantum).nonnegative 1 t
      (by simpa only [Nat.cast_one] using hy)
    have hb' : Graph (A.power 1) (V t v) b := by simpa only [Nat.cast_one] using hb
    have he := selected_powerOne_dilation (c := c) S hL (V t v) b hb'
    change Graph (A.power 1) (U (V t v)) _ at he
    rw [← hInter] at he
    rw [shiftedConjugate_eq A W he, hInter, U.symm_apply_apply, shiftedConjugate_eq A V hb',
      map_add]
    have hCancel : V (-t) (V t v) = v := by
      change Q.action S B (-t) (Q.action S B t v) = v
      rw [Q.group S B, neg_add_cancel, Q.action_zero S B]
    simp only [← Complex.coe_smul, map_smul, hCancel]
  have hEq : U.symm (thirdEnergyDifference A W r s (U v)) =
      (L⁻¹ : ℝ) • thirdEnergyDifference A V r s v := by
    unfold thirdEnergyDifference
    simp only [map_sub, map_add, ← Complex.coe_smul, map_smul]
    simp only [hShift, Complex.coe_smul]
    module
  have h := hz (U v) hu
  change thirdEnergyDifference A W r s (U v) = z • U v at h
  rw [h, map_smul, U.symm_apply_apply] at hEq
  calc
    thirdEnergyDifference A V r s v =
        (L : ℝ) • ((L⁻¹ : ℝ) • thirdEnergyDifference A V r s v) :=
      (smul_inv_smul₀ hL.ne' _).symm
    _ = ((L : ℂ) * z) • v := by rw [← hEq, ← Complex.coe_smul, mul_smul]

private theorem selected_annular_cost (m : ℕ) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ D > (0 : ℝ), ∀ h : ℝ, 1 ≤ h →
      let r := δ / (2 * h)
      let R := 2 * (1 + M) * h
      ((1 + R) ^ (m+1) * (1 + r ^ (-1/2 : ℝ))) ^ 2 *
        Real.sqrt ((4 * Real.pi / 3) * (R + 1) ^ 3) * R * (Real.sqrt (r ^ 3))⁻¹ ≤
          D * h ^ (2*m+9) := by
  let a := 2 * (1 + M)
  let b := 2 / δ
  let d := 4 * Real.pi / 3
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hd : 0 < d := by positivity [Real.pi_pos]
  refine ⟨((1+a) ^ (m+1) * (1+Real.sqrt b)) ^ 2 *
    (Real.sqrt d * (1+a)^2) * a * (b * Real.sqrt b), by positivity, ?_⟩
  intro h hh r R
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  have hs : Real.sqrt h ≤ h := Real.sqrt_le_self_iff.mpr (Or.inr hh)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hR : 0 ≤ R := by change 0 ≤ a*h; positivity
  have hrInv : r⁻¹ = b*h := by
    dsimp only [r, b]
    rw [inv_div]
    ring
  have hR₁ : 1 + R ≤ (1+a)*h := by change 1 + a*h ≤ _; rw [add_mul, one_mul]; linarith
  have hRoot : 1 + r ^ (-1/2 : ℝ) ≤ (1 + Real.sqrt b) * h := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hr.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, hrInv, Real.sqrt_mul hb.le, add_mul, one_mul]
    exact add_le_add hh (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _))
  have hOut : Real.sqrt (d * (R+1)^3) ≤ (Real.sqrt d * (1+a)^2) * h^2 := by
    rw [Real.sqrt_mul hd.le, mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩) (by positivity)
    rw [← pow_mul]
    calc
      (R+1)^3 ≤ ((1+a)*h)^3 := by gcongr; rwa [add_comm]
      _ ≤ ((1+a)*h)^(2*2) := pow_le_pow_right₀ (by linarith [hR₁]) (by decide)
  have hInv : (Real.sqrt (r^3))⁻¹ ≤ (b * Real.sqrt b) * h^2 := by
    rw [← Real.sqrt_inv, ← inv_pow, hrInv, show (b*h)^3 = (b*h)^2 * (b*h) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul hb.le]
    calc
      _ ≤ (b*h) * (Real.sqrt b * h) := by gcongr
      _ = _ := by ring
  change ((1 + R) ^ (m+1) * (1 + r ^ (-1/2 : ℝ))) ^ 2 *
    Real.sqrt (d * (R + 1) ^ 3) * (a*h) * (Real.sqrt (r ^ 3))⁻¹ ≤ _
  calc
    _ ≤ (((1+a)*h)^(m+1) * ((1+Real.sqrt b)*h))^2 *
        ((Real.sqrt d * (1+a)^2) * h^2) * (a*h) * ((b * Real.sqrt b) * h^2) := by
      gcongr
    _ = _ := by
      simp only [show 2*m+9 = m*2 + 9 by omega, pow_add, pow_mul, mul_pow]
      ring

/-- On each fixed graph, the annular Wick factor has a power of the
annular logarithm uniformly over positive lengths and all labels with
`‖shift g‖ ≤ L * N`. -/
theorem selected_annular_quadratic_powerPolynomial (E : Shear c) (S : Sectors H)
    (B : WhiteBasis) {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ} (hL : 0 < L) {g : Amp},
      Amplitude g → Amplitude (weightAmp (labelWeight 0) g) →
      (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift g) k = 0) →
      ‖shift g‖ ≤ L * N → ∀ {v w : H.E}, Graph ((S.fock c.hbar).energy.power m) v w →
      (S.fock c.hbar).energy.graphBound m
        (((E.form (shift g)).quadraticPart.pullback (dilationFrame hL)).action S B (-1 / c.hbar) v)
        (C * rareReturn_annularLog δ L ^ (3*m*(2*m+9)) * ‖w‖) := by
  let A := (S.fock c.hbar).energy
  let τ : ℝ := -1 / c.hbar
  obtain ⟨C, hC, hGraph⟩ := rareReturn_annular_quadratic_graphControl E S hδ hM
  obtain ⟨_, _, hPhysical⟩ := E.quadratic_graphControl S B (S.energyScale c.quantum)
  choose D hD hCost using fun j => selected_annular_cost j hδ hM
  let F := ∑ j ∈ Finset.range (m+1), C j * D j * N
  have hF : 0 ≤ F := Finset.sum_nonneg fun j _ => by positivity [hC j, hD j]
  let T := 3 * (1 + F) * |τ| + 5
  refine ⟨(4 * T^3 * Real.exp 2)^m, by dsimp only [T]; positivity, ?_⟩
  intro L hL g hg hgW hAnn hSize v w hv
  let h := rareReturn_annularLog δ L
  let r := δ / (2*h)
  let R := 2*(1+M)*h
  let K (j : ℕ) := C j * ((1+R)^(j+1) * (1+r^(-1/2 : ℝ)))^2 *
    Real.sqrt ((4*Real.pi/3) * (R+1)^3) * R / (L * Real.sqrt (r^3)) * ‖shift g‖
  let Q := (E.form (shift g)).quadraticPart.pullback (dilationFrame hL)
  have hh : 1 ≤ h := le_max_left _ _
  have hh₀ := zero_lt_one.trans_le hh
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hK : Q.GraphControl S B A K := hGraph hL (shift g) B hAnn
  obtain ⟨z, hz, hzN⟩ := wickPowerPolynomial_of_scalarThirdDifference S B Q
    (S.energyScale c.quantum).nonnegative hK
    (selected_pullback_thirdScalar E S B hL (shift g) (hPhysical g hg hgW) hK) m τ hv
  refine ⟨z, hz, hzN.trans ?_⟩
  let n := 2*m+9
  have hOne : 1 ≤ h^n := one_le_pow₀ hh
  have hSize' : ‖shift g‖ / L ≤ N := (div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hSize)
  have hTerm (j : ℕ) (hj : j ∈ Finset.range (m+1)) : K j ≤ (C j * D j * N) * h^n := by
    have hExponent : 2*j+9 ≤ n := by dsimp only [n]; have := Finset.mem_range.mp hj; omega
    have hB := (hCost j h hh).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hh hExponent) (hD j).le)
    calc
      K j = C j * (((1+R)^(j+1) * (1+r^(-1/2 : ℝ)))^2 *
          Real.sqrt ((4*Real.pi/3) * (R+1)^3) * R * (Real.sqrt (r^3))⁻¹) * (‖shift g‖ / L) := by
        dsimp only [K]
        rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
        ring
      _ ≤ C j * (D j * h^n) * N :=
        mul_le_mul (mul_le_mul_of_nonneg_left hB (hC j).le) hSize'
          (div_nonneg (norm_nonneg _) hL.le) (by positivity [hC j, hD j])
      _ = _ := by ring
  have hSum : (∑ j ∈ Finset.range (m+1), K j) ≤ F * h^n := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hTerm
  have hBase : 3 * (1 + ∑ j ∈ Finset.range (m+1), K j) * |τ| + 5 ≤ T * h^n := by
    calc
      _ ≤ 3 * ((1 + F) * h^n) * |τ| + 5 * h^n := by
        gcongr
        · rw [add_mul, one_mul]
          exact add_le_add hOne hSum
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne (by norm_num : 0 ≤ (5 : ℝ))
      _ = _ := by dsimp only [T]; ring
  have hSum₀ : 0 ≤ ∑ j ∈ Finset.range (m+1), K j := Finset.sum_nonneg fun j _ => hK.nonneg j
  calc
    _ ≤ (4 * (T * h^n)^3 * Real.exp 2)^m * ‖w‖ := by gcongr
    _ = _ := by
      rw [mul_pow (T : ℝ), ← pow_mul, show 4 * (T^3 * h^(n*3)) * Real.exp 2 =
        (4*T^3*Real.exp 2)*h^(n*3) by ring, mul_pow, ← pow_mul]
      congr 3
      ring

end QG.Scalar.Integration
