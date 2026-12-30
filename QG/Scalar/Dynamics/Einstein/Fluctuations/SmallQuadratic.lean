import QG.Scalar.Laboratory.Communication.WorkingSpace.PhysicalPlaneCost
import QG.Scalar.Measurements.Area.Modular.AreaWickQuadraticGraph
import QG.Scalar.Integration.Calibration.QuadraticEnergyDifference

/-! Bounded-time quadratic propagation on the physical free-energy powers. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Removal Fields QG.Spectral
open QG.Scalar.Measurements.Laboratory (firstLeg_physical_costPlane)
open QG.Scalar.Integration (wickEnergy_thirdScalar wickPowerPolynomial_of_scalarThirdDifference)
open private integral_firstLeg from QG.Boson.Removal.Spin
open private areaAmp_component_sq_le areaWick_costPlane_memLp
  from QG.Scalar.Measurements.Area.Modular.AreaWickQuadraticGraph

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {H : Hilbert} {c : Constants}

private def physicalQuadraticLoad (C : ℕ → ℝ) (L : ℝ) (f : Amp) (m : ℕ) : ℝ :=
  C m * Real.sqrt ((1 + Real.log L)^(2*(m+1)+5)) *
    normAmp (weightAmp (labelWeight (2*(m+1)+1)) f)

private theorem physical_energy_quadratic_realizes (A : Shear c) (S : Sectors H) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧
      ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      ∀ m, Realizes S (graphInverse (S.fock c.hbar).energy) m
        (fun u v => (A.A (shift (dilate L f)) (v-u) (v-u) : ℂ)) (physicalQuadraticLoad C L f m) := by
  have hE := S.energyScale c.quantum
  obtain ⟨s, hs, hw⟩ := hE.inverse
  let G := graphInverse (S.fock c.hbar).energy
  choose C hC hReal using fun m => realizes_weighted_plane S c.quantum hs G
    (graphInverse_self hE.nonnegative) hw m
  obtain ⟨J, K, hJ, hMeas, _, hKernel, _, hZero, hEval⟩ := rareReturn_supported_shear A
  let D (m : ℕ) : ℝ := 24576 * Real.pi * J^2 * (16 * (2 : ℝ)^(4*m) * (4+(2*m+5 : ℕ))^(2*m+5))
  have hD (m : ℕ) : 0 < D m := by dsimp [D]; positivity [Real.pi_pos]
  let n : ℝ := Fintype.card (Spins 3)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun m => 2 * n * C m * Real.sqrt (D (m+1)), fun m => by positivity [hC m, hD (m+1)], ?_⟩
  intro L hL f hf hfW m
  let d := shift (dilate L f)
  have hL₀ := zero_lt_one.trans_le hL
  let a := dilate L⁻¹ (frameRep d)
  have ha : Amplitude a := dilate_valid (inv_pos.mpr hL₀) (frameRep_real d).1
  let F (i : Spins 3) := firstLeg (i 0) (fun k => K k i) (frameRep d)
  let W (i : Spins 3) (u v : realFrameSpace) : ℂ := ((∫ p, F i p * frameRep u p.1 (i 1) *
    frameRep v p.2 (i 2)).re : ℂ)
  have hSum (u v : realFrameSpace) : (∑ i, W i u v) = (A.A d u v : ℂ) := by
    rw [hEval, Complex.re_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [W, F, integral_firstLeg]
  let R := Real.sqrt (D (m+1)) * Real.sqrt ((1 + Real.log L)^(2*(m+1)+5))
  let M := normAmp (weightAmp (labelWeight (2*(m+1)+1)) f)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  obtain ⟨hAWeight, hAWeightNorm⟩ := QG.Scalar.Laboratory.areaWick_comoving_shift_labelWeight hL₀ hf _ (hfW (2*(m+1)+1))
  have hR₂ : R^2 = D (m+1) * (1 + Real.log L)^(2*(m+1)+5) := by
    dsimp only [R]
    rw [mul_pow, Real.sq_sqrt (hD _).le, Real.sq_sqrt (by positivity [Real.log_nonneg hL])]
  have hW (i : Spins 3) : Realizes S G m
      (fun u v => W i u u + -2 * W i u v + W i v v) (C m * (2 * R * M)) := by
    obtain ⟨hi, hb⟩ := QG.Scalar.Laboratory.areaWick_outgoing_removal_bound A.cut hJ.le hMeas hKernel hZero
      hL ha (m+1) hAWeight i
    obtain ⟨hCost, hPrice⟩ := firstLeg_physical_costPlane hL (m+1) (i 0) (hMeas i) (frameRep_real d).1 hi
    refine hReal m (i 1) (i 2) (F i) (2*R*M) (by positivity) ?_ hCost ?_
    · exact areaWick_costPlane_memLp (firstLeg_meas _ (hMeas i) (frameRep_real d).1) hCost
    · refine hPrice.trans ((mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans ?_)
      rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hL₀.ne'), ← hR₂]
      have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hAWeightNorm 2
      refine (mul_le_mul_of_nonneg_left ((areaAmp_component_sq_le hAWeight (i 0)).trans hSq)
        (sq_nonneg R)).trans_eq ?_
      dsimp only [M]
      ring
  have h := realizes_sum (fun i : Spins 3 => hW i)
  have hSymbol (u v : realFrameSpace) :
      (∑ i, (W i u u + -2 * W i u v + W i v v)) = (A.A d (v-u) (v-u) : ℂ) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSum, map_sub, sub_apply]
    rw [A.swap₂ d v u]
    push_cast
    ring
  simp only [hSymbol, Finset.sum_const, nsmul_eq_mul] at h
  change Realizes S G m _ (n * (C m * (2 * R * M))) at h
  convert h using 1
  unfold physicalQuadraticLoad R M
  ring

private theorem physical_energy_quadratic_control (A : Shear c) (S : Sectors H) (B : WhiteBasis) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧
      ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
        (A.form (shift (dilate L f))).quadraticPart.GraphControl S B (S.fock c.hbar).energy
          (fun m => 3 * physicalQuadraticLoad C L f m) := by
  have hE := S.energyScale c.quantum
  obtain ⟨C, hC, hReal⟩ := physical_energy_quadratic_realizes A S
  refine ⟨C, hC, fun {L} hL {f} hf hw m => ?_⟩
  let P := (A.form (shift (dilate L f))).quadraticPart
  have h := (hReal hL hf hw m).smul (-3)
  rw [norm_neg, Complex.norm_ofNat] at h
  refine extend_realization (X := P.stoneSpectrum S B) c.quantum hE.nonnegative
    (hE.core zero_le_one) h ?_
  intro v
  obtain ⟨y,hy,hCoeff⟩ := P.coherent_graph S B v
  refine ⟨y, hy, fun u => ?_⟩
  rw [hCoeff]
  have hr : P.r = 0 := rfl
  have hl : P.L = 0 := rfl
  have hB (z : realFrameSpace) : P.B z z = 3 * A.A (shift (dilate L f)) z z :=
    A.form_B _ _ _
  simp only [hr, hl, zero_apply, Complex.ofReal_zero, mul_zero, sub_zero, zero_sub, hB,
    Complex.ofReal_mul, Complex.ofReal_ofNat, neg_mul]

private theorem fixed_log_power (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → (1 + Real.log L)^n ≤ C * L^ε := by
  let a : ℝ := ε / ((n : ℝ)+1)
  have ha : 0 < a := by dsimp only [a]; positivity
  have han : a * (n : ℝ) ≤ ε := by
    dsimp only [a]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hε]
  refine ⟨(1+a⁻¹)^n, by positivity, fun {L} hL => ?_⟩
  have hL₀ := zero_lt_one.trans_le hL
  have hLog : Real.log L ≤ a⁻¹ * L^a := by
    simpa only [div_eq_mul_inv, mul_comm] using Real.log_le_rpow_div hL₀.le ha
  have hOne : 1 ≤ L^a := Real.one_le_rpow hL ha.le
  have hBase : 1+Real.log L ≤ (1+a⁻¹)*L^a := by
    rw [add_mul, one_mul]
    exact add_le_add hOne hLog
  calc
    _ ≤ ((1+a⁻¹)*L^a)^n := pow_le_pow_left₀ (by positivity [Real.log_nonneg hL]) hBase n
    _ = (1+a⁻¹)^n * L^(a*(n : ℝ)) := by rw [mul_pow, Real.rpow_mul_natCast hL₀.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL han) (by positivity)

/-- A fixed label's pure quadratic kick propagates each physical free-energy
power at a uniform subpower cost for all times in a fixed bounded interval. -/
theorem small_kick_quadratic_power (A : Shear c) (S : Sectors H) (B : WhiteBasis)
    (z : Label) (m : ℕ) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ t : ℝ, |t| ≤ T → ∀ {v w : H.E},
      Graph ((S.fock c.hbar).energy.power m) v w →
      (S.fock c.hbar).energy.graphBound m
        ((A.form (shift (dilate L (amplitude c.hbar z)))).quadraticPart.action S B t v)
        (C * L^ε * ‖w‖) := by
  obtain ⟨C, hC, hControl⟩ := physical_energy_quadratic_control A S B
  let f := amplitude c.hbar z
  let n := 2*(m+1)+5
  let D (j : ℕ) := 3*C j * normAmp (weightAmp (labelWeight (2*(j+1)+1)) f)
  have hD (j : ℕ) : 0 ≤ D j :=
    mul_nonneg (mul_nonneg (by norm_num) (hC j).le) (Real.sqrt_nonneg _)
  let D₀ := ∑ j ∈ Finset.range (m+1), D j
  have hD₀ : 0 ≤ D₀ := Finset.sum_nonneg fun j _ => hD j
  let T₀ := 3*(1+D₀)*|T|+5
  have hT₀ : 0 < T₀ := by dsimp only [T₀]; positivity
  obtain ⟨P, hP, hLog⟩ := fixed_log_power (n*3*m) hε
  refine ⟨(4*T₀^3*Real.exp 2)^m * P, by positivity, ?_⟩
  intro L hL t ht v w hv
  let h := 1 + Real.log L
  let K (j : ℕ) := 3 * physicalQuadraticLoad C L f j
  let d := shift (dilate L f)
  let Q := (A.form d).quadraticPart
  let E := (S.fock c.hbar).energy
  have hG : Q.GraphControl S B E K := hControl hL (amplitude_valid c.quantum z)
    (fun j => weighted_amplitude_valid j c.quantum z)
  obtain ⟨u, hu, huN⟩ := wickPowerPolynomial_of_scalarThirdDifference S B Q
    (S.energyScale c.quantum).nonnegative hG (wickEnergy_thirdScalar S B A d hG) m t hv
  refine ⟨u, hu, huN.trans ?_⟩
  have hh : 1 ≤ h := le_add_of_nonneg_right (Real.log_nonneg hL)
  have hOne : 1 ≤ h^n := one_le_pow₀ hh
  have hTerm (j : ℕ) (hj : j ∈ Finset.range (m+1)) : K j ≤ D j * h^n := by
    have hExp : 2*(j+1)+5 ≤ n := by dsimp only [n]; have := Finset.mem_range.mp hj; omega
    have hPow : 1 ≤ h^(2*(j+1)+5) := one_le_pow₀ hh
    have hRoot : Real.sqrt (h^(2*(j+1)+5)) ≤ h^n :=
      ((Real.sqrt_le_left (zero_le_one.trans hPow)).mpr (le_self_pow₀ hPow (by decide))).trans
        (pow_le_pow_right₀ hh hExp)
    calc
      K j = D j * Real.sqrt (h^(2*(j+1)+5)) := by dsimp only [K, physicalQuadraticLoad, D, h]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRoot (hD j)
  have hSum : (∑ j ∈ Finset.range (m+1), K j) ≤ D₀ * h^n := by
    dsimp only [D₀]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hTerm
  have hSum₀ : 0 ≤ ∑ j ∈ Finset.range (m+1), K j := Finset.sum_nonneg fun j _ => hG.nonneg j
  have hBase : 3 * (1 + ∑ j ∈ Finset.range (m+1), K j) * |t| + 5 ≤ T₀ * h^n := by
    have hM : 1 + ∑ j ∈ Finset.range (m+1), K j ≤ (1+D₀)*h^n := by
      rw [add_mul, one_mul]
      exact add_le_add hOne hSum
    have hFive : (5 : ℝ) ≤ 5*h^n := le_mul_of_one_le_right (by norm_num) hOne
    calc
      _ ≤ 3 * ((1+D₀) * h^n) * |T| + 5*h^n :=
        add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num))
          (ht.trans (le_abs_self T)) (abs_nonneg _) (by positivity)) hFive
      _ = _ := by dsimp only [T₀]; ring
  calc
    _ ≤ (4 * (T₀*h^n)^3 * Real.exp 2)^m * ‖w‖ := by gcongr
    _ = (4*T₀^3*Real.exp 2)^m * h^(n*3*m) * ‖w‖ := by
      rw [mul_pow (T₀ : ℝ), ← pow_mul, show 4 * (T₀^3 * h^(n*3)) * Real.exp 2 =
        (4*T₀^3*Real.exp 2)*h^(n*3) by ring, mul_pow, ← pow_mul]
    _ ≤ (4*T₀^3*Real.exp 2)^m * (P * L^ε) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLog hL) (by positivity)) (norm_nonneg _)
    _ = _ := by ring

end QG.Scalar.Dynamics.Einstein
