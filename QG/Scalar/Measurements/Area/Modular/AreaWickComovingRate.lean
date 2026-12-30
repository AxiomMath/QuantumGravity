import QG.Scalar.Measurements.Area.Modular.AreaWickComovingJointDisplacement
import QG.Scalar.Measurements.Area.Modular.AreaWickHalfShift
import QG.Scalar.Measurements.Area.Modular.AreaWickQuadraticGraph
import QG.Scalar.Measurements.Area.Modular.AreaWickScalarPrice

/-! The joint half-energy estimate for the literal comoving Wick vacuum column. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields

namespace QG.Scalar.Laboratory
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private areaWick_plainWeight_le_labelWeight from QG.Scalar.Measurements.Area.Modular.AreaWickComovingJointDisplacement

private theorem areaWick_xWeight_cost {f : Amp} (hf : Amplitude f)
    (hw : Amplitude (weightAmp (labelWeight 2) f)) :
    X 2 f ∧ normAmp (xWeight 2 f) ≤ normAmp (weightAmp (labelWeight 2) f) := by
  let v (k : Space3) := bracket k ^ 2
  have hm : Measurable v := by dsimp [v, bracket]; fun_prop
  have hv (k : Space3) : v k ≤ labelWeight 2 k := by
    rw [show v k = 1 + ‖k‖^2 from Real.sq_sqrt (by positivity)]
    unfold labelWeight
    refine (show 1 + ‖k‖^2 ≤ (1 + ‖k‖)^2 by nlinarith [norm_nonneg k]).trans ?_
    exact le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  have hDom (k : Space3) (i : Component) : ‖xWeight 2 f k i‖ ≤ ‖weightAmp (labelWeight 2) f k i‖ := by
    change ‖(v k : ℂ) * f k i‖ ≤ ‖(labelWeight 2 k : ℂ) * f k i‖
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (by unfold labelWeight; positivity)]
    exact mul_le_mul_of_nonneg_right (hv k) (norm_nonneg _)
  have hx : X 2 f := by
    refine ⟨fun i => (hw.1 i).mono ?_ (ae_of_all _ fun k => hDom k i), ?_⟩
    · exact hm.complex_ofReal.aestronglyMeasurable.mul (hf.1 i).aestronglyMeasurable
    · filter_upwards [hf.2] with k hk using screen_smul (v k : ℂ) hk
  exact ⟨hx, normAmp_le_of_component_le hx hw hDom⟩

private theorem areaWick_logRate_le {L : ℝ} (hL : 1 ≤ L) :
    (1 + Real.log L)^5 / L ≤ (6 : ℝ)^5 := by
  have hLpos := zero_lt_one.trans_le hL
  have hpow : 1 ≤ L ^ (1/5 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hlog := Real.log_le_rpow_div hLpos.le (show (0 : ℝ) < 1/5 by norm_num)
  have h : 1 + Real.log L ≤ 6 * L^(1/5 : ℝ) := by
    norm_num at hlog
    linarith
  apply (div_le_iff₀ hLpos).2
  calc
    _ ≤ (6 * L^(1/5 : ℝ))^5 := pow_le_pow_left₀ (by positivity [Real.log_nonneg hL]) h 5
    _ = (6 : ℝ)^5 * L := by
      rw [mul_pow, ← Real.rpow_mul_natCast hLpos.le]
      norm_num

private theorem areaWick_logSqrt_le {L : ℝ} (hL : 1 ≤ L) {n : ℕ} (hn : n ≤ 10) :
    Real.sqrt ((1 + Real.log L)^n) ≤ (1 + Real.log L)^5 := by
  have hΛ : 1 ≤ 1 + Real.log L := le_add_of_nonneg_right (Real.log_nonneg hL)
  refine (Real.sqrt_le_sqrt (pow_le_pow_right₀ hΛ hn)).trans_eq ?_
  rw [show (10 : ℕ) = 5 * 2 by decide, pow_mul, Real.sqrt_sq (by positivity)]

/-- At fixed weighted label budget the physical Weyl defect on the original
vacuum has joint half-number and half-energy norm at most
`C * (1 + log L)^5 / L`. The polynomial price uses orders up to five.
The weighted label family supplies the domain of the maximal graphs. -/
theorem areaWick_comoving_jointHalfGraph_rate {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ m : ℕ, Amplitude (weightAmp (labelWeight m) f) ∧
        (m ≤ 5 → normAmp (weightAmp (labelWeight m) f) ≤ M)) →
      (S.jointEnergy 1 1).graphBound (1/2) (areaComovingWeylDefect A S B L f)
        (C * ((1 + Real.log L)^5 / L)) := by
  let E := S.jointEnergy 1 1
  have hE := S.jointScale zero_lt_one zero_le_one
  obtain ⟨CQ,hCQ,hQuadratic⟩ := areaWick_quadratic_graphControl A S B zero_lt_one hE
  obtain ⟨CR,hCR,hScalar⟩ := areaWick_scalar_half_shift_bound A
  obtain ⟨CD,hCD,hDisp⟩ := areaWick_halfDisplacement_jointGraphs S
  let R := 3 + CD * (M/2) + (M/2)^2
  let A₁ := CQ 1 * M
  let A₂ := CR * (2 * M) * (2 * M)^2
  let t := -1 / c.hbar
  let Kmax := A₁ * (6 : ℝ)^5
  let B₁ := Real.exp (Kmax * |t|) * A₁ + A₂
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hA₁ : 0 ≤ A₁ := mul_nonneg (hCQ 1).le hM
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  have hB₁ : 0 ≤ B₁ := add_nonneg (mul_nonneg (Real.exp_nonneg _) hA₁) hA₂
  refine ⟨1 + R^3 * |t| * B₁, by positivity, ?_⟩
  intro L hL f hf hW
  have hLpos := zero_lt_one.trans_le hL
  let g := (1/2 : ℂ) • f
  let d := shift (dilate L f)
  let Q := (A.form d).quadraticPart.pullback (dilationFrame hLpos)
  let a := dilate L⁻¹ (frameRep d)
  let r := (A.form d).r / 4
  let Δ := (1 + Real.log L)^5 / L
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity [Real.log_nonneg hL]
  let K (m : ℕ) := CQ m * Real.sqrt ((1 + Real.log L)^(2*(m+1)+5)) / L *
      normAmp (weightAmp (labelWeight (2*(m+1)+1)) f)
  have hQ : Q.GraphControl S B E K := hQuadratic hL hf (fun m => (hW m).1)
  have hK : K 1 ≤ A₁ * Δ := by
    dsimp only [K, A₁, Δ]
    norm_num only
    calc
      _ ≤ CQ 1 * (1 + Real.log L)^5 / L * M := by
        have hFactor := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (areaWick_logSqrt_le hL (by decide : 9 ≤ 10)) (hCQ 1).le) hLpos.le
        exact mul_le_mul hFactor ((hW 5).2 (by decide)) (Real.sqrt_nonneg _) (by positivity [Real.log_nonneg hL, hCQ 1])
      _ = _ := by ring
  have hKmax : K 1 ≤ Kmax := hK.trans (mul_le_mul_of_nonneg_left (areaWick_logRate_le hL) hA₁)
  obtain ⟨haW,haP⟩ := areaWick_comoving_shift_labelWeight hLpos hf 2 (hW 2).1
  obtain ⟨hX,hAX⟩ := areaWick_xWeight_cost (dilate_valid (inv_pos.mpr hLpos) (frameRep_real d).1) haW
  have hAX' : normAmp (xWeight 2 a) ≤ 2 * M := hAX.trans
    (haP.trans (mul_le_mul_of_nonneg_left ((hW 2).2 (by decide)) (by norm_num)))
  have hPlain : normAmp f ≤ M := by
    have hBase := (areaWick_plainWeight_le_labelWeight hf 0 (hW 0).1).2
    have heq : weightAmp (fun k : Space3 => (‖k‖ + 1)^0) f = f := by
      ext k i
      simp [weightAmp]
    rw [heq] at hBase
    exact hBase.trans ((hW 0).2 (by decide))
  have hD : ‖d‖ ≤ 2 * M := by
    have hNorm : normAmp (dilate L f) = normAmp f := by unfold normAmp; rw [dilate_pair hLpos]
    exact (shift_bound (dilate_valid hLpos hf)).trans (by rw [hNorm]; gcongr)
  have hr : |r| ≤ A₂ * Δ := by
    refine (hScalar hL d hX).trans ?_
    calc
      _ ≤ CR * (1 + Real.log L)^5 / L * (2 * M) * (2 * M)^2 := by
        have hFactor := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (areaWick_logSqrt_le hL (by decide : 5 ≤ 10)) hCR.le) hLpos.le
        have hBase := mul_le_mul hFactor hAX' (Real.sqrt_nonneg _) (by positivity [Real.log_nonneg hL])
        exact mul_le_mul hBase (pow_le_pow_left₀ (norm_nonneg _) hD 2)
          (sq_nonneg _) (by positivity [Real.log_nonneg hL])
      _ = _ := by dsimp only [A₂, Δ]; ring
  obtain ⟨_,hHalf,z,hz,hzN⟩ := hDisp hf M hM
    (fun m => ⟨(hW m).1, fun hm => (hW m).2 (hm.trans (by decide))⟩)
  have hGraph := areaWick_displaced_phase_action_sub_halfGraph_of_two hQ hE.nonnegative
    (S.displacement g) hR hHalf t r hz hzN hr
  rw [areaComovingWeylDefect, areaWick_comoving_half_shift A S B hLpos hf]
  obtain ⟨y,hy,hyN⟩ := hGraph
  refine ⟨y, hy, hyN.trans ?_⟩
  have hExp : Real.exp (K 1 * |t|) ≤ Real.exp (Kmax * |t|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hKmax (abs_nonneg _))
  have hSum : Real.exp (K 1 * |t|) * K 1 + A₂ * Δ ≤ B₁ * Δ := by
    calc
      _ ≤ Real.exp (Kmax * |t|) * (A₁ * Δ) + A₂ * Δ :=
        add_le_add (mul_le_mul hExp hK (hQ.nonneg 1) (Real.exp_nonneg _)) le_rfl
      _ = _ := by dsimp only [B₁]; ring
  calc
    _ ≤ R * |t| * (B₁ * Δ) * R^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSum (mul_nonneg hR (abs_nonneg _))) (sq_nonneg _)
    _ = (R^3 * |t| * B₁) * Δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hΔ

end QG.Scalar.Laboratory
