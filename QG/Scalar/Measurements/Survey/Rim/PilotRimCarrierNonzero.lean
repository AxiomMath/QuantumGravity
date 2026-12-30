import QG.Scalar.Measurements.Survey.Rim.PilotRimCarrier
import QG.Scalar.Measurements.Survey.Apparatus.PilotSubprincipalSynthesis

/-! The exact tangential sine tensor is nonzero at large carrier. -/

noncomputable section
open Set Metric Filter MeasureTheory QG.ScalarModel
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem rimPolynomial_bound (s : List GrazingPlaneWaveTerm)
    (hs : ∀ t ∈ s, t.word.length < 3) {S : Set Space3} (hS : IsCompact S) :
    ∃ C ≥ 0, ∀ y ∈ S, ∀ p : Space3, ∀ K : ℝ, 1 ≤ K → ‖p‖ ≤ K →
      ‖grazingPlaneWavePolynomial s y p‖ ≤ C*K^2 := by
  obtain ⟨C,hC,hBound⟩ := grazingPlaneWavePolynomial_budget s hs hS 1
  refine ⟨C,hC,?_⟩
  intro y hy p K hK hp
  have hMem : ∀ᵐ q ∂Measure.dirac y, q ∈ S := by
    rw [ae_dirac_eq]
    exact hy
  obtain ⟨J,_,f,g,A,B,hA,_,_,hf,hg,hSum,hCost⟩ :=
    hBound (Measure.dirac y) hMem (fun _ : Unit => p) hK (fun _ => by simpa using hp)
  simp only [ae_dirac_eq,eventually_pure] at hSum
  have hb (j : J) : ‖f j y‖ ≤ A j := by
    have h := hf j
    rwa [ae_dirac_eq] at h
  rw [hSum ()]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans hCost)
  rw [norm_mul]
  exact mul_le_mul (hb j) (hg j ()) (norm_nonneg _) (hA j)

private theorem rimTangentialSymbol (y p : Space3) (h : ⟪y,p⟫_ℝ = 0) (i j : Axis) :
    grazingCubicSymbol y (-p) i j = -grazingCubicSymbol y p i j := by
  have h₀ : ⟪grazingUnitRadius y,p⟫_ℝ = 0 := by
    rw [grazingUnitRadius,real_inner_smul_left,h,mul_zero]
  have hCross : grazingCross y (-p) = -grazingCross y p := by
    ext k
    simp [grazingCross_apply, PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib]
  simp only [grazingCubicSymbol, grazingMixedSymbol, grazingTangentialSymbol, inner_neg_right,
    h₀, neg_zero, mul_zero, zero_mul, Complex.ofReal_zero, sub_zero,
    hCross, norm_neg, grazingSymmetricProduct, PiLp.neg_apply, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_neg]
  ring

/-- On a fixed positive annulus, the cubic signal at the center rules
out cancellation by the degree-two remainder. The threshold is
independent of the small positive spatial scale. -/
theorem exists_pilotRim_literal_nonzero (χ : ContDiffBump (0 : Space3))
    {lo hi : ℝ} (hlo : 0 < lo) :
    ∃ K₀ ≥ 1, ∀ (y p : Space3), lo ≤ ‖y‖ → ‖y‖ ≤ hi →
      K₀ < ‖p‖ → ⟪y,p⟫_ℝ = 0 →
      ∀ {d : ℝ} (hd : 0 < d)
        (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y d, χ.rOut < ‖q‖),
      grazingLiteralTT χ pilotRimTest (isCompact_closedBall 0 1)
        (fun _ hq => pilotRimTest_zero_off hq) y p hd ‖p‖ 1 true hAnn ≠ 0 := by
  classical
  choose low hLow hProfile using fun v : Axis × Axis =>
    grazingRawRealTensorComponent_on_unit χ v.1 v.2
  choose M hM hRem using fun v =>
    rimPolynomial_bound (low v) (hLow v) (isCompact_closedBall (0 : Space3) hi)
  let C := ∑ v, M v
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => hM j)
  refine ⟨max 1 (3*C/lo^2),le_max_left _ _,?_⟩
  intro y p hy hyHi hK hTan d hd hAnn hZero
  let K := ‖p‖
  have h1 : 1 ≤ K := (le_max_left _ _).trans hK.le
  have hKp : 0 < K := zero_lt_one.trans_le h1
  have hDominates : 3*C < lo^2*K :=
    (div_lt_iff₀ (sq_pos_of_pos hlo)).mp ((le_max_right _ _).trans_lt hK)
      |>.trans_eq (mul_comm _ _)
  have hyBall : y ∈ closedBall 0 hi := by simpa [mem_closedBall,dist_zero_right] using hyHi
  have hyAnn : χ.rOut ≤ ‖y‖ := (hAnn y ⟨0,mem_closedBall_self zero_le_one,by simp⟩).le
  have hRadius : ⟪grazingUnitRadius y,p⟫_ℝ = 0 := by
    rw [grazingUnitRadius,real_inner_smul_left,hTan,mul_zero]
  have hRev : ⟪p,y⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hPhase : grazingCarrierPhase p y = 1 := by simp [grazingCarrierPhase,hRev]
  have hPhaseNeg : grazingCarrierPhase (-p) y = 1 := by
    simp [grazingCarrierPhase,inner_neg_left,hRev]
  have hEntry (i j : Axis) : ‖grazingCubicSymbol y p i j‖ ≤ C*K^2 := by
    let v : Axis × Axis := (i,j)
    have he : grazingRawRealTensorComponent χ i j pilotRimTest y p d K 1 true y = 0 := by
      rw [← grazingLiteralTT_component χ pilotRimTest (isCompact_closedBall 0 1)
        (fun _ hq => pilotRimTest_zero_off hq) y p hd K 1 true hAnn, hZero]
      rfl
    rw [hProfile v pilotRimTest y p y d K 1 true hyAnn (pilotRimTest_unit_near y d)] at he
    have hFactor : (((d * Real.sqrt d)⁻¹ : ℝ) : ℂ) * ((1⁻¹ : ℝ) : ℂ) *
        (((K ^ 3)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact mul_ne_zero
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (mul_pos hd (Real.sqrt_pos.mpr hd)).ne'))
          (by norm_num))
        (Complex.ofReal_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hKp.ne')))
    have hSum := (mul_eq_zero.mp he).resolve_left hFactor
    simp only [Fintype.sum_bool,grazingSignedCarrier,↓reduceIte,
      Bool.false_eq_true,grazingPhaseCoefficient,hPhase,hPhaseNeg,mul_one] at hSum
    change Complex.I / 2 * (grazingCubicSymbol y (-p) i j +
      grazingPlaneWavePolynomial (low v) y (-p)) +
      -Complex.I / 2 * (grazingCubicSymbol y p i j +
        grazingPlaneWavePolynomial (low v) y p) = 0 at hSum
    rw [rimTangentialSymbol y p hTan i j] at hSum
    have hx : grazingCubicSymbol y p i j =
        (grazingPlaneWavePolynomial (low v) y (-p) - grazingPlaneWavePolynomial (low v) y p)/2 := by
      have h' : (Complex.I/2) * (-2*grazingCubicSymbol y p i j -
          grazingPlaneWavePolynomial (low v) y p + grazingPlaneWavePolynomial (low v) y (-p)) = 0 := by
        linear_combination hSum
      have h'' := (mul_eq_zero.mp h').resolve_left (div_ne_zero Complex.I_ne_zero (by norm_num))
      linear_combination -h''/2
    have hMv : M v ≤ C := Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ v)
    rw [hx,norm_div,Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    refine (norm_sub_le _ _).trans ?_
    have hp := (hRem v y hyBall p K h1 le_rfl).trans (mul_le_mul_of_nonneg_right hMv (sq_nonneg K))
    have hm := (hRem v y hyBall (-p) K h1 (norm_neg p).le).trans
      (mul_le_mul_of_nonneg_right hMv (sq_nonneg K))
    linarith only [hp,hm]
  have hUpper : grazingFrobeniusSq (grazingCubicSymbol y p) ≤ 9*(C*K^2)^2 := by
    unfold grazingFrobeniusSq
    calc
      _ ≤ ∑ _ : Axis, ∑ _ : Axis, (C*K^2)^2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hEntry i j) _
      _ = _ := by norm_num [Fintype.card_fin]; ring
  have hLower : lo^4*K^6 ≤ grazingFrobeniusSq (grazingCubicSymbol y p) := by
    rw [grazingCubicSymbol_frobenius_sq (norm_pos_iff.mp (hlo.trans_le hy)),
      grazingAngularPart,hRadius,zero_smul,sub_zero]
    change lo^4*K^6 ≤ 2*‖y‖^4*K^2*K^4
    calc
      _ ≤ ‖y‖^4*K^6 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlo.le hy _) (by positivity)
      _ ≤ _ := by nlinarith only [show 0 ≤ ‖y‖^4*K^6 by positivity]
  have hStrict : 9*(C*K^2)^2 < lo^4*K^6 := by
    have hPos : 0 ≤ 3*C := mul_nonneg (by norm_num) hC
    have hSq := pow_lt_pow_left₀ hDominates hPos (show 2 ≠ 0 by decide)
    have hMul := mul_lt_mul_of_pos_right hSq (pow_pos hKp 4)
    calc
      _ = (3*C)^2*K^4 := by ring
      _ < (lo^2*K)^2*K^4 := hMul
      _ = _ := by ring
  exact (not_lt_of_ge (hLower.trans hUpper)) hStrict

end QG.Scalar.Measurements.Stations
