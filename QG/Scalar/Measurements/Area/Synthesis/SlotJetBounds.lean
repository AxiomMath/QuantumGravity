import QG.Scalar.Measurements.Area.Synthesis.SlotReadout

/-! Entrywise envelopes for the ordinary jets and finite deterministic
families containing all tested Gaussian linear and Wick variables. -/

noncomputable section

open Filter MeasureTheory Set Finset QG.ScalarModel QG.Boson QG.Recognition
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

namespace SlotCoordinateData

variable {ι : Type} [Fintype ι]

theorem exponent_entry_bounds (E : SlotCoordinateData ι) (b : WhiteBasis) (L hbar : ℝ)
    (y : ℕ → ℝ) (a : ι → ℝ) {P S H : ℝ}
    (hP : 0 ≤ P)
    (ha : ∀ i, |a i| ≤ P) (hl : ∀ i, ‖E.linearCoeff b L y i‖ ≤ S)
    (hh : ∀ i j, ‖E.hessianCoeff b L hbar y i j‖ ≤ H) :
    let d := (Fintype.card ι : ℝ)
    ‖(E.exponent b L hbar y).value a‖ ≤ d*P*S+(d*P)^2*H/2 ∧
    ‖(E.exponent b L hbar y).slope a‖ ≤ d*(S+d*P*H) ∧
    ‖(E.exponent b L hbar y).hessian‖ ≤ d^2*H := by
  intro d
  have hTerm₁ (i : ι) : ‖(a i : ℂ) * E.linearCoeff b L y i‖ ≤ P*S := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (ha i) (hl i) (norm_nonneg _) hP
  have hTerm₂ (i j : ι) : ‖(a i : ℂ) * E.hessianCoeff b L hbar y i j‖ ≤ P*H := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (ha i) (hh i j) (norm_nonneg _) hP
  have hPair (i j : ι) : ‖(a i : ℂ) * (a j : ℂ) * E.hessianCoeff b L hbar y i j‖ ≤ P^2*H := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul (ha i) (ha j) (abs_nonneg _) hP) (hh i j) (norm_nonneg _)
      (mul_nonneg hP hP) |>.trans_eq (by ring)
  refine ⟨?_, ?_, ?_⟩
  · rw [exponent, AffineQuadratic.ofCoordinates_value, zero_add]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
    apply add_le_add
    · refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hTerm₁ i).trans_eq ?_)
      simp only [sum_const, card_univ, nsmul_eq_mul, d]
      ring
    · apply div_le_div_of_nonneg_right _ (by norm_num)
      refine ((norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le _ _)).trans
        ((sum_le_sum fun i _ => sum_le_sum fun j _ => hPair i j).trans_eq ?_)
      simp only [sum_const, card_univ, nsmul_eq_mul, d]
      ring
  · refine (AffineQuadratic.ofCoordinates_slope_bound _ _ _ _ _).trans ?_
    refine (sum_le_sum (g := fun _ => S+d*P*H) fun j _ => ?_).trans_eq ?_
    · refine (norm_add_le _ _).trans (add_le_add (hl j) ?_)
      refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hTerm₂ i j).trans_eq ?_)
      simp only [sum_const, card_univ, nsmul_eq_mul, d]
      ring
    · simp only [sum_const, card_univ, nsmul_eq_mul, d]
  · refine (AffineQuadratic.ofCoordinates_hessian_bound _ _ _ _).trans ?_
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hh i j).trans_eq ?_
    simp only [sum_const, card_univ, nsmul_eq_mul, d]
    ring

theorem imaginaryRead_norm {L hbar : ℝ} (hL : 0 < L) (hhbar : 0 < hbar) (x : ℝ) :
    ‖imaginaryRead L hbar x‖ = |x| / (L*hbar) := by
  simp only [imaginaryRead, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hL hhbar)]

theorem imaginaryRead_sub (L hbar x y : ℝ) :
    imaginaryRead L hbar x - imaginaryRead L hbar y = imaginaryRead L hbar (x-y) := by
  simp only [imaginaryRead, sub_div, Complex.ofReal_sub, mul_sub]

theorem imaginaryRead_norm_le {L hbar H x D : ℝ} (hL : 1 ≤ L) (hhbar : 0 < hbar)
    (hH : hbar⁻¹ ≤ H) (hD : |x| ≤ D) : ‖imaginaryRead L hbar x‖ ≤ D*H := by
  have hL₀ : 0 < L := by linarith only [hL]
  rw [imaginaryRead_norm hL₀ hhbar]
  calc
    _ ≤ |x| / hbar := div_le_div_of_nonneg_left (abs_nonneg _) hhbar
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL hhbar.le)
    _ = |x| * hbar⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ _ := mul_le_mul hD hH (inv_nonneg.mpr hhbar.le) ((abs_nonneg _).trans hD)

end SlotCoordinateData

structure SlotJetData (ι : Type) (k n : ℕ) where
  ordinary : SlotCoordinateData ι
  centre : ι → realFrameSpace
  first : Fin k → Fin n → ι → ℝ
  second : Fin k → Fin n → ι → ℝ
  firstTiny : Fin k → Fin n → ι → realFrameSpace
  firstWick : Fin k → Fin n → WickForm
  principal : Fin k → Fin n → realFrameSpace
  exteriorReal : Fin k → realFrameSpace
  exteriorImag : Fin k → realFrameSpace
  coeff : Fin k → Fin n → ℂ
  targetReal : realFrameSpace
  targetImag : realFrameSpace

namespace SlotJetData

variable {ι : Type} [Fintype ι] {k n : ℕ}

def reconstructionReal (J : SlotJetData ι k n) (hbar : ℝ) (i : Fin k) : realFrameSpace :=
  J.exteriorReal i + (∑ j, ((J.coeff i j).re/hbar) • J.principal i j) - J.targetReal

def reconstructionImag (J : SlotJetData ι k n) (hbar : ℝ) (i : Fin k) : realFrameSpace :=
  J.exteriorImag i + (∑ j, ((J.coeff i j).im/hbar) • J.principal i j) - J.targetImag

/-- Gaussian variables used for the centre, jets, left symbols and
reconstruction. There is one finite collection for all vertices. -/
inductive LinearLabel (ι : Type) (k n : ℕ)
  | centre : ι → LinearLabel ι k n
  | real : ι → LinearLabel ι k n
  | hessian : ι → ι → LinearLabel ι k n
  | firstReal : Fin k → Fin n → LinearLabel ι k n
  | firstTiny : Fin k → Fin n → ι → LinearLabel ι k n
  | principal : Fin k → Fin n → LinearLabel ι k n
  | own : Fin k → Fin n → LinearLabel ι k n
  | off : Fin k → Fin n → Fin k → Fin n → Bool → LinearLabel ι k n
  | exterior : Fin k → Bool → LinearLabel ι k n
  | fit : Fin k → Bool → LinearLabel ι k n
  | target : Bool → LinearLabel ι k n
  deriving Fintype

inductive WickLabel (ι : Type) (k n : ℕ)
  | ordinary : ι → WickLabel ι k n
  | first : Fin k → Fin n → WickLabel ι k n
  deriving Fintype

def linearLabels (J : SlotJetData ι k n) (hbar : ℝ) : LinearLabel ι k n → realFrameSpace
  | .centre i => J.centre i
  | .real i => J.ordinary.realLinear i
  | .hessian i j => J.ordinary.hessian i j
  | .firstReal i j => J.ordinary.realValue (J.first i j)
  | .firstTiny i j t => J.firstTiny i j t
  | .principal i j => J.principal i j
  | .own i j => J.ordinary.hessianValue (J.first i j) (J.second i j) - J.principal i j
  | .off i j t p e =>
      if i = t then 0 else J.ordinary.hessianValue (J.first i j) (if e then J.second t p else J.first t p)
  | .exterior i e => if e then J.exteriorImag i else J.exteriorReal i
  | .fit i e => if e then J.reconstructionImag hbar i else J.reconstructionReal hbar i
  | .target e => if e then J.targetImag else J.targetReal

def wickLabels (J : SlotJetData ι k n) : WickLabel ι k n → WickForm
  | .ordinary i => J.ordinary.wickLinear i
  | .first i j => J.firstWick i j

def linearRadii (U R : ℝ) : LinearLabel ι k n → ℝ
  | .centre _ => 2
  | .real _ | .hessian _ _ | .principal _ _ => Real.exp (-7*R/10)
  | .firstReal _ _ | .firstTiny _ _ _ | .own _ _ | .off _ _ _ _ _ => Real.exp (-7*(U^16*R)/10)
  | .exterior _ _ => Real.exp (4*U^8*R)
  | .fit _ _ => Real.exp (-U^5)
  | .target _ => 1

def wickRadii (U R : ℝ) : WickLabel ι k n → ℝ
  | .ordinary _ => Real.exp (-7*R/10)
  | .first _ _ => Real.exp (-7*(U^16*R)/10)

omit [Fintype ι] in
theorem linearRadii_pos (U R : ℝ) (i : LinearLabel ι k n) : 0 < linearRadii U R i := by
  cases i <;> simp only [linearRadii] <;> positivity

omit [Fintype ι] in
theorem wickRadii_pos (U R : ℝ) (i : WickLabel ι k n) : 0 < wickRadii U R i := by
  cases i <;> simp only [wickRadii] <;> positivity

def WickCancellation (J : SlotJetData ι k n) (hbar : ℝ) : Prop :=
  ∀ i m (x y : realFrameSpace),
    (J.firstWick i m).B x y - (∑ j, J.first i m j * (J.ordinary.wickLinear j).B x y) =
      ∑ j, (1/hbar) *
        ((⟪J.centre j,x⟫_ℝ * ⟪J.ordinary.hessianRow (J.first i m) j - J.firstTiny i m j,y⟫_ℝ +
          ⟪J.ordinary.hessianRow (J.first i m) j - J.firstTiny i m j,x⟫_ℝ * ⟪J.centre j,y⟫_ℝ) / 2)

end SlotJetData

end QG.Scalar.Measurements.Area.Synthesis
