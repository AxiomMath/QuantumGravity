import QG.Scalar.Laboratory.Communication.WorkingSpace.FiniteFields
import QG.Scalar.Laboratory.Communication.Offers.StageRates
import QG.Scalar.Laboratory.Communication.WorkingSpace.CorrectedDifference
import QG.Scalar.Integration.Propagation.RegisteredJointWeyl

/-! Polynomial graph prices and a common rapid Weyl comparison on the
laboratory stage scale. -/

noncomputable section

open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson PlanePrice

set_option autoImplicit false

private theorem physicalScale_one_le (j : ℕ) : 1 ≤ physicalS j := by
  exact one_le_pow₀ (by norm_num)

/-- At fixed order the two Weyl prices fit one polynomial in the stage
index, with a common degree in the label parameter. -/
theorem eventually_weyl_prices {c : Constants} (x : Realized c) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (w : Field x) (m : ℕ) :
    ∃ d : ℕ, ∀ᶠ j : ℕ in atTop, ∀ u : ℝ, 0 ≤ u → ∀ f : Amp,
      Amplitude f → WeightedLabel f →
      normAmp (weightAmp (labelWeight (2*m+3)) f) ≤ (j : ℝ) * (1+u) →
      RowPrice (physicalSpectrum x S) m m ((j : ℝ)^d * (1+u)^(7*m))
        (unitaryOp (w.W (dilate (physicalS j) f))) ∧
      RowPrice (S.jointEnergy c.hbar 1) m m ((j : ℝ)^d * (1+u)^(7*m))
        (unitaryOp (S.displacement f)) := by
  obtain ⟨C, hC, hPhysical⟩ := physical_W_price x A S B hx w m
  obtain ⟨D, hD, hOrdinary⟩ := QG.Scalar.Integration.RegisteredQuiet.jointWeyl_power S c.quantum m
  let Λ (j : ℕ) := 1 + Real.log (physicalS j)
  let P (j : ℕ) := (C * (Λ j^(2*m+7) * (j : ℝ))^7)^m
  let Q (j : ℕ) := (D * (2 * (j : ℝ))^2)^m
  have hJ : PolynomialPrice (fun j => (j : ℝ)) := by
    simpa only [pow_one] using PolynomialPrice.monomial 1
  have hP : PolynomialPrice P :=
    ((PolynomialPrice.const C).mul
      (((PolynomialPrice.logScale.pow (2*m+7)).mul hJ).pow 7)).pow m
  have hQ : PolynomialPrice Q :=
    ((PolynomialPrice.const D).mul (((PolynomialPrice.const 2).mul hJ).pow 2)).pow m
  obtain ⟨d, hDprice⟩ := (hP.add hQ).bound
  refine ⟨d, ?_⟩
  filter_upwards [hDprice, eventually_ge_atTop (1 : ℕ)] with j hBoth hj
  intro u hu f hf hW hN
  let V := 1 + u
  let M := (j : ℝ) * V
  have hV : 1 ≤ V := le_add_of_nonneg_right hu
  have hV0 := zero_le_one.trans hV
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hj) hV
  have hΛ : 0 ≤ Λ j := by dsimp only [Λ]; positivity [Real.log_nonneg (physicalScale_one_le j)]
  have hC0 := zero_le_one.trans hC
  have hPprice : P j ≤ (j : ℝ)^d :=
    (le_add_of_nonneg_right (by dsimp only [Q]; positivity)).trans hBoth
  have hQprice : Q j ≤ (j : ℝ)^d :=
    (le_add_of_nonneg_left (by dsimp only [P]; positivity)).trans hBoth
  constructor
  · intro v b hv
    refine bound_enlarge (hPhysical (physicalScale_one_le j) hM hf hW hN hv)
      (mul_le_mul_of_nonneg_right ?_ (bound_nonneg hv))
    change (C * (Λ j^(2*m+7) * M)^7)^m ≤ (j : ℝ)^d * V^(7*m)
    dsimp only [M]
    rw [← mul_assoc (Λ j^(2*m+7)), mul_pow (Λ j^(2*m+7) * (j : ℝ)) V 7,
      ← mul_assoc C, mul_pow (C * (Λ j^(2*m+7) * (j : ℝ))^7) (V^7) m, ← pow_mul]
    exact mul_le_mul_of_nonneg_right hPprice (pow_nonneg hV0 _)
  · rintro v b ⟨z, hz, hb⟩
    have hN' := (weightedLabel_mono hf hW (by omega : m+2 ≤ 2*m+3)).trans hN
    have hWeight : 1 + normAmp (weightAmp (labelWeight (m+2)) f) ≤ 2 * M := by
      rw [two_mul]
      exact add_le_add hM hN'
    have hWeight0 : 0 ≤ normAmp (weightAmp (labelWeight (m+2)) f) := Real.sqrt_nonneg _
    refine bound_enlarge (hOrdinary hf (hW (m+2)) hz)
      (mul_le_mul ?_ hb (norm_nonneg _) (by positivity))
    calc
      _ ≤ (D * (2*M)^2)^m :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hWeight 2) hD.le) m
      _ = Q j * V^(2*m) := by
        rw [show 2*M = (2*(j : ℝ))*V by unfold M; ring, mul_pow (2*(j : ℝ)) V 2,
          ← mul_assoc D, mul_pow (D * (2*(j : ℝ))^2) (V^2) m, ← pow_mul]
      _ ≤ (j : ℝ)^d * V^(7*m) :=
        mul_le_mul hQprice (pow_le_pow_right₀ hV (by omega)) (pow_nonneg hV0 _) (by positivity)

/-- Both first-order comparisons admit one rapid error, uniform over
labels with the given stage budgets. -/
theorem eventually_weyl_differences {c : Constants} (x : Realized c) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (w : Field x) :
    ∃ δ : ℕ → ℝ, RapidError δ ∧ ∀ᶠ j : ℕ in atTop, 0 ≤ δ j ∧
      ∀ u : ℝ, 0 ≤ u → ∀ f g : Amp, Amplitude f → Amplitude g →
        WeightedLabel f → WeightedLabel g →
        normAmp (weightAmp (labelWeight 5) g) ≤ (j : ℝ) * (1+u) →
        normAmp (weightAmp (labelWeight 3) (f-g)) ≤ 2*(physicalS j)⁻¹*(1+u) →
        RowDifference (physicalSpectrum x S) (LinearIsometryEquiv.refl ℂ x.H.E) 1
          (δ j * (1+u)^7)
          (unitaryOp (w.W (dilate (physicalS j) f))) (unitaryOp (w.W (dilate (physicalS j) g))) ∧
        RowDifference (S.jointEnergy c.hbar 1) ((S.scaling (physicalS j)).trans x.J) 1
          (δ j * (1+u)^7)
          (unitaryOp (w.W (dilate (physicalS j) f))) (unitaryOp (S.displacement g)) := by
  obtain ⟨P, hP, hPhysical⟩ := physical_weyl_rowDifference x A S B hx w
  obtain ⟨Q, hQ, hCorrected⟩ := corrected_weyl_rowDifference x A S B hx w
  let C := max P Q
  let Λ (j : ℕ) := 1 + Real.log (physicalS j)
  let a (j : ℕ) := 2 * (C * Λ j^7 + (j : ℝ))
  let k (j : ℕ) := Q * (j : ℝ)^3 * Λ j^5
  let δ (j : ℕ) := (a j + k j) * (physicalS j)⁻¹
  have hC := hP.trans (le_max_left P Q)
  have hJ : PolynomialPrice (fun j => (j : ℝ)) := by
    simpa only [pow_one] using PolynomialPrice.monomial 1
  have ha : PolynomialPrice a :=
    (PolynomialPrice.const 2).mul (((PolynomialPrice.const C).mul (PolynomialPrice.logScale.pow 7)).add hJ)
  have hk : PolynomialPrice k :=
    ((PolynomialPrice.const Q).mul (PolynomialPrice.monomial 3)).mul (PolynomialPrice.logScale.pow 5)
  refine ⟨δ, RapidError.invScale.mul_left (ha.add hk), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hL := physicalScale_one_le j
  have hΛ : 0 ≤ Λ j := by dsimp only [Λ]; positivity [Real.log_nonneg hL]
  have hInv : 0 ≤ (physicalS j)⁻¹ := inv_nonneg.mpr (zero_le_one.trans hL)
  have ha0 : 0 ≤ a j := by dsimp only [a]; positivity
  have hk0 : 0 ≤ k j := by dsimp only [k]; positivity
  refine ⟨mul_nonneg (add_nonneg ha0 hk0) hInv, ?_⟩
  intro u hu f g hf hg hfW hgW hgN hSub
  let V := 1 + u
  let M := (j : ℝ) * V
  let N := normAmp (weightAmp (labelWeight 3) (f-g))
  have hV : 1 ≤ V := le_add_of_nonneg_right hu
  have hV0 := zero_le_one.trans hV
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hj) hV
  have hGN : normAmp g ≤ M := (weightedLabel_norm hg hgW 5).trans hgN
  have hBudget (m : ℕ) (hm : m ≤ 5) : normAmp (weightAmp (labelWeight m) g) ≤ M :=
    (weightedLabel_mono hg hgW hm).trans hgN
  have hLabelPrice (K : ℝ) (hK : K ≤ C) :
      (K * Λ j^7 + normAmp g) * N ≤ (a j * (physicalS j)⁻¹) * V^7 := by
    have hBase : K * Λ j^7 + normAmp g ≤ (C * Λ j^7 + (j : ℝ)) * V := by
      have hCΛ : 0 ≤ C * Λ j^7 := by positivity
      rw [add_mul]
      exact add_le_add ((mul_le_mul_of_nonneg_right hK (pow_nonneg hΛ _)).trans
        (le_mul_of_one_le_right hCΛ hV)) hGN
    calc
      _ ≤ ((C * Λ j^7 + (j : ℝ)) * V) * (2 * (physicalS j)⁻¹ * V) :=
        mul_le_mul hBase hSub (Real.sqrt_nonneg _) (by positivity)
      _ = (a j * (physicalS j)⁻¹) * V^2 := by dsimp only [a]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hV (by decide : 2 ≤ 7)) (mul_nonneg ha0 hInv)
  have hWickPrice : Q * M^3 * (Λ j^5 / physicalS j) ≤ (k j * (physicalS j)⁻¹) * V^7 := by
    calc
      _ = (k j * (physicalS j)⁻¹) * V^3 := by
        dsimp only [M, k]
        rw [div_eq_mul_inv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hV (by decide : 3 ≤ 7)) (mul_nonneg hk0 hInv)
  have hSum : (a j * (physicalS j)⁻¹) * V^7 + (k j * (physicalS j)⁻¹) * V^7 = δ j * V^7 := by
    dsimp only [δ]
    ring
  constructor
  · intro v b hv
    apply (hPhysical hL hf hg hfW hgW hv).trans
    refine mul_le_mul_of_nonneg_right ((hLabelPrice P (le_max_left P Q)).trans ?_) (bound_nonneg hv)
    rw [← hSum]
    exact le_add_of_nonneg_right (by positivity)
  · intro v b hv
    apply (hCorrected hL hM hf hg hfW hgW hBudget hv).trans
    exact mul_le_mul_of_nonneg_right
      ((add_le_add (hLabelPrice Q (le_max_right P Q)) hWickPrice).trans_eq hSum) (bound_nonneg hv)

end QG.Scalar.Measurements.Laboratory
