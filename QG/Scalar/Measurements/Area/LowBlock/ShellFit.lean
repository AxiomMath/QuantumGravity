import QG.Scalar.Measurements.Area.LowBlock.ShellTarget
import QG.Scalar.Measurements.Area.LowBlock.PairDensity
import QG.Scalar.Measurements.Area.LowBlock.JointPolynomial

/-! Exact moment fitting for the physical pair measure at one band scale. -/

noncomputable section

open MeasureTheory Polynomial QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Boson.Removal
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Area.LowBlock

open Exterior (radialMoment whiteRadialEquiv)
open private mixedNormalization from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice

private theorem shell_fit_budget (c : Constants) {a R : ℝ} (ha : 512 ≤ a)
    (hNormalization : (2*mixedNormalization c)⁻¹ ≤ a) (hR : a^400 ≤ R) :
    let m := ⌈a^8⌉₊
    (m : ℝ)^18 + shellTargetExponent c a R m ≤ ((m : ℝ)+2+1/64)*R := by
  intro m
  have ha₁ : 1 ≤ a := by linarith
  have ha₀ := zero_le_one.trans ha₁
  have hmono {p q : ℕ} (hpq : p ≤ q) : a^p ≤ a^q := pow_le_pow_right₀ ha₁ hpq
  have hceil : (m : ℝ) ≤ a^8+1 := (Nat.ceil_lt_add_one (pow_nonneg ha₀ 8)).le
  have hA8 : 3 ≤ a^8 := (show 3 ≤ a by linarith).trans (le_self_pow₀ ha₁ (by decide))
  have hM : (m : ℝ)+2 ≤ a^9 := calc
    _ ≤ 2*a^8 := by linarith
    _ ≤ a*a^8 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ha₀ _)
    _ = _ := by ring
  have hz : 0 ≤ R := (pow_nonneg ha₀ 400).trans hR
  have hSqrt : a^200 ≤ Real.sqrt R := by
    apply (sq_le_sq₀ (pow_nonneg ha₀ _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hz, show (a^200)^2 = a^400 by ring]
    exact hR
  have hSqrtOne : 1 ≤ Real.sqrt R := (one_le_pow₀ ha₁).trans hSqrt
  have hPow : (m : ℝ)^18 ≤ a^199 := calc
    _ ≤ (a^9)^18 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
    _ = a^162 := by ring
    _ ≤ _ := hmono (by decide)
  have hSmall : (m : ℝ)+2 ≤ a^199 := hM.trans (hmono (by decide))
  have hLinear : ((m : ℝ)+1)*a ≤ a^199 := calc
    _ ≤ a^9*a := mul_le_mul_of_nonneg_right (by linarith) ha₀
    _ = a^10 := by ring
    _ ≤ _ := hmono (by decide)
  have hNorm : (2*mixedNormalization c)⁻¹ ≤ a^199 :=
    hNormalization.trans (le_self_pow₀ ha₁ (by decide))
  have hFive : 5*a^199*Real.sqrt R ≤ R/64 := by
    have hScaled : 320*a^199 ≤ Real.sqrt R := calc
      _ ≤ a*a^199 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ha₀ _)
      _ = a^200 := by ring
      _ ≤ _ := hSqrt
    have hMul := mul_le_mul_of_nonneg_right hScaled (Real.sqrt_nonneg R)
    rw [← pow_two, Real.sq_sqrt hz] at hMul
    linarith only [hMul]
  have hSqrtMul : (1 : ℝ)*a^199 ≤ Real.sqrt R*a^199 :=
    mul_le_mul_of_nonneg_right hSqrtOne (pow_nonneg ha₀ _)
  have hLast : ((m : ℝ)+2)*Real.sqrt R ≤ a^199*Real.sqrt R :=
    mul_le_mul_of_nonneg_right hSmall (Real.sqrt_nonneg R)
  unfold shellTargetExponent
  nlinarith only [hPow, hSmall, hLinear, hNorm, hFive, hSqrtMul, hLast]

/-- The radial fit and the separated pair polynomial on the same shell.
The coefficient bound and threshold are uniform over the scale, row and target. -/
theorem exists_shellFit (c : Constants) :
    ∃ A : ℝ, ∀ a ≥ A, ∀ {L R t : ℝ} {cut : ShearCut},
      a^400 ≤ R → BandScale cut L R t →
      ∀ (j : ModeIndex), (j.degree : ℝ) ≤ a →
      ∀ y : realFrameSpace, ‖y‖ ≤ 1 →
      let m := ⌈a^8⌉₊
      ∃ Q : ℝ[X], Q.natDegree ≤ m^5 ∧
        (∀ s : ℕ, s ≤ m →
          (-2*mixedNormalization c*t^(s+2)) *
            (∫ x, x^s*Q.eval (x^2) ∂pairRadialMeasure (harmonicLiftDegree j)) =
          ⟪radialMoment a s, whiteRadialEquiv y j⟫_ℝ) ∧
        ∃ d : Component → CartIndex (jointDegree m) → CartIndex (jointDegree m) → ℝ,
          (∀ h i l, |d h i l| ≤ Real.exp (((m : ℝ)+2+1/64)*R)) ∧
          ∀ h x z, -x-z ≠ 0 →
            (∑ i, ∑ l, (d h i l : ℂ)*fourierMonomial i x*fourierMonomial l z) =
              conj (Complex.I*Exterior.whiteSlotAxis j) * (jointValue j Q h (-x-z) x : ℂ) := by
  obtain ⟨Kμ,hμ⟩ := pairRadialMeasure_bounds
  obtain ⟨Kp,hp⟩ := exists_jointExpansion
  let K := max 1024 (max Kμ Kp)
  refine ⟨max (K : ℝ) (2*mixedNormalization c)⁻¹,
    fun a ha L R t cut hR b j hj y hy => ?_⟩
  set m := ⌈a^8⌉₊
  have hKa : (K : ℝ) ≤ a := (le_max_left _ _).trans ha
  have hKLarge : (1024 : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast le_max_left 1024 (max Kμ Kp)
  have haLarge := hKLarge.trans hKa
  have ha₁ : 1 ≤ a := by linarith
  have ha₀ := zero_le_one.trans ha₁
  have hCeil : a^8 ≤ (m : ℝ) := Nat.le_ceil _
  have hKm : K ≤ m := by
    exact_mod_cast hKa.trans ((le_self_pow₀ ha₁ (by decide : (8 : ℕ) ≠ 0)).trans hCeil)
  have hjLift : harmonicLiftDegree j ≤ j.degree+3 := by
    unfold harmonicLiftDegree
    split <;> omega
  have hDegree : harmonicLiftDegree j ≤ m := by
    have hSquare : a+3 ≤ a^2 := by nlinarith only [mul_nonneg (show 0 ≤ a-2 by linarith) ha₀, haLarge]
    have hj' : (harmonicLiftDegree j : ℝ) ≤ a+3 := by
      exact (by exact_mod_cast hjLift : (harmonicLiftDegree j : ℝ) ≤ (j.degree : ℝ)+3).trans
        (by linarith only [hj])
    exact_mod_cast hj'.trans (hSquare.trans ((pow_le_pow_right₀ ha₁ (by decide : 2 ≤ 8)).trans hCeil))
  have hKμ : Kμ ≤ m := ((le_max_left Kμ Kp).trans (le_max_right 1024 _)).trans hKm
  have hKp : Kp ≤ m := ((le_max_right Kμ Kp).trans (le_max_right 1024 _)).trans hKm
  obtain ⟨hs,hmass,hfloor⟩ := hμ m hKμ _ hDegree
  let target := shellTarget c a t m j y
  obtain ⟨Q,hQ,hfit,hcoeff⟩ :=
    radialMomentPolynomial ((le_max_left 1024 _).trans hKm) _ hs hmass hfloor target
  obtain ⟨d,hd,hexpand⟩ := hp m hKp j hDegree Q hQ ‖target‖ (norm_nonneg _) hcoeff
  refine ⟨Q,hQ,fun s hs => ?_,d,fun h i l => (hd h i l).trans ?_,hexpand⟩
  · let i : Fin (m+1) := ⟨s, Nat.lt_succ_of_le hs⟩
    rw [show (∫ x, x^s*Q.eval (x^2) ∂pairRadialMeasure (harmonicLiftDegree j)) = target i from hfit i]
    exact shellTarget_apply c a t m j y i b.pos
  · calc
      _ ≤ Real.exp ((m : ℝ)^18) * Real.exp (shellTargetExponent c a R m) :=
        mul_le_mul_of_nonneg_left (shellTarget_norm_le c b ha₁ m j y hy) (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (shell_fit_budget c (by linarith)
          ((le_max_right _ _).trans ha) hR)

end QG.Scalar.Measurements.Area.LowBlock
