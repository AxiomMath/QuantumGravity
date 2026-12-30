import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityBounds

/-! Weak two-direction estimate for the four terms of the actual center
Hessian. The two center wave factors are estimated in L². -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private weakHilbert weakNorm weakNorm_nonneg weakPair_abs
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private centerPair centerPair_apply intensity localDensity localDensityDeriv
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

private theorem centerPair_abs (U : E →L[ℝ] PiLp 2 (fun _ : Component => ℂ)) (v w : E) :
    |centerPair U v w| ≤ 2 * (‖U v‖ * ‖U w‖) := by
  rw [centerPair_apply, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)

private theorem abs_add_four (a b c d : ℝ) :
    |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le a b, abs_add_le (a + b) c, abs_add_le (a + b + c) d]

/-- A weak contraction of the localized output and the four pairwise
center intensity contractions give a degree-uniform weak Hessian estimate.
This form bounds the integral of the pointwise scalar Hessian directly. -/
theorem trialEinsteinCenterHessian_integral_bound (c : Constants) {K D : ℝ}
    (hK : 1 ≤ K) (hD : 0 ≤ D) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {η θ θ' : Space3 → ℝ} {A R : ℝ}
      (L : TrialEinsteinCenterOperators η θ θ' A R) (N : ℕ) {t β : ℝ} (x : E),
      0 ≤ β → β ≤ t → K * t ≤ r → ‖x‖ ≤ t → weakNorm x ≤ t →
      (∀ b, ‖L.localize b‖ ≤ K) →
      (∀ b z, weakNorm (L.localize b z) ≤ K * weakNorm z) →
      (∀ v w : E, Integrable (fun b => ‖L.wave b v‖ * ‖L.wave b w‖)) →
      (∀ v w : E, (∫ b, ‖L.wave b v‖ * ‖L.wave b w‖) ≤ D * weakNorm v * weakNorm w) →
      (∀ v w : E, AEStronglyMeasurable (fun b => trialEinsteinCenterHessian L c N β x b v w) volume) →
      ∀ v w : E, |∫ b, trialEinsteinCenterHessian L c N β x b v w| ≤
        C * t ^ 5 * weakNorm v * weakNorm w := by
  obtain ⟨r, B, hr, hB, hDensity⟩ := trialEinsteinDensity_bounds c
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let W := ‖weakHilbert‖ + 1
  have hW : 0 < W := by dsimp [W]; positivity
  let C := D * (B * K ^ 5 + (2 * (2 * W * B * K ^ 5)) +
    2 * (B * K ^ 5) + (2 * (2 * W * B * K ^ 5))) + 1
  refine ⟨r, C, hr, by dsimp [C]; positivity, ?_⟩
  intro η θ θ' A R L N t β x hβ hβt htR hxt hxtw hKs hKw hI hL hMeas v w
  have ht := hβ.trans hβt
  have hv := weakNorm_nonneg v
  have hw := weakNorm_nonneg w
  have hβKt : β ≤ K * t := hβt.trans (le_mul_of_one_le_left ht hK)
  have hLoc (b : Space3) : ‖L.localize b x‖ ≤ K * t :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hKs b) hxt (norm_nonneg _) hK₀.le)
  have hWeak (z : E) : weakNorm z ≤ W * ‖z‖ := (weakHilbert.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (by dsimp [W]; linarith) (norm_nonneg _))
  let P := B * K ^ 5
  let Q := 2 * W * B * K ^ 5
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hZ (b : Space3) : |localDensity c N β (L.localize b) x| ≤ P * t ^ 5 := by
    have h := (hDensity N (K * t) β _ hβ hβKt (hLoc b) htR).1
    exact h.trans_eq (by dsimp [P]; ring)
  have hZ₁ (b : Space3) (u : E) :
      |localDensityDeriv c N β (L.localize b) x u| ≤ Q * t ^ 4 * weakNorm u := by
    have h := (hDensity N (K * t) β _ hβ hβKt (hLoc b) htR).2.1
    have hg := (hWeak _).trans (mul_le_mul_of_nonneg_left h hW.le)
    change |trialWeakPhasePair (trialEinsteinDensityGradient c N β (L.localize b x)) (L.localize b u)| ≤ _
    exact (weakPair_abs _ _).trans ((mul_le_mul_of_nonneg_left (mul_le_mul hg (hKw b u)
      (weakNorm_nonneg _) (by positivity)) (by norm_num)).trans_eq (by dsimp [Q]; ring))
  have hZ₂ (b : Space3) :
      |fderiv ℝ (fderiv ℝ (trialEinsteinDensity c N β))
        (L.localize b x) (L.localize b v) (L.localize b w)| ≤ P * t ^ 3 * weakNorm v * weakNorm w := by
    have h := (hDensity N (K * t) β _ hβ hβKt (hLoc b) htR).2.2 (L.localize b v) (L.localize b w)
    exact h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (hKw b v) (by positivity))
      (hKw b w) (weakNorm_nonneg _) (by positivity)).trans_eq (by dsimp [P]; ring))
  let u (z : E) (b : Space3) := ‖L.wave b z‖
  let A₁ := P * t ^ 3 * weakNorm v * weakNorm w
  let A₂ := 2 * (Q * t ^ 4 * weakNorm w)
  let A₃ := 2 * (P * t ^ 5)
  let A₄ := 2 * (Q * t ^ 4 * weakNorm v)
  let bound (b : Space3) :=
    A₁ * (u x b * u x b) + A₂ * (u x b * u v b) +
      A₃ * (u v b * u w b) + A₄ * (u x b * u w b)
  have hPoint (b : Space3) : |trialEinsteinCenterHessian L c N β x b v w| ≤ bound b := by
    rw [trialEinsteinCenterHessian_apply]
    apply (abs_add_four _ _ _ _).trans
    simp only [abs_mul, intensity, abs_of_nonneg (sq_nonneg (‖L.wave b x‖))]
    have hm {a b c d : ℝ} (h₁ : a ≤ c) (h₂ : b ≤ d) (h₃ : 0 ≤ b) (h₄ : 0 ≤ c) :
        a * b ≤ c * d := mul_le_mul h₁ h₂ h₃ h₄
    have h₁ := mul_le_mul_of_nonneg_left (hZ₂ b) (sq_nonneg (u x b))
    have h₂ := hm (centerPair_abs (L.wave b) x v) (hZ₁ b w) (abs_nonneg _) (by positivity)
    have h₃ := hm (hZ b) (centerPair_abs (L.wave b) v w) (abs_nonneg _) (by positivity)
    have h₄ := hm (hZ₁ b v) (centerPair_abs (L.wave b) x w) (abs_nonneg _) (by positivity)
    have hAdd := add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄
    refine hAdd.trans_eq ?_
    dsimp only [bound, A₁, A₂, A₃, A₄, u]
    ring
  have hBound : Integrable bound :=
    ((((hI x x).const_mul A₁).add ((hI x v).const_mul A₂)).add ((hI v w).const_mul A₃)).add
      ((hI x w).const_mul A₄)
  have hX := weakNorm_nonneg x
  have hXX := (hL x x).trans (mul_le_mul (mul_le_mul_of_nonneg_left hxtw hD) hxtw hX (by positivity))
  have hXV := (hL x v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxtw hD) hv)
  have hXW := (hL x w).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxtw hD) hw)
  have hIntegrable := hBound.mono' (hMeas v w)
    (Eventually.of_forall fun b => by simpa only [Real.norm_eq_abs] using hPoint b)
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ b, ‖trialEinsteinCenterHessian L c N β x b v w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ b, bound b := integral_mono hIntegrable.norm hBound (fun b => by
      simpa only [Real.norm_eq_abs] using hPoint b)
    _ = A₁ * (∫ b, u x b * u x b) + A₂ * (∫ b, u x b * u v b) +
        A₃ * (∫ b, u v b * u w b) + A₄ * (∫ b, u x b * u w b) := by
      let f₁ := fun b => A₁ * (u x b * u x b)
      let f₂ := fun b => A₂ * (u x b * u v b)
      let f₃ := fun b => A₃ * (u v b * u w b)
      let f₄ := fun b => A₄ * (u x b * u w b)
      have hf₁ : Integrable f₁ := (hI x x).const_mul A₁
      have hf₂ : Integrable f₂ := (hI x v).const_mul A₂
      have hf₃ : Integrable f₃ := (hI v w).const_mul A₃
      have hf₄ : Integrable f₄ := (hI x w).const_mul A₄
      change (∫ b, (f₁ + f₂ + f₃ + f₄) b) = _
      calc
        _ = (∫ b, (f₁ + f₂ + f₃) b) + ∫ b, f₄ b := integral_add ((hf₁.add hf₂).add hf₃) hf₄
        _ = ((∫ b, (f₁ + f₂) b) + ∫ b, f₃ b) + ∫ b, f₄ b :=
          congrArg (· + ∫ b, f₄ b) (integral_add (hf₁.add hf₂) hf₃)
        _ = (((∫ b, f₁ b) + ∫ b, f₂ b) + ∫ b, f₃ b) + ∫ b, f₄ b :=
          congrArg (fun s => (s + ∫ b, f₃ b) + ∫ b, f₄ b) (integral_add hf₁ hf₂)
        _ = _ := by simp only [f₁, f₂, f₃, f₄, integral_const_mul]
    _ ≤ A₁ * (D * t * t) + A₂ * (D * t * weakNorm v) +
        A₃ * (D * weakNorm v * weakNorm w) + A₄ * (D * t * weakNorm w) :=
      add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hXX (by dsimp [A₁]; positivity))
        (mul_le_mul_of_nonneg_left hXV (by dsimp [A₂]; positivity)))
        (mul_le_mul_of_nonneg_left (hL v w) (by dsimp [A₃]; positivity)))
        (mul_le_mul_of_nonneg_left hXW (by dsimp [A₄]; positivity))
    _ = (C - 1) * t ^ 5 * weakNorm v * weakNorm w := by dsimp [A₁, A₂, A₃, A₄, C, P, Q]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
        (by positivity)) hv) hw

end QG.Scalar.Scattering
