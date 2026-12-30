import QG.Scalar.Measurements.Survey.Apparatus.PilotSeparatedSymbol
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSymbol

/-! Telescoping the two literal cubic rows in separated synthesis norm. -/

noncomputable section

open MeasureTheory Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel
set_option autoImplicit false

variable {I : Type} {μ : Measure Space3}

private theorem mul_difference {F F₀ G G₀ : Space3 → I → ℂ} {A a B b : ℝ}
    (hF₀ : GrazingSeparatedBound μ F₀ A) (hG : GrazingSeparatedBound μ G B)
    (hF : GrazingSeparatedBound μ (fun x i => F x i - F₀ x i) a)
    (hG₀ : GrazingSeparatedBound μ (fun x i => G x i - G₀ x i) b) :
    GrazingSeparatedBound μ (fun x i => F x i * G x i - F₀ x i * G₀ x i) (a * B + A * b) := by
  apply ((hF.mul hG).add (hF₀.mul hG₀)).congr
  exact ae_of_all μ fun x => funext fun i => by ring

private theorem scale_powers {M K w ε : ℝ} (hM : 1 ≤ M) (hK : 0 ≤ K) (hw : 0 ≤ w)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    0 ≤ M ^ 4 * K ^ 3 * w * ε ∧
      (M * K * w) * (M * K * ε * (M * K * ε)) +
        (M * K * ε) * ((M * K * w) * (M * K * ε) + (M * K * ε) * (M * K * w)) ≤
      3 * (M * K) ^ 3 * w * ε := by
  have hM0 : 0 ≤ M := by linarith
  refine ⟨by positivity, ?_⟩
  have hq : ε * ε ≤ ε := mul_le_of_le_one_right hε hε₁
  calc
    _ = (3 * (M * K) ^ 3 * w) * (ε * ε) := by ring
    _ ≤ 3 * (M * K) ^ 3 * w * ε := mul_le_mul_of_nonneg_left hq (by positivity)

/-- The separate Cartesian coefficient estimates for (n_i/r),
(y\cdot\xi), (y\times\xi) and (P_y\xi). The frozen and variable
bounds include the angular gain on each cross and projection factor. -/
theorem grazingCubicVariation_of_factors (ξ : I → Space3) (z : Space3)
    {M K w ε : ℝ} (hM : 1 ≤ M) (hK : 0 ≤ K) (hw : 0 ≤ w) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hSmall : w + ε ≤ 1)
    (ann : ∀ᵐ x ∂μ, x ≠ 0) (hz : z ≠ 0)
    (A : ∀ i : Axis, GrazingSeparatedBound μ
      (fun _ (_ : I) => ((‖z‖⁻¹ * grazingUnitRadius z i : ℝ) : ℂ)) M)
    (dA : ∀ i : Axis, GrazingSeparatedBound μ
      (fun x (_ : I) => ((‖x‖⁻¹ * grazingUnitRadius x i - ‖z‖⁻¹ * grazingUnitRadius z i : ℝ) : ℂ))
      (M * w))
    (R₀ : GrazingSeparatedBound μ (fun _ p => (⟪z, ξ p⟫_ℝ : ℂ)) (M * K))
    (dR : GrazingSeparatedBound μ (fun x p => ((⟪x, ξ p⟫_ℝ - ⟪z, ξ p⟫_ℝ : ℝ) : ℂ)) (M * K * w))
    (G : ∀ i : Axis, GrazingSeparatedBound μ (fun x p => (grazingCross x (ξ p) i : ℂ)) (M * K * ε))
    (G₀ : ∀ i : Axis, GrazingSeparatedBound μ (fun _ p => (grazingCross z (ξ p) i : ℂ)) (M * K * ε))
    (dG : ∀ i : Axis, GrazingSeparatedBound μ
      (fun x p => ((grazingCross x (ξ p) i - grazingCross z (ξ p) i : ℝ) : ℂ)) (M * K * w))
    (T₀ : ∀ i : Axis, GrazingSeparatedBound μ (fun _ p => (grazingAngularPart z (ξ p) i : ℂ)) (M * K * ε))
    (dT : ∀ i : Axis, GrazingSeparatedBound μ
      (fun x p => ((grazingAngularPart x (ξ p) i - grazingAngularPart z (ξ p) i : ℝ) : ℂ)) (M * K * w))
    (i j : Axis) :
    GrazingSeparatedBound μ (fun x p => grazingCubicSymbol x (ξ p) i j - grazingCubicSymbol z (ξ p) i j)
      (32 * M ^ 4 * K ^ 3 * w * ε) := by
  let a (x : Space3) (i : Axis) := ((‖x‖⁻¹ * grazingUnitRadius x i : ℝ) : ℂ)
  let r (x : Space3) (p : I) := (⟪x, ξ p⟫_ℝ : ℂ)
  let g (x : Space3) (p : I) (i : Axis) := (grazingCross x (ξ p) i : ℂ)
  let t (x : Space3) (p : I) (i : Axis) := (grazingAngularPart x (ξ p) i : ℂ)
  have hM0 : 0 ≤ M := by linarith
  have hNonneg : 0 ≤ M ^ 4 * K ^ 3 * w * ε := (scale_powers hM hK hw hε hε₁).1
  have hT₀' (k : Axis) : GrazingSeparatedBound μ (fun _ p => t z p k) (M * K * ε) := T₀ k
  have hT (k : Axis) : GrazingSeparatedBound μ (fun x p => t x p k) (M * K * (w + ε)) := by
    refine (((dT k).add (T₀ k)).congr ?_).mono (by ring_nf; rfl)
    exact ae_of_all μ fun x => funext fun p => by simp [t]
  have hMixed (k l v : Axis) :
      GrazingSeparatedBound μ (fun x p => a x k * (g x p v * (g x p l * g x p l)) -
        a z k * (g z p v * (g z p l * g z p l))) (4 * (M ^ 4 * K ^ 3 * w * ε)) := by
    have p₂ := mul_difference (G₀ l) (G l)
      (by simpa only [Complex.ofReal_sub] using dG l) (by simpa only [Complex.ofReal_sub] using dG l)
    have p₃ := mul_difference (G₀ v) ((G l).mul (G l))
      (by simpa only [Complex.ofReal_sub] using dG v) p₂
    refine (mul_difference (A k) ((G v).mul ((G l).mul (G l)))
      (by simpa only [Complex.ofReal_sub] using dA k)
      (p₃.mono (scale_powers hM hK hw hε hε₁).2)).mono ?_
    have hε3 : ε ^ 3 ≤ ε := by
      calc
        ε ^ 3 = ε * (ε * ε) := by ring
        _ ≤ ε * ε := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hε hε₁) hε
        _ ≤ ε := mul_le_of_le_one_right hε hε₁
    calc
      _ = (M ^ 4 * K ^ 3 * w) * ε ^ 3 + 3 * (M ^ 4 * K ^ 3 * w) * ε := by ring
      _ ≤ (M ^ 4 * K ^ 3 * w) * ε + 3 * (M ^ 4 * K ^ 3 * w) * ε :=
        add_le_add_left (mul_le_mul_of_nonneg_left hε3 (by positivity : 0 ≤ M ^ 4 * K ^ 3 * w)) _
      _ = _ := by ring
  have hTangential (k v : Axis) :
      GrazingSeparatedBound μ (fun x p => r x p * (t x p k * g x p v) - r z p * (t z p k * g z p v))
        (3 * (M ^ 4 * K ^ 3 * w * ε)) := by
    have p₂ := mul_difference (hT₀' k) (G v)
      (by simpa only [Complex.ofReal_sub] using dT k) (by simpa only [Complex.ofReal_sub] using dG v)
    refine (mul_difference R₀ ((hT k).mul (G v))
      (by simpa only [Complex.ofReal_sub] using dR) p₂).mono ?_
    have hM3 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by decide)
    calc
      _ = (M ^ 3 * K ^ 3 * w * ε) * (w + ε) + 2 * (M ^ 3 * K ^ 3 * w * ε) := by ring
      _ ≤ (M ^ 3 * K ^ 3 * w * ε) * 1 + 2 * (M ^ 3 * K ^ 3 * w * ε) :=
        add_le_add_left (mul_le_mul_of_nonneg_left hSmall (by positivity : 0 ≤ M ^ 3 * K ^ 3 * w * ε)) _
      _ = 3 * (M ^ 3 * K ^ 3 * w * ε) := by ring
      _ ≤ _ := by gcongr
  let c (k v l : Axis) (x : Space3) (p : I) :=
    a x k * (g x p v * (g x p l * g x p l)) - a z k * (g z p v * (g z p l * g z p l))
  let d (k v : Axis) (x : Space3) (p : I) :=
    r x p * (t x p k * g x p v) - r z p * (t z p k * g z p v)
  have hSum := (((((hMixed i 0 j).add (hMixed i 1 j)).add (hMixed i 2 j)).add
    (((hMixed j 0 i).add (hMixed j 1 i)).add (hMixed j 2 i))).add
    (((hTangential i j).add (hTangential j i)).negate)).smul Complex.I
  refine (hSum.congr ?_).mono ?_
  · filter_upwards [ann] with x hx
    funext p
    have hrad (y : Space3) (hy : y ≠ 0) : ‖y‖ * ⟪grazingUnitRadius y, ξ p⟫_ℝ = ⟪y, ξ p⟫_ℝ := by
      rw [← real_inner_smul_left, grazingUnitRadius_scale hy]
    change Complex.I * (((c i j 0 x p + c i j 1 x p) + c i j 2 x p) +
      ((c j i 0 x p + c j i 1 x p) + c j i 2 x p) - (d i j x p + d j i x p)) = _
    simp only [grazingCubicSymbol]
    simp only [a, r, g, t, c, d, grazingMixedSymbol, grazingTangentialSymbol, grazingSymmetricProduct,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ← mul_assoc, hrad x hx, hrad z hz,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow]
    ring
  · rw [Complex.norm_I, one_mul]
    linarith


end QG.Scalar.Laboratory.NativePilotAdmission
