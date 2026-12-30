import QG.Scalar.Scattering.Trees.Vertices.FastNullPair

/-! Contractions with a transverse tensor on the signed null-pair region. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel

private theorem normWardSign (i : Index) : ‖wardSign i‖ = 1 := by
  by_cases hi : i = 0 <;> simp [wardSign, hi]

private theorem normIndexSum_le (f : Index → ℂ) {C : ℝ} (hf : ∀ i, ‖f i‖ ≤ C) :
    ‖∑ i, f i‖ ≤ 4 * C := by
  calc
    _ ≤ ∑ i, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Index, C := Finset.sum_le_sum fun i _ => hf i
    _ = _ := by simp [Index]

private theorem wardDotDivergence (H : CTensor) (a b : Index → ℂ) :
    wardDot (flatDivergence a H) b = ∑ i, ∑ j, flatRaise H i j * a i * b j := by
  simp only [wardDot, flatDivergence, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [flatRaise_apply]
  ring

private theorem wardDotDivergence_comm (H : CTensor) (hH : ∀ i j, H i j = H j i)
    (a b : Index → ℂ) :
    wardDot (flatDivergence a H) b = wardDot (flatDivergence b H) a := by
  rw [wardDotDivergence, wardDotDivergence, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [flatRaise_apply, flatRaise_apply, hH j i]
  ring

/-- Pointwise estimates on signed null four-momenta with fixed absolute energy
margins. The divergence and projection cost one power of `h`, while the
double contractions cost two. One constant depending on `δ` and `M` works
for all momenta, indices and transverse symmetric tensors in the statement. -/
theorem fastNullContraction_bounds {δ : ℝ} (hδ : 0 < δ) (M : ℝ) (hM : 1 ≤ M) :
    ∃ L : ℝ, M ≤ L ∧ ∀ P Q : Four, minkowski P P = 0 → minkowski Q Q = 0 →
      |P.1| ∈ Icc δ 1 → |Q.1| ∈ Icc δ 1 →
      let p := fun i => Complex.I * momentumCovector P i
      let q := fun i => Complex.I * momentumCovector Q i
      let r := fun i => p i + q i
      let h := Real.sqrt |minkowski (P + Q) (P + Q)|
      ‖wardDot p q‖ ≤ L * h ^ 2 ∧
        (P.1 ≤ -δ → Q.1 ≤ -δ → r 0 ≠ 0 ∧ ∀ i, ‖p i - r i / r 0 * p 0‖ ≤ L * h) ∧
        ∀ H : CTensor, (∀ i j, H i j = H j i) → (∀ i j, ‖H i j‖ ≤ M) →
          (∀ i, flatDivergence p H i = 0) → (∀ i, ‖flatDivergence q H i‖ ≤ L * h) ∧
          ‖wardDot (flatDivergence q H) q‖ ≤ L * h ^ 2 ∧
          ‖∑ i, ∑ j, flatRaise H i j * q i * q j‖ ≤ L * h ^ 2 := by
  obtain ⟨A, hA, hPair⟩ := fastNullPair_bounds hδ
  let R := A / (2 * δ)
  let D := 4 * (A * M)
  let E := 4 * (D * A)
  let L := max M (max R (max D E))
  have hML : M ≤ L := le_max_left _ _
  have hRL : R ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hDL : D ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hEL : E ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hA₀ := zero_le_one.trans hA
  refine ⟨L, hML, ?_⟩
  intro P Q hP hQ hPt hQt p q r h
  obtain ⟨hpTime, hp, hDif, hWard⟩ := hPair P Q hP hQ hPt hQt
  have hp₀ : p 0 ≠ 0 := norm_pos_iff.mp (hδ.trans_le hpTime)
  have hh : 0 ≤ h := Real.sqrt_nonneg _
  let d := fun i => q i - q 0 / p 0 * p i
  have hd (i : Index) : ‖d i‖ ≤ A * h := hDif i
  refine ⟨hWard.trans ?_, ?_, ?_⟩
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right (hM.trans hML) (sq_nonneg h)
  · intro hPneg hQneg
    have hTime : 2 * δ ≤ ‖r 0‖ := fastNullPair_negativeTime_sum P Q hPneg hQneg
    have hrPos : 0 < ‖r 0‖ := (mul_pos zero_lt_two hδ).trans_le hTime
    have hr₀ : r 0 ≠ 0 := norm_pos_iff.mp hrPos
    refine ⟨hr₀, fun i => ?_⟩
    have hId : p i - r i / r 0 * p 0 = -(p 0 / r 0 * d i) := by
      have hSum : p 0 + q 0 ≠ 0 := hr₀
      dsimp only [r, d]
      field_simp [hp₀, hSum]
      ring
    have hRatio : ‖p 0 / r 0‖ ≤ 1 / (2 * δ) := by
      rw [norm_div]
      exact (div_le_div_of_nonneg_right (hp 0) hrPos.le).trans
        (div_le_div_of_nonneg_left zero_le_one (mul_pos zero_lt_two hδ) hTime)
    calc
      _ = ‖p 0 / r 0‖ * ‖d i‖ := by rw [hId, norm_neg, norm_mul]
      _ ≤ (1 / (2 * δ)) * (A * h) :=
        mul_le_mul hRatio (hd i) (norm_nonneg _) (by positivity)
      _ = R * h := by dsimp only [R]; ring
      _ ≤ L * h := mul_le_mul_of_nonneg_right hRL hh
  · intro H hSym hH hTrans
    have hDq : flatDivergence q H = flatDivergence d H := by
      funext i
      have hLinear : flatDivergence d H i =
          flatDivergence q H i - (q 0 / p 0) * flatDivergence p H i := by
        simp only [flatDivergence, d, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hLinear, hTrans i, mul_zero, sub_zero]
    have hLin (i : Index) : ‖flatDivergence d H i‖ ≤ D * h := by
      calc
        _ ≤ 4 * (A * h * M) := by
          apply normIndexSum_le
          intro j
          simp only [norm_mul, normWardSign, one_mul]
          exact mul_le_mul (hd j) (hH j i) (norm_nonneg _) (mul_nonneg hA₀ hh)
        _ = _ := by dsimp only [D]; ring
    have hQuad : ‖wardDot (flatDivergence d H) d‖ ≤ E * h ^ 2 := by
      calc
        _ ≤ 4 * (D * h * (A * h)) := by
          apply normIndexSum_le
          intro i
          simp only [norm_mul, normWardSign, one_mul]
          exact mul_le_mul (hLin i) (hd i) (norm_nonneg _) (by positivity)
        _ = _ := by dsimp only [E]; ring
    have hReduce : wardDot (flatDivergence q H) q = wardDot (flatDivergence d H) d := by
      calc
        _ = wardDot (flatDivergence d H) q := by rw [hDq]
        _ = wardDot (flatDivergence q H) d := wardDotDivergence_comm H hSym d q
        _ = _ := by rw [hDq]
    have hQuadL := hQuad.trans (mul_le_mul_of_nonneg_right hEL (sq_nonneg h))
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rw [hDq]
      exact (hLin i).trans (mul_le_mul_of_nonneg_right hDL hh)
    · rwa [hReduce]
    · rw [← wardDotDivergence H q q, hReduce]
      exact hQuadL

end QG.Scalar.Scattering
