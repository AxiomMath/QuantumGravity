import QG.Scalar.Scattering.Trees.Vertices.FastRicci

/-! Temporal projection of the transverse trace-free quadratic Ricci symbol. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel

/-- Subtract the component along the summed covector in both external slots. -/
def fastTemporalPair (r : Index → ℂ) (H : CTensor) : CTensor :=
  Matrix.of fun i j => H i j - r i / r 0 * H 0 j - r j / r 0 * H i 0 +
    (r i / r 0) * (r j / r 0) * H 0 0

private def temporalCovector (r p : Index → ℂ) (i : Index) : ℂ :=
  p i - r i / r 0 * p 0

private def temporalFastRicciTerm (r p q : Index → ℂ) (H K : CTensor) (i j : Index) : ℂ :=
  let D := flatDivergence q H
  let F := flatDivergence p K
  let A (i : Index) := ∑ b, wardSign b * D b * K b i
  let T := ∑ a, ∑ b, wardSign a * wardSign b * H a b * K b a
  let U (i j : Index) := ∑ a, wardSign a * H a j * K a i
  show ℂ from
    -(2 : ℂ)⁻¹ * (temporalCovector r q j * A i + temporalCovector r q i * A j -
      wardDot D q * K j i) -
      (4 : ℂ)⁻¹ * (temporalCovector r p j * temporalCovector r q i * T +
        2 * D j * F i - 2 * wardDot p q * U i j)

private theorem fastTemporalPair_add_sub_rank (r : Index → ℂ) (A B : CTensor)
    (v : Index → ℂ) (hr : r 0 ≠ 0) (i j : Index) :
    fastTemporalPair r (Matrix.of fun i j => A i j + B i j - r j * v i) i j =
      fastTemporalPair r A i j + fastTemporalPair r B i j := by
  have hj : r j - r j / r 0 * r 0 = 0 := by rw [div_mul_cancel₀ _ hr, sub_self]
  calc
    _ = fastTemporalPair r A i j + fastTemporalPair r B i j -
        (r j - r j / r 0 * r 0) * (v i - r i / r 0 * v 0) := by
      simp only [fastTemporalPair, Matrix.of_apply]
      ring
    _ = _ := by rw [hj, zero_mul, sub_zero]

private theorem fastTemporalPair_fastRicciTerm (r p q : Index → ℂ) (H K : CTensor)
    (hH : ∀ i j, H i j = H j i) (hK : ∀ i j, K i j = K j i)
    (hH0 : ∀ i, H 0 i = 0) (hK0 : ∀ i, K 0 i = 0) (i j : Index) :
    fastTemporalPair r (Matrix.of (fastRicciTerm p q H K)) i j =
      temporalFastRicciTerm r p q H K i j := by
  have hHcol (i : Index) : H i 0 = 0 := (hH i 0).trans (hH0 i)
  have hKcol (i : Index) : K i 0 = 0 := (hK i 0).trans (hK0 i)
  have hD : flatDivergence q H 0 = 0 := by simp [flatDivergence, hHcol]
  have hF : flatDivergence p K 0 = 0 := by simp [flatDivergence, hKcol]
  have hUj (i : Index) : (∑ a, wardSign a * H a 0 * K a i) = 0 := by simp [hHcol]
  simp only [fastTemporalPair, fastRicciTerm, temporalFastRicciTerm, temporalCovector,
    Matrix.of_apply, hD, hF, hUj, hKcol, hK0, mul_zero, zero_mul, sub_zero, add_zero]
  ring

private theorem norm_fast_wardSign (i : Index) : ‖wardSign i‖ = 1 := by
  by_cases hi : i = 0 <;> simp [wardSign, hi]

private theorem norm_index_sum_le (v : Index → ℂ) {B : ℝ} (hv : ∀ i, ‖v i‖ ≤ B) :
    ‖∑ i, v i‖ ≤ 4 * B := by
  calc
    _ ≤ ∑ i, ‖v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Index, B := Finset.sum_le_sum fun i _ => hv i
    _ = _ := by simp

private theorem temporalFastRicciTerm_norm_le (M h : ℝ) (hM : 0 ≤ M) (hh : 0 ≤ h)
    (r p q : Index → ℂ) (H K : CTensor)
    (hH : ∀ i j, ‖H i j‖ ≤ M) (hK : ∀ i j, ‖K i j‖ ≤ M)
    (hp : ∀ i, ‖temporalCovector r p i‖ ≤ M*h) (hq : ∀ i, ‖temporalCovector r q i‖ ≤ M*h)
    (hD : ∀ i, ‖flatDivergence q H i‖ ≤ M*h) (hF : ∀ i, ‖flatDivergence p K i‖ ≤ M*h)
    (hDq : ‖wardDot (flatDivergence q H) q‖ ≤ M*h^2) (hpq : ‖wardDot p q‖ ≤ M*h^2)
    (i j : Index) :
    ‖temporalFastRicciTerm r p q H K i j‖ ≤ (4*M^4 + 6*M^3 + M^2)*h^2 := by
  let D := flatDivergence q H
  let F := flatDivergence p K
  let A (i : Index) := ∑ b, wardSign b * D b * K b i
  let T := ∑ a, ∑ b, wardSign a * wardSign b * H a b * K b a
  let U := ∑ a, wardSign a * H a j * K a i
  have hMh : 0 ≤ M*h := mul_nonneg hM hh
  have hA (i : Index) : ‖A i‖ ≤ 4*((M*h)*M) := by
    apply norm_index_sum_le
    intro b
    simp only [norm_mul, norm_fast_wardSign, one_mul]
    exact mul_le_mul (hD b) (hK b i) (norm_nonneg _) hMh
  have hT : ‖T‖ ≤ 4*(4*(M*M)) := by
    apply norm_index_sum_le
    intro a
    apply norm_index_sum_le
    intro b
    simp only [norm_mul, norm_fast_wardSign, one_mul]
    exact mul_le_mul (hH a b) (hK b a) (norm_nonneg _) hM
  have hU : ‖U‖ ≤ 4*(M*M) := by
    apply norm_index_sum_le
    intro a
    simp only [norm_mul, norm_fast_wardSign, one_mul]
    exact mul_le_mul (hH a j) (hK a i) (norm_nonneg _) hM
  let d₁ := temporalCovector r q j * A i
  let d₂ := temporalCovector r q i * A j
  let d₃ := wardDot D q * K j i
  let b₁ := temporalCovector r p j * temporalCovector r q i * T
  let b₂ := 2 * D j * F i
  let b₃ := 2 * wardDot p q * U
  have htermA (i j : Index) :
      ‖temporalCovector r q j * A i‖ ≤ (M*h)*(4*((M*h)*M)) := by
    rw [norm_mul]
    exact mul_le_mul (hq j) (hA i) (norm_nonneg _) hMh
  have hd₃ : ‖d₃‖ ≤ (M*h^2)*M := by
    change ‖wardDot D q * K j i‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul hDq (hK j i) (norm_nonneg _) (by positivity)
  have hb₁ : ‖b₁‖ ≤ (M*h)*(M*h)*(4*(4*(M*M))) := by
    simp only [b₁, norm_mul]
    exact mul_le_mul (mul_le_mul (hp j) (hq i) (norm_nonneg _) hMh) hT
      (norm_nonneg _) (mul_nonneg hMh hMh)
  have hb₂ : ‖b₂‖ ≤ 2*(M*h)*(M*h) := by
    simp only [b₂, norm_mul, Complex.norm_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hD j) (by norm_num)) (hF i)
      (norm_nonneg _) (by positivity)
  have hb₃ : ‖b₃‖ ≤ 2*(M*h^2)*(4*(M*M)) := by
    simp only [b₃, norm_mul, Complex.norm_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpq (by norm_num)) hU
      (norm_nonneg _) (by positivity)
  have hderiv : ‖d₁ + d₂ - d₃‖ ≤ (8*M^3 + M^2)*h^2 := by
    calc
      _ ≤ ‖d₁‖ + ‖d₂‖ + ‖d₃‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (M*h)*(4*((M*h)*M)) + (M*h)*(4*((M*h)*M)) + (M*h^2)*M :=
        add_le_add (add_le_add (htermA i j) (htermA j i)) hd₃
      _ = _ := by ring
  have hprod : ‖b₁ + b₂ - b₃‖ ≤ (16*M^4 + 2*M^2 + 8*M^3)*h^2 := by
    calc
      _ ≤ ‖b₁‖ + ‖b₂‖ + ‖b₃‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (M*h)*(M*h)*(4*(4*(M*M))) + 2*(M*h)*(M*h) + 2*(M*h^2)*(4*(M*M)) :=
        add_le_add (add_le_add hb₁ hb₂) hb₃
      _ = _ := by ring
  change ‖-(2 : ℂ)⁻¹ * (d₁ + d₂ - d₃) - (4 : ℂ)⁻¹ * (b₁ + b₂ - b₃)‖ ≤ _
  calc
    _ ≤ ‖-(2 : ℂ)⁻¹ * (d₁ + d₂ - d₃)‖ + ‖(4 : ℂ)⁻¹ * (b₁ + b₂ - b₃)‖ :=
      norm_sub_le _ _
    _ = (2 : ℝ)⁻¹ * ‖d₁ + d₂ - d₃‖ + (4 : ℝ)⁻¹ * ‖b₁ + b₂ - b₃‖ := by
      simp only [norm_mul, norm_neg, norm_inv, Complex.norm_ofNat]
    _ ≤ (2 : ℝ)⁻¹ * ((8*M^3 + M^2)*h^2) + (4 : ℝ)⁻¹ * ((16*M^4 + 2*M^2 + 8*M^3)*h^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hderiv (by norm_num))
        (mul_le_mul_of_nonneg_left hprod (by norm_num))
    _ = _ := by ring

/-- Bounds on the projected momenta and mixed divergences give a uniform
quadratic bound on the temporally projected Ricci entries. -/
theorem fastTemporalRicci_bound (M : ℝ) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p q : Index → ℂ) (H K : CTensor) (h : ℝ), 0 ≤ h →
      (∀ i j, H i j = H j i) → (∀ i j, K i j = K j i) →
      flatTrace H = 0 → flatTrace K = 0 →
      (∀ i, flatDivergence p H i = 0) → (∀ i, flatDivergence q K i = 0) →
      (∀ i, H 0 i = 0) → (∀ i, K 0 i = 0) →
      (∀ i j, ‖H i j‖ ≤ M) → (∀ i j, ‖K i j‖ ≤ M) →
      let r := fun i => p i + q i
      let D := flatDivergence q H
      let F := flatDivergence p K
      r 0 ≠ 0 →
      (∀ i, ‖p i - r i / r 0 * p 0‖ ≤ M*h ∧ ‖q i - r i / r 0 * q 0‖ ≤ M*h ∧
        ‖D i‖ ≤ M*h ∧ ‖F i‖ ≤ M*h) →
      (‖wardDot D q‖ ≤ M*h^2 ∧ ‖wardDot F p‖ ≤ M*h^2 ∧
        ‖wardDot p q‖ ≤ M*h^2 ∧ ‖wardDot q p‖ ≤ M*h^2) →
      ∀ i j, ‖fastTemporalPair r (quadraticRicci p q H K) i j‖ ≤ C*h^2 := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  refine ⟨2*(4*M^4 + 6*M^3 + M^2), by positivity, ?_⟩
  intro p q H K h hh hHs hKs htH htK hp hq hH0 hK0 hH hK r D F hr hcomponents hdots i j
  have hsplit : quadraticRicci p q H K = Matrix.of
      (fun i j => fastRicciTerm p q H K i j + fastRicciTerm q p K H i j -
        r j * ∑ a, quadraticConnection p q H K a a i) := by
    ext i j
    exact quadraticRicci_split p q H K hHs hKs htH htK hp hq i j
  have hproject : fastTemporalPair r (quadraticRicci p q H K) i j =
      fastTemporalPair r (Matrix.of (fastRicciTerm p q H K)) i j +
        fastTemporalPair r (Matrix.of (fastRicciTerm q p K H)) i j :=
    (congrArg (fun X : CTensor => fastTemporalPair r X i j) hsplit).trans
      (fastTemporalPair_add_sub_rank r (Matrix.of (fastRicciTerm p q H K))
        (Matrix.of (fastRicciTerm q p K H)) (fun i => ∑ a, quadraticConnection p q H K a a i)
        hr i j)
  rw [hproject, fastTemporalPair_fastRicciTerm r p q H K hHs hKs hH0 hK0,
    fastTemporalPair_fastRicciTerm r q p K H hKs hHs hK0 hH0]
  obtain ⟨hDq, hFp, hpq, hqp⟩ := hdots
  have hp' (i : Index) := (hcomponents i).1
  have hq' (i : Index) := (hcomponents i).2.1
  have hD (i : Index) := (hcomponents i).2.2.1
  have hF (i : Index) := (hcomponents i).2.2.2
  have hfirst := temporalFastRicciTerm_norm_le M h hM₀ hh r p q H K hH hK hp' hq' hD hF hDq hpq i j
  have hsecond := temporalFastRicciTerm_norm_le M h hM₀ hh r q p K H hK hH hq' hp' hF hD hFp hqp i j
  exact (norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans_eq (by ring))

end QG.Scalar.Scattering
