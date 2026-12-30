import QG.Geometry.Constraints.FrameGeometry
import QG.Geometry.Constraints.SpinDivergence

/-! The pointwise spinorial momentum current and its divergence. -/

noncomputable section

open Matrix

namespace QG.Geometry

open ScalarModel

private theorem pauli_const_smooth (n : ℕ) (a : Axis) :
    MatSmooth n (fun _ => pauli a) :=
  fun _ _ => contDiff_const

theorem momCurrent_smooth {n : ℕ} {P F : Metric3} {ψ : SpinField}
    (hp : MatSmooth n P) (hF : MatSmooth n F) (hψ : SpinSmooth n ψ) (i : Axis) :
    ContDiff ℝ n (momCurrent P F ψ i) := by
  unfold momCurrent
  exact ContDiff.sum fun j _ => ContDiff.sum fun a _ =>
    ((hp i j).mul (hF a j)).mul (spinPair_smooth hψ (pauli_const_smooth n a) hψ)

private theorem momCurrent_eq_frame {P F : Metric3} (ψ : SpinField) (i : Axis) (x : Space3)
    (hs : (P x).IsSymm) :
    momCurrent P F ψ i x =
      ∑ a, (F x * P x) a i * spinPair (ψ x) (pauli a) (ψ x) := by
  simp only [momCurrent, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j a => P x i j * F x a j * spinPair (ψ x) (pauli a) (ψ x))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs.apply j i, mul_comm (P x j i)]

private theorem partialD_pauli_diag {Ω : Axis → Metric3} {ψ : SpinField}
    (hψ : SpinSmooth 1 ψ) (i a : Axis) (x : Space3) (hskew : (Ω i x)ᵀ = -Ω i x) :
    partialD (fun y => spinPair (ψ y) (pauli a) (ψ y)) i x =
      (∑ b, Ω i x b a * spinPair (ψ x) (pauli b) (ψ x)) +
        2 * spinPair (covSpin Ω ψ i x) (pauli a) (ψ x) := by
  have h := partialD_spinPair_cov (Ω := Ω) hψ (pauli_const_smooth 1 a) hψ i x hskew
  have ht : spinPair (ψ x) (pauli a) (covSpin Ω ψ i x) =
      spinPair (covSpin Ω ψ i x) (pauli a) (ψ x) := by
    simpa only [pauli_transpose] using spinPair_transpose (ψ x) (covSpin Ω ψ i x) (pauli a)
  rw [h, matD_const, zero_add, spinLift_comm _ hskew, spinPair_sum, ht]
  simp only [spinPair_smul]
  ring

private theorem coframeMomentum_deriv {h F e P : Metric3} (H : OrthoFrame h F e)
    (hp : MatSmooth 1 P) (i : Axis) (x : Space3) :
    matD (fun y => F y * P y) i x =
      F x * (matD P i x + christ h i x * P x) - omega h F e i x * (F x * P x) := by
  rw [matD_mul (H.coframe.of_le (by decide)) hp, H.coframe_deriv i x]
  noncomm_ring

private theorem current_connection_cancel (B A : Mat3) (J : Axis → ℝ) (i : Axis) :
    (∑ a, B a i * ∑ b, A b a * J b) = ∑ a, (A * B) a i * J a := by
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun a b => B a i * (A b a * J b))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem partialD_momCurrent {h F e P : Metric3} {ψ : SpinField}
    (H : OrthoFrame h F e) (hp : MatSmooth 1 P) (hs : ∀ x, (P x).IsSymm)
    (hψ : SpinSmooth 1 ψ) (i : Axis) (x : Space3) :
    partialD (momCurrent P F ψ i) i x =
      (∑ a, (F x * (matD P i x + christ h i x * P x)) a i * spinPair (ψ x) (pauli a) (ψ x)) +
        2 * ∑ a, (F x * P x) a i * spinPair (covSpin (omega h F e) ψ i x) (pauli a) (ψ x) := by
  have hB : MatSmooth 1 (fun y => F y * P y) := (H.coframe.of_le (by decide)).mul hp
  have hJ (a : Axis) := spinPair_smooth hψ (pauli_const_smooth 1 a) hψ
  have term (a : Axis) :
      partialD (fun y => (F y * P y) a i * spinPair (ψ y) (pauli a) (ψ y)) i x =
        (F x * P x) a i *
          (∑ b, omega h F e i x b a * spinPair (ψ x) (pauli b) (ψ x)) +
        ((F x * (matD P i x + christ h i x * P x)) a i -
          (omega h F e i x * (F x * P x)) a i) * spinPair (ψ x) (pauli a) (ψ x) +
        2 * ((F x * P x) a i * spinPair (covSpin (omega h F e) ψ i x) (pauli a) (ψ x)) := by
    rw [partialD_mul (hB.differentiable le_rfl a i x) ((hJ a).differentiable one_ne_zero x),
      partialD_pauli_diag hψ i a x (H.skew i x), ← matD_apply, coframeMomentum_deriv H hp,
      Matrix.sub_apply]
    ring
  have hcurrent : momCurrent P F ψ i =
      fun y => ∑ a, (F y * P y) a i * spinPair (ψ y) (pauli a) (ψ y) :=
    funext fun y => momCurrent_eq_frame ψ i y (hs y)
  rw [hcurrent, partialD_sum _ (f := fun a y => (F y * P y) a i * spinPair (ψ y) (pauli a) (ψ y))
    (fun a _ => (hB.differentiable le_rfl a i x).mul ((hJ a).differentiable one_ne_zero x))]
  simp only [term, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    current_connection_cancel]
  ring

private theorem coframe_momentum_source (h F P : Metric3) (x : Space3)
    (hs : (P x).IsSymm) (a : Axis) :
    (∑ i, (F x * (matD P i x + christ h i x * P x)) a i) =
      ∑ j, F x a j * (∑ k, (entryD P k j k x + ∑ l, gamma3 h x j k l * P x k l)) := by
  simp only [Matrix.mul_apply, Matrix.add_apply, matD_apply, christ, Matrix.of_apply, entryD]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  congr 2
  exact Finset.sum_congr rfl fun l _ => by rw [hs.apply k l]

private theorem stress_contract (M E : Mat3) (hM : M.IsSymm) (W : Axis → Spinor) (w : Spinor) :
    (∑ i, ∑ b, (M * Eᵀ) b i * spinPair (W i) (pauli b) w) =
      ∑ a, ∑ b, M a b * spinPair (∑ i, E i a • W i) (pauli b) w := calc
  _ = ∑ i, ∑ b, ∑ a, M a b * (E i a * spinPair (W i) (pauli b) w) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun a _ => ?_
    rw [hM.apply a b, mul_assoc]
  _ = ∑ i, ∑ a, ∑ b, M a b * (E i a * spinPair (W i) (pauli b) w) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  _ = ∑ a, ∑ i, ∑ b, M a b * (E i a * spinPair (W i) (pauli b) w) := Finset.sum_comm
  _ = ∑ a, ∑ b, ∑ i, M a b * (E i a * spinPair (W i) (pauli b) w) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  _ = _ := by
    simp only [spinPair, sum_dotProduct, smul_dotProduct, smul_eq_mul, Finset.mul_sum]

private theorem frameStress_mixed (c : Constants) {h F e P : Metric3} {ψ : SpinField}
    (H : OrthoFrame h F e) (x : Space3) (hs : (P x).IsSymm) :
    2 * (∑ i, ∑ b, (F x * P x) b i * spinPair (covSpin (omega h F e) ψ i x) (pauli b) (ψ x)) =
      2 * Real.sqrt (h x).det / c.gamma * ∑ a, ∑ b, frameStress c h P F x a b *
        spinPair (frameSpin e (omega h F e) ψ x a) (pauli b) (ψ x) := by
  let M := F x * P x * (F x)ᵀ
  have hM : M.IsSymm := by
    change ((F x * P x) * (F x)ᵀ)ᵀ = (F x * P x) * (F x)ᵀ
    rw [transpose_mul, transpose_mul, transpose_transpose, hs.eq, mul_assoc]
  have hframe : M * (e x)ᵀ = F x * P x := by
    change (F x * P x * (F x)ᵀ) * (e x)ᵀ = F x * P x
    rw [mul_assoc, ← transpose_mul, H.right x, transpose_one, mul_one]
  have hsqrt := (Real.sqrt_pos.2 (H.det x)).ne'
  have hgamma := (gamma_pos c).ne'
  have hscaled : (Real.sqrt (h x).det / c.gamma) • frameStress c h P F x = M := by
    change (Real.sqrt (h x).det / c.gamma) • (c.gamma / Real.sqrt (h x).det) • M = M
    rw [smul_smul, show Real.sqrt (h x).det / c.gamma * (c.gamma / Real.sqrt (h x).det) = 1 by
      field_simp, one_smul]
  rw [← hframe, stress_contract _ _ hM, ← hscaled]
  change 2 * (∑ a, ∑ b, ((Real.sqrt (h x).det / c.gamma) • frameStress c h P F x) a b *
    spinPair (frameSpin e (omega h F e) ψ x a) (pauli b) (ψ x)) = _
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc (Real.sqrt (h x).det / c.gamma),
    ← Finset.mul_sum]
  ring

theorem momCurrent_divergence (c : Constants) {h F e P : Metric3} {ψ : SpinField}
    (H : OrthoFrame h F e) (hp : MatSmooth 1 P) (hs : ∀ x, (P x).IsSymm)
    (hψ : ∀ r, ContDiff ℝ 2 (fun y => ψ y r)) (x : Space3) :
    let D (j : Axis) := ∑ k, (entryD P k j k x + ∑ l, gamma3 h x j k l * P x k l)
    divergence (momCurrent P F ψ) x =
      (∑ a, (∑ j, F x a j * D j) * spinPair (ψ x) (pauli a) (ψ x)) +
      2 * Real.sqrt (h x).det / c.gamma * ∑ a, ∑ b, frameStress c h P F x a b *
        spinPair (frameSpin e (omega h F e) ψ x a) (pauli b) (ψ x) := by
  dsimp only
  have hψ₁ := SpinSmooth.of_le hψ (by decide : 1 ≤ 2)
  simp only [divergence, partialD_momCurrent H hp hs hψ₁, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i a =>
    (F x * (matD P i x + christ h i x * P x)) a i * spinPair (ψ x) (pauli a) (ψ x))]
  simp only [← Finset.sum_mul, coframe_momentum_source h F P x (hs x),
    Finset.sum_add_distrib, frameStress_mixed c H x (hs x)]

end QG.Geometry
