import QG.Scalar.Fields.Newton.Spin.NewtonWindowTensor

/-! First-order coherent control on a fixed annular count window. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace TensorProduct

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

private theorem combination_sub_norm_of_gram {ι X Y : Type*} [Fintype ι]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (c : ι → ℂ) (x : Option ι → X) (y : Option ι → Y)
    (hGram : ∀ i j, ⟪x i, x j⟫_ℂ = ⟪y i, y j⟫_ℂ) :
    ‖(∑ i, c i • x (some i)) - x none‖ = ‖(∑ i, c i • y (some i)) - y none‖ := by
  classical
  let C : Option ι → ℂ := fun i => i.elim (-1) c
  have hNorm : ‖∑ i, C i • x i‖ = ‖∑ i, C i • y i‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (∑ i, C i • x i),
      norm_eq_sqrt_re_inner (𝕜 := ℂ) (∑ i, C i • y i)]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hGram]
  simpa only [Fintype.sum_option, C, Option.elim, neg_one_smul, neg_add_eq_sub] using hNorm

private theorem newton_tensor_norm_smul {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (s : ℂ) (u : X ⊗[ℂ] Y) :
    ‖s • u‖ = ‖s‖ * ‖u‖ := by
  calc
    _ = ‖TensorProduct.lid ℂ (X ⊗[ℂ] Y) (s ⊗ₜ[ℂ] u)‖ := by rw [TensorProduct.lid_tmul]
    _ = ‖s ⊗ₜ[ℂ] u‖ := TensorProduct.norm_lid (𝕜 := ℂ) (E := X ⊗[ℂ] Y) _
    _ = _ := TensorProduct.norm_tmul _ _

/-- Splitting the spin product preserves the Gram matrix of the coherent
columns, including the reference column. -/
theorem newton_spin_product_split_norm {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (p q : ℕ) (g : ι → Amp) (hg : ∀ i, Amplitude (g i))
    {f : Amp} (hf : Amplitude f) (c : ι → ℂ) (z : ι → E) (w : E) :
    ‖(∑ i, c i • (newtonSpinProduct (p + q) (hg i) ⊗ₜ[ℂ] z i)) -
        newtonSpinProduct (p + q) hf ⊗ₜ[ℂ] w‖ =
      ‖(∑ i, c i • (newtonSpinProduct p (hg i) ⊗ₜ[ℂ]
          (newtonSpinProduct q (hg i) ⊗ₜ[ℂ] z i))) -
        newtonSpinProduct p hf ⊗ₜ[ℂ] (newtonSpinProduct q hf ⊗ₜ[ℂ] w)‖ := by
  classical
  let G : Option ι → Amp := fun i => i.elim f g
  let hG : ∀ i, Amplitude (G i)
    | none => hf
    | some i => hg i
  let Z : Option ι → E := fun i => i.elim w z
  let X (i : Option ι) := newtonSpinProduct (p + q) (hG i) ⊗ₜ[ℂ] Z i
  let Y (i : Option ι) :=
    newtonSpinProduct p (hG i) ⊗ₜ[ℂ] (newtonSpinProduct q (hG i) ⊗ₜ[ℂ] Z i)
  exact combination_sub_norm_of_gram c X Y (by
    intro i i'
    simp only [X, Y, TensorProduct.inner_tmul, newtonSpinProduct_inner, pow_add, mul_assoc])

private theorem newton_spin_product_zero {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    newtonSpinProduct 0 hf = newtonSpinProduct 0 hg := by
  apply Lp.ext
  filter_upwards [newtonSpinProduct_ae_eq 0 hf, newtonSpinProduct_ae_eq 0 hg] with x hfx hgx
  apply PiLp.ext
  intro i
  rw [hfx i, hgx i]
  simp

set_option maxHeartbeats 600000 in
/-- The first-order coherent error controls every tensor degree up to the
offset of the same annular count window. -/
theorem newton_input_window {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {V : Set Space3} (hV : MeasurableSet V) (j : ℕ) (a : ℝ) {r : ℝ} (hr : 0 < r)
    {k l : ℕ} (hkl : k ≤ l) {ι : Type*} [Fintype ι]
    (g : ι → Amp) (hg : ∀ i, Amplitude (g i)) {f : Amp} (hf : Amplitude f)
    (c : ι → ℂ) {A δ : ℝ} (hA : 0 ≤ A)
    (hfA : ‖newtonSpinProduct 1 (newton_indicator_amp hV hf)‖ ≤ A) (hδ : 0 ≤ δ)
    (hInput : ‖∑ i, c i • ((newtonSpinProduct 1 (newton_indicator_amp hV (hg i)) -
        (r : ℂ) • newtonSpinProduct 1 (newton_indicator_amp hV hf)) ⊗ₜ[ℂ] F.expVec (g i))‖ ≤ δ) :
    ‖(∑ i, c i • ((((r : ℂ) ^ k)⁻¹ • newtonSpinProduct k (newton_indicator_amp hV (hg i))) ⊗ₜ[ℂ]
        newtonCountWindow F hV j a r l (F.expVec (g i)))) -
      newtonSpinProduct k (newton_indicator_amp hV hf) ⊗ₜ[ℂ]
        newtonCountWindow F hV j a r l (∑ i, c i • F.expVec (g i))‖ ≤
      (k : ℝ) * (1 + A + Real.sqrt (1 + trialAnnularEnergyBudget j a)) ^ k * δ / r := by
  let W := newtonCountWindow F hV j a r l
  let Z (i : ι) := F.expVec (g i)
  let v := W (∑ i, c i • Z i)
  let x (m : ℕ) (i : ι) := newtonSpinProduct m (newton_indicator_amp hV (hg i))
  let y (m : ℕ) := newtonSpinProduct m (newton_indicator_amp hV hf)
  let P (m : ℕ) (i : ι) := (((r : ℂ) ^ m)⁻¹ • x m i) ⊗ₜ[ℂ] W (Z i)
  let D (m : ℕ) := (∑ i, c i • P m i) - y m ⊗ₜ[ℂ] v
  let B := Real.sqrt (1 + trialAnnularEnergyBudget j a)
  let M := 1 + A + B
  let s := (r : ℂ)⁻¹
  let e (i : ι) := x 1 i - (r : ℂ) • y 1
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hM : 1 ≤ M := by dsimp only [M]; linarith
  have hBM : B ≤ M := by dsimp only [M]; linarith
  have hAM : A ≤ M := by dsimp only [M]; linarith
  have hs : s * (r : ℂ) = 1 := inv_mul_cancel₀ (by exact_mod_cast hr.ne')
  have hsNorm : ‖s‖ = r⁻¹ := by simp [s, norm_inv, Complex.norm_real, abs_of_pos hr]
  have hFirstOrder : ‖∑ i, (c i • e i) ⊗ₜ[ℂ] Z i‖ ≤ δ := by
    simpa only [← TensorProduct.smul_tmul', e, x, y, Z] using hInput
  change ‖D k‖ ≤ (k : ℝ) * M ^ k * δ / r
  induction k with
  | zero =>
    have hx (i : ι) : x 0 i = y 0 :=
      newton_spin_product_zero (newton_indicator_amp hV (hg i)) (newton_indicator_amp hV hf)
    have hv : v = ∑ i, c i • W (Z i) := by simp only [v, map_sum, map_smul]
    dsimp only [D]
    rw [hv, TensorProduct.tmul_sum]
    simp only [P, pow_zero, inv_one, one_smul, hx, TensorProduct.tmul_smul, sub_self, norm_zero,
      Nat.cast_zero, zero_mul, zero_div, le_refl]
  | succ k ih =>
    have hk : k ≤ l := (Nat.le_succ k).trans hkl
    have hWindow : ‖∑ i, (c i • e i) ⊗ₜ[ℂ] P k i‖ ≤ B ^ k * δ :=
      (newton_window_tensor F hV j a hr hk g hg (fun i => c i • e i)).trans
        (mul_le_mul_of_nonneg_left hFirstOrder (pow_nonneg hB k))
    have hSplit := newton_spin_product_split_norm 1 k (fun i => V.indicator (g i))
      (fun i => newton_indicator_amp hV (hg i)) (newton_indicator_amp hV hf) c
      (fun i => ((r : ℂ) ^ (k + 1))⁻¹ • W (Z i)) v
    have hScale (i : ι) :
        x 1 i ⊗ₜ[ℂ] (x k i ⊗ₜ[ℂ] (((r : ℂ) ^ (k + 1))⁻¹ • W (Z i))) =
          (s • x 1 i) ⊗ₜ[ℂ] P k i := by
      simp only [P, s, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul,
        pow_succ, mul_inv_rev, mul_comm ((r : ℂ)⁻¹)]
    have hSplitNorm : ‖D (k + 1)‖ =
        ‖(∑ i, c i • ((s • x 1 i) ⊗ₜ[ℂ] P k i)) -
          y 1 ⊗ₜ[ℂ] (y k ⊗ₜ[ℂ] v)‖ := by
      rw [Nat.add_comm 1 k] at hSplit
      change ‖(∑ i, c i • (x (k + 1) i ⊗ₜ[ℂ] (((r : ℂ) ^ (k + 1))⁻¹ • W (Z i)))) -
          y (k + 1) ⊗ₜ[ℂ] v‖ =
        ‖(∑ i, c i • (x 1 i ⊗ₜ[ℂ] (x k i ⊗ₜ[ℂ] (((r : ℂ) ^ (k + 1))⁻¹ • W (Z i))))) -
          y 1 ⊗ₜ[ℂ] (y k ⊗ₜ[ℂ] v)‖ at hSplit
      simp only [hScale] at hSplit
      simpa only [D, P, ← TensorProduct.smul_tmul] using hSplit
    have hColumn (i : ι) : c i • ((s • x 1 i) ⊗ₜ[ℂ] P k i) =
        s • ((c i • e i) ⊗ₜ[ℂ] P k i) + y 1 ⊗ₜ[ℂ] (c i • P k i) := by
      simp only [e, ← TensorProduct.smul_tmul', TensorProduct.sub_tmul,
        TensorProduct.tmul_smul, smul_sub, smul_smul]
      rw [show s * (c i * (r : ℂ)) = c i by rw [mul_left_comm, hs, mul_one],
        mul_comm s (c i)]
      abel
    have hDecomp : (∑ i, c i • ((s • x 1 i) ⊗ₜ[ℂ] P k i)) -
        y 1 ⊗ₜ[ℂ] (y k ⊗ₜ[ℂ] v) =
        s • (∑ i, (c i • e i) ⊗ₜ[ℂ] P k i) + y 1 ⊗ₜ[ℂ] D k := by
      simp only [hColumn, Finset.sum_add_distrib, ← Finset.smul_sum, D, TensorProduct.tmul_sub,
        TensorProduct.tmul_sum, TensorProduct.tmul_smul, add_sub_assoc]
    have hFirst : ‖s • (∑ i, (c i • e i) ⊗ₜ[ℂ] P k i)‖ ≤ B ^ k * δ / r := by
      rw [newton_tensor_norm_smul, hsNorm, div_eq_mul_inv, mul_comm (B ^ k * δ)]
      exact mul_le_mul_of_nonneg_left hWindow (inv_nonneg.mpr hr.le)
    have hSecond : ‖y 1 ⊗ₜ[ℂ] D k‖ ≤ A * ((k : ℝ) * M ^ k * δ / r) := by
      rw [TensorProduct.norm_tmul]
      exact mul_le_mul hfA (ih hk) (norm_nonneg _) hA
    have hPow : B ^ k ≤ M ^ (k + 1) :=
      (pow_le_pow_left₀ hB hBM k).trans (by
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) hM)
    have hCoeff : A * ((k : ℝ) * M ^ k) ≤ (k : ℝ) * M ^ (k + 1) := by
      calc
        _ ≤ M * ((k : ℝ) * M ^ k) := mul_le_mul_of_nonneg_right hAM (by positivity)
        _ = _ := by rw [pow_succ]; ring
    rw [hSplitNorm, hDecomp]
    calc
      _ ≤ _ + _ := norm_add_le _ _
      _ ≤ B ^ k * δ / r + A * ((k : ℝ) * M ^ k * δ / r) := add_le_add hFirst hSecond
      _ = (B ^ k + A * ((k : ℝ) * M ^ k)) * (δ / r) := by ring
      _ ≤ (M ^ (k + 1) + (k : ℝ) * M ^ (k + 1)) * (δ / r) :=
        mul_le_mul_of_nonneg_right (add_le_add hPow hCoeff) (div_nonneg hδ hr.le)
      _ = _ := by rw [Nat.cast_succ]; ring

end QG.Scalar.Fields
