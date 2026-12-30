import QG.Scalar.Fields.Newton.Spin.NewtonInputWindow

/-! Iteration of the centred output estimate on the shifted count windows. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace TensorProduct

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private combination_sub_norm_of_gram newton_spin_product_zero from QG.Scalar.Fields.Newton.Spin.NewtonInputWindow

set_option autoImplicit false
set_option maxRecDepth 4096

set_option backward.isDefEq.respectTransparency false in
private theorem newton_output_split {ι : Type} [Fintype ι] (k : ℕ)
    {g : ι → Amp} (hg : ∀ i, Amplitude (g i)) {f : Amp} (hf : Amplitude f)
    (c : ι → ℂ) (s : ℂ) :
    ‖(∑ i, c i • newtonSpinProduct (k+1) (hg i)) - s • newtonSpinProduct (k+1) hf‖ =
      ‖(∑ i, c i • (newtonSpinProduct k (hg i) ⊗ₜ[ℂ] newtonSpinProduct 1 (hg i))) -
        s • (newtonSpinProduct k hf ⊗ₜ[ℂ] newtonSpinProduct 1 hf)‖ := by
  classical
  let G : Option ι → Amp := fun i => i.elim f g
  let hG : ∀ i, Amplitude (G i)
    | none => hf
    | some i => hg i
  let C : Option ι → ℂ := fun i => i.elim s (fun _ => 1)
  let X (i : Option ι) := C i • newtonSpinProduct (k+1) (hG i)
  let Y (i : Option ι) :=
    (C i • newtonSpinProduct k (hG i)) ⊗ₜ[ℂ] newtonSpinProduct 1 (hG i)
  have hGram (i l : Option ι) : ⟪X i,X l⟫_ℂ = ⟪Y i,Y l⟫_ℂ := by
    simp only [X,Y,TensorProduct.inner_tmul,inner_smul_left,inner_smul_right,
      newtonSpinProduct_inner,pow_add,mul_assoc]
  simpa only [X,Y,C,Option.elim,hG,one_smul,← TensorProduct.smul_tmul'] using
    combination_sub_norm_of_gram c X Y hGram

set_option maxHeartbeats 1500000 in
/-- One creation at a time against the displaced input. The count
offset on each surviving tensor factor decreases by one. -/
theorem newton_output_window {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {V : Set Space3} (hV : MeasurableSet V) (j : ℕ) (a : ℝ) {r : ℝ} (hr : 0 < r)
    (k : ℕ) {ι : Type} [Fintype ι] (g : ι → Amp) (hg : ∀ i, Amplitude (g i))
    {f : Amp} (hf : Amplitude f) (c : ι → ℂ) {A δ : ℝ} (hA : 0 ≤ A)
    (hfA : ‖newtonSpinProduct 1 (newton_indicator_amp hV hf)‖ ≤ A)
    (hδ : 0 ≤ δ) (u : H.E)
    (hLeg : ∀ (l : ℕ) (d : ι → ℂ),
      let W := newtonCountWindow F hV j a r
      ‖∑ i, d i • (⟪u, W (l+1) (F.expVec (g i))⟫_ℂ •
          newtonSpinProduct 1 (newton_indicator_amp hV (hg i)) -
        ⟪u, W l (F.expVec (g i))⟫_ℂ • ((r : ℂ) • newtonSpinProduct 1 (newton_indicator_amp hV hf)))‖ ≤
        δ * ‖∑ i, d i • W l (F.expVec (g i))‖) :
    let W := newtonCountWindow F hV j a r
    let w := ∑ i, c i • F.expVec (g i)
    ‖(∑ i, c i • (⟪u,W k (F.expVec (g i))⟫_ℂ • (((r:ℂ)^k)⁻¹ •
          newtonSpinProduct k (newton_indicator_amp hV (hg i))))) -
      ⟪u,W 0 w⟫_ℂ • newtonSpinProduct k (newton_indicator_amp hV hf)‖ ≤
        (k:ℝ) * (1 + A + Real.sqrt (1+trialAnnularEnergyBudget j a))^k * δ/r * ‖w‖ := by
  intro W w
  let Z (i : ι) := F.expVec (g i)
  let X (l : ℕ) (i : ι) := newtonSpinProduct l (newton_indicator_amp hV (hg i))
  let Y (l : ℕ) := newtonSpinProduct l (newton_indicator_amp hV hf)
  let p (l : ℕ) (i : ι) := ((r:ℂ)^l)⁻¹ • X l i
  let h (l : ℕ) (i : ι) := ⟪u,W l (Z i)⟫_ℂ
  let h₀ := ⟪u,W 0 w⟫_ℂ
  let D (l : ℕ) := (∑ i, c i • (h l i • p l i)) - h₀ • Y l
  let B := Real.sqrt (1+trialAnnularEnergyBudget j a)
  let M := 1+A+B
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hM : 1 ≤ M := by dsimp only [M]; linarith
  have hAM : A ≤ M := by dsimp only [M]; linarith
  have hBM : B ≤ M := by dsimp only [M]; linarith
  have hM₀ := zero_le_one.trans hM
  change ‖D k‖ ≤ (k:ℝ) * M^k * δ/r * ‖w‖
  induction k with
  | zero =>
    have hX (i : ι) : X 0 i = Y 0 :=
      newton_spin_product_zero (newton_indicator_amp hV (hg i)) (newton_indicator_amp hV hf)
    have he : h₀ = ∑ i, c i * h 0 i := by
      simp only [h₀,w,h,Z,map_sum,map_smul,inner_sum,inner_smul_right]
    simp only [D, p, hX, pow_zero, inv_one, mul_one, he, Finset.sum_smul,
      smul_smul, sub_self, norm_zero, Nat.cast_zero, zero_mul, zero_div, le_refl]
  | succ k ih =>
    let e (i : ι) := h (k+1) i • X 1 i - h k i • ((r:ℂ) • Y 1)
    let R := ∑ i, (c i • p k i) ⊗ₜ[ℂ] e i
    have hR : ‖R‖ ≤ δ * (B^k * ‖w‖) := by
      have hLift := newton_tensor_lift (fun i => W k (Z i)) e hδ (hLeg k)
        (fun i => c i • p k i)
      refine hLift.trans (mul_le_mul_of_nonneg_left ?_ hδ)
      simpa only [← TensorProduct.smul_tmul',p,X,W,Z] using
        newton_window_combination F hV j a hr (k := k) le_rfl g hg c
    have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    let b (i : ι) := c i * (h (k+1) i * ((r:ℂ)^(k+1))⁻¹)
    have hSplit : ‖D (k+1)‖ = ‖(r:ℂ)⁻¹ • R + D k ⊗ₜ[ℂ] Y 1‖ := by
      have h₁ := newton_output_split k (fun i => newton_indicator_amp hV (hg i))
        (newton_indicator_amp hV hf) b h₀
      have hD : D (k+1) = (∑ i, b i • X (k+1) i) - h₀ • Y (k+1) := by
        simp only [D,b,p,smul_smul]
      rw [hD, h₁]
      apply congrArg norm
      dsimp only [D]
      rw [TensorProduct.sub_tmul, TensorProduct.sum_tmul,
        ← TensorProduct.smul_tmul', ← add_sub_assoc]
      dsimp only [R]
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      apply congrArg (· - _)
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [e,b,p,TensorProduct.tmul_sub,← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul,smul_sub,smul_smul,pow_succ,mul_inv_rev]
      rw [show (r:ℂ)⁻¹ * (h k i * (r:ℂ) * (c i * ((r:ℂ)^k)⁻¹)) =
        c i * (h k i * ((r:ℂ)^k)⁻¹) by field_simp]
      rw [sub_add_cancel]
      congr 1
      ring
    rw [hSplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,TensorProduct.norm_tmul]
    have hp : B^k ≤ M^(k+1) :=
      (pow_le_pow_left₀ hB hBM k).trans (pow_le_pow_right₀ hM (Nat.le_succ k))
    calc
      _ ≤ r⁻¹ * (δ * (M^(k+1)*‖w‖)) + ((k:ℝ)*M^k*δ/r*‖w‖)*M :=
        add_le_add (mul_le_mul_of_nonneg_left (hR.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) hδ)) (by positivity))
          (mul_le_mul ih (hfA.trans hAM) (norm_nonneg _) (by positivity))
      _ = _ := by rw [Nat.cast_succ,pow_succ]; ring

end QG.Scalar.Fields
