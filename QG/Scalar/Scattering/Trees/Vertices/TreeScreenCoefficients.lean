import QG.Scalar.Scattering.PhaseSpace.ScreenLorentz

/-! Uniform screen basis coefficients for Lorentz-transported external modes. -/

noncomputable section
open scoped Classical ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Boson

private theorem abs_project_le (k : Space3) (i j : Axis) : |Project k i j| ≤ 2 := by
  have hcoord (a : Axis) : |k a| ≤ ‖k‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k a
  have hprod : |k i * k j / ‖k‖ ^ 2| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖k‖), abs_mul]
    by_cases hk : ‖k‖ = 0
    · simp [hk]
    · apply (div_le_iff₀ (sq_pos_of_ne_zero hk)).mpr
      simpa only [one_mul, pow_two] using
        mul_le_mul (hcoord i) (hcoord j) (abs_nonneg _) (norm_nonneg _)
  have hkr : |kr i j| ≤ 1 := by unfold kr; split <;> norm_num
  unfold Project
  exact (abs_sub _ _).trans (by linarith)

private theorem abs_ttBasisCoeff_le (k : Space3) (a b i j : Axis) : |ttBasisCoeff k a b i j| ≤ 6 := by
  have hp (u v s t : Axis) : |Project k u v * Project k s t| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_project_le k u v) (abs_project_le k s t) (abs_nonneg _) (by norm_num)).trans_eq
      (by norm_num)
  unfold ttBasisCoeff
  rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  apply (div_le_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr
  calc
    _ ≤ |Project k a i * Project k b j + Project k a j * Project k b i| +
        |Project k a b * Project k i j| := abs_sub _ _
    _ ≤ (|Project k a i * Project k b j| + |Project k a j * Project k b i|) +
        |Project k a b * Project k i j| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by linarith [hp a i b j, hp a j b i, hp a b i j]

private theorem spatialPolarization_covariantScreen (k : Space3) (R : Mat3)
    (hs : ∀ i j, R i j = R j i) (ht : ∑ i, R i i = 0)
    (hp : ∀ j, ∑ i, k i * R i j = 0) :
    CovariantScreen (nullVec k) (spatialPolarization R).1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    all_goals simp [spatialPolarization, hs]
  · rw [Fin.sum_univ_succ]
    simp only [spatialPolarization, Matrix.of_apply, Fin.cases_zero, Pi.zero_apply, ite_true, mul_zero, zero_add,
      Fin.succ_ne_zero, ite_false, Fin.cases_succ, one_mul, ← Complex.ofReal_sum, ht, Complex.ofReal_zero]
  · intro j
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun b => ?_) j
    · simp [spatialPolarization]
    · simp only [spatialPolarization, Matrix.of_apply, Fin.cases_zero, Pi.zero_apply, mul_zero, zero_add,
        at4, nullVec, Fin.cases_succ, ← Complex.ofReal_mul, ← Complex.ofReal_sum, hp, Complex.ofReal_zero]

private theorem spatialPolarization_real (R : Mat3) (i j : Index) :
    ((spatialPolarization R).1 i j).im = 0 := by
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  all_goals simp [spatialPolarization]

private theorem mulTensor_real {S T : CTensor} (hS : ∀ i j, (S i j).im = 0)
    (hT : ∀ i j, (T i j).im = 0) (i j : Index) : ((S * T) i j).im = 0 := by
  rw [Matrix.mul_apply]
  change Complex.imAddGroupHom (∑ l, S i l * T l j) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero fun l _ => by
    change (S i l * T l j).im = 0
    simp [Complex.mul_im, hS, hT]

private theorem lorentzMode_real (A : Lorentz) {T : CTensor} (hT : ∀ i j, (T i j).im = 0) :
    ∀ i j, ((lorentzMode A (T, 0)).1 i j).im = 0 := by
  have hQ (i j : Index) : ((lorentzInverseMatrix A) i j).im = 0 := by
    simp [lorentzInverseMatrix]
  exact mulTensor_real (mulTensor_real (fun i j => hQ j i) hT) hQ

private theorem spatialRepresentative_real (p : Four) {T : CTensor}
    (hT : ∀ i j, (T i j).im = 0) (i j : Index) :
    (spatialRepresentative p T i j).im = 0 := by
  have hk (a : Index) : (nullCovector p a).im = 0 := by simp [nullCovector]
  have hb (a : Index) : (timeGaugeVector p T a).im = 0 := by
    simp [timeGaugeVector, Complex.div_im, Complex.sub_im, Complex.mul_im, hT, hk]
  simp [spatialRepresentative, gaugeTensor, Complex.sub_im, Complex.add_im, Complex.mul_im, hT, hk, hb]

private theorem real_cast_of_im_zero {z : ℂ} (hz : z.im = 0) : (z.re : ℂ) = z := by
  apply Complex.ext <;> simp [hz]

private def tensorWeights (k : Space3) (R : Mat3) (a : Component) : ℝ :=
  (traceWith (basisMode k a).1 (spatialPolarization R).1).re

private theorem traceWith_basis_real (k : Space3) (R : Mat3) (a : Component) :
    (tensorWeights k R a : ℂ) = traceWith (basisMode k a).1 (spatialPolarization R).1 := by
  cases a with
  | inr u => simp [tensorWeights, basisMode, scalarMode, traceWith]
  | inl ab =>
    obtain ⟨a, b⟩ := ab
    apply real_cast_of_im_zero
    rw [show Sum.inl (a, b) = tt a b from rfl, traceWith_tensor]
    simp only [spatialPolarization, Matrix.of_apply, Fin.cases_succ, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, Complex.ofReal_im]

private theorem abs_tensorWeights_le (k : Space3) (R : Mat3)
    (hR : ∀ i j, |R i j| ≤ 18) (a : Component) : |tensorWeights k R a| ≤ 972 := by
  cases a with
  | inr u => simp [tensorWeights, basisMode, scalarMode, traceWith]
  | inl ab =>
    obtain ⟨a, b⟩ := ab
    rw [show Sum.inl (a, b) = tt a b from rfl, tensorWeights, traceWith_tensor]
    simp only [spatialPolarization, Matrix.of_apply, Fin.cases_succ,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
    calc
      _ ≤ ∑ i : Axis, |∑ j : Axis, ttBasisCoeff k i j a b * R i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Axis, ∑ _ : Axis, (108 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact (mul_le_mul (abs_ttBasisCoeff_le k i j a b) (hR i j) (abs_nonneg _) (by norm_num)).trans_eq
          (by norm_num)
      _ = 972 := by norm_num [Axis]

theorem lorentzMode_basisMode_scalar (A : Lorentz) (k : Space3) (u : Unit) :
    lorentzMode A (basisMode k (.inr u)) = basisMode (momentumMap A k) (.inr u) := by
  simp [basisMode, scalarMode, lorentzMode]

/-- Every boosted external basis mode is a uniformly bounded expansion at
the new momentum plus a single transverse pure gauge tensor. -/
theorem lorentzMode_basisMode_decompose (A : Lorentz) {k : Space3} (hk : k ≠ 0)
    (b : Component) :
    ∃ w : Component → ℝ, ∃ g : Index → ℂ,
      (∀ a, |w a| ≤ 972) ∧
      (∑ i : Index, (at4 (nullVec (momentumMap A k)) i : ℂ) * g i) = 0 ∧
      lorentzMode A (basisMode k b) =
        (∑ a : Component, (w a : ℂ) • basisMode (momentumMap A k) a) +
          (gaugeTensor (nullVec (momentumMap A k)) g, 0) := by
  cases b with
  | inr u =>
    refine ⟨fun a => if a = .inr u then 1 else 0, 0, fun a => ?_, ?_, ?_⟩
    · by_cases h : a = .inr u <;> norm_num [h]
    · simp
    · rw [lorentzMode_basisMode_scalar]
      simp [gaugeTensor]
      ext i j
      rfl
  | inl ab =>
    obtain ⟨a, b⟩ := ab
    let R₀ := TTproject k (symmetricBasis a b)
    let p := nullVec (momentumMap A k)
    let T := (lorentzMode A (spatialPolarization R₀)).1
    let S := spatialRepresentative p T
    let R : Mat3 := Matrix.of fun i j => (S i.succ j.succ).re
    have hp : minkowski p p = 0 := minkowski_null_self _
    have htime : p.1 ≠ 0 := norm_ne_zero_iff.mpr (momentum_ne_zero A hk)
    have hR₀ := ttBasis_real_screen hk a b
    have hR₀' : CovariantScreen (nullVec k) (spatialPolarization R₀).1 :=
      spatialPolarization_covariantScreen k R₀
        (by simpa only [R₀, ttBasis_apply] using hR₀.1)
        (by simpa only [R₀, ttBasis_apply] using hR₀.2.1)
        (by simpa only [R₀, ttBasis_apply] using hR₀.2.2)
    have hT : CovariantScreen p T := by
      rw [show p = A.L (nullVec k) from (momentum_null A k).symm]
      exact lorentz_covariantScreen A (nullVec k) hR₀'
    have hTreal : ∀ i j, (T i j).im = 0 := lorentzMode_real A (spatialPolarization_real R₀)
    have hS := spatialRepresentative_covariantScreen p hp T hT
    have hSzero (i : Index) : S 0 i = 0 := spatialRepresentative_zero_left p htime T i
    have hSzero' (i : Index) : S i 0 = 0 := (hS.1 _ _).trans (hSzero i)
    have hcast (i j : Axis) : (R i j : ℂ) = S i.succ j.succ :=
      real_cast_of_im_zero (spatialRepresentative_real p hTreal _ _)
    have hsp : (spatialPolarization R).1 = S := by
      ext i j
      refine Fin.cases ?_ (fun i => ?_) i
      · exact (hSzero j).symm
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact (hSzero' i.succ).symm
        · exact hcast i j
    have hscreen := spatialRepresentative_screen p htime hp T hT
    have hRs (i j : Axis) : R i j = R j i := Complex.ofReal_injective (by
      rw [hcast, hcast]; exact hscreen.1 i j)
    have hRt : (∑ i, R i i) = 0 := Complex.ofReal_injective (by
      simp only [Complex.ofReal_sum, hcast, Complex.ofReal_zero]; exact hscreen.2.1)
    have hRp (j : Axis) : (∑ i, momentumMap A k i * R i j) = 0 := Complex.ofReal_injective (by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, hcast, Complex.ofReal_zero]; exact hscreen.2.2 j)
    have hnorm : (∑ i : Axis, ∑ j : Axis, R i j ^ 2) = ∑ i : Axis, ∑ j : Axis, R₀ i j ^ 2 :=
      Complex.ofReal_injective (by
        rw [← screenPair_spatialPolarization, ← screenPair_spatialPolarization, hsp,
          screenPair_spatialRepresentative p hp T hT]
        exact screenPair_lorentz A (spatialPolarization R₀).1 (spatialPolarization R₀).1)
    have hnorm₀ : (∑ i : Axis, ∑ j : Axis, R₀ i j ^ 2) ≤ 324 := by
      calc
        _ ≤ ∑ _ : Axis, ∑ _ : Axis, (36 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          have hh := abs_ttBasisCoeff_le k i j a b
          rw [← ttBasis_apply] at hh
          simpa only [sq_abs, show (6 : ℝ) ^ 2 = 36 by norm_num] using
            (pow_le_pow_left₀ (abs_nonneg (R₀ i j)) hh 2)
        _ = 324 := by norm_num [Axis]
    have hbound (i j : Axis) : |R i j| ≤ 18 := by
      have hle₁ : R i j ^ 2 ≤ ∑ t : Axis, R i t ^ 2 :=
        Finset.single_le_sum (f := fun t => R i t ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have hle₂ : (∑ t : Axis, R i t ^ 2) ≤ ∑ s : Axis, ∑ t : Axis, R s t ^ 2 :=
        Finset.single_le_sum (f := fun s => ∑ t : Axis, R s t ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hh := hle₁.trans (hle₂.trans (hnorm.le.trans hnorm₀))
      apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : 0 ≤ (18 : ℝ))).mp
      simpa only [sq_abs] using (show R i j ^ 2 ≤ (18 : ℝ) ^ 2 by linarith)
    refine ⟨tensorWeights (momentumMap A k) R, timeGaugeVector p T,
      abs_tensorWeights_le _ R hbound, timeGaugeVector_transverse p hp T hT, ?_⟩
    have hre := reconstruct_tensor (momentumMap A k) R hRs hRt hRp
    simp_rw [← traceWith_basis_real, Complex.conj_ofReal] at hre
    rw [hre]
    apply Prod.ext
    · change T = (spatialPolarization R).1 + gaugeTensor p (timeGaugeVector p T)
      rw [hsp, show S = T - gaugeTensor p (timeGaugeVector p T) from rfl, sub_add_cancel]
    · simp [basisMode, lorentzMode, spatialPolarization]

end QG.Scalar.Scattering
