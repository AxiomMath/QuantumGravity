import QG.Scalar.Geometry.ForwardRates.ForwardUniformJets

/-! Uniform metric coefficients on the positive-determinant slab. -/

noncomputable section
open Filter MeasureTheory Set Matrix
namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry

set_option maxHeartbeats 1200000

namespace UniformSpatialJets

variable {K : Set ℝ} {F : ℝ → Function3} {e : ℝ} {n : ℕ}

theorem inv (hF : UniformSpatialJets K .sup n F) (he : 0 < e)
    (hlo : ∀ s ∈ K, ∀ x, e ≤ F s x) :
    UniformSpatialJets K .sup n (fun s x => (F s x)⁻¹) := by
  have hPos (s : ℝ) (hs : s ∈ K) (x : Space3) := he.trans_le (hlo s hs x)
  have hSmooth (s : ℝ) (hs : s ∈ K) (m : ℕ) :
      ContDiff ℝ m (fun x => (F s x)⁻¹) :=
    (hF.smooth s hs m).inv (fun x => (hPos s hs x).ne')
  have hValue : UniformSpatialBound K .sup (fun s x => (F s x)⁻¹) :=
    ⟨e⁻¹, inv_nonneg.mpr he.le, fun s hs x => by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hPos s hs x).le)]
      exact (inv_le_inv₀ (hPos s hs x) he).mpr (hlo s hs x)⟩
  induction n with
  | zero =>
    exact ⟨hSmooth, fun a ha => by rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp ha)]; exact hValue⟩
  | succ n ih =>
    apply of_value_diff hSmooth hValue
    intro i
    have hInv := ih (hF.lower (Nat.le_succ n))
    apply (((hInv.mulLeft hInv).mulLeft (hF.diff i)).scale (-1)).congrOn
    intro s hs
    funext x
    have hd := (hasDerivAt_inv (hPos s hs x).ne').comp_hasFDerivAt x
      ((hF.smooth s hs 1).differentiable one_ne_zero x).hasFDerivAt
    change _ = fderiv ℝ ((fun a : ℝ => a⁻¹) ∘ F s) x (axis i)
    rw [hd.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, partialD, pow_two]
    ring

theorem sqrt (hF : UniformSpatialJets K .sup n F) (he : 0 < e)
    (hlo : ∀ s ∈ K, ∀ x, e ≤ F s x) :
    UniformSpatialJets K .sup n (fun s x => Real.sqrt (F s x)) := by
  have hPos (s : ℝ) (hs : s ∈ K) (x : Space3) := he.trans_le (hlo s hs x)
  have hSmooth (s : ℝ) (hs : s ∈ K) (m : ℕ) : ContDiff ℝ m (fun x => Real.sqrt (F s x)) :=
    (hF.smooth s hs m).sqrt (fun x => (hPos s hs x).ne')
  have hValue : UniformSpatialBound K .sup (fun s x => Real.sqrt (F s x)) := by
    obtain ⟨C,_,hC⟩ := hF.value
    refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun s hs x => ?_⟩
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hC s hs x))
  induction n with
  | zero =>
    exact ⟨hSmooth, fun a ha => by rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp ha)]; exact hValue⟩
  | succ n ih =>
    apply of_value_diff hSmooth hValue
    intro i
    have hSqrt := ih (hF.lower (Nat.le_succ n))
    have hInv := hSqrt.inv (Real.sqrt_pos.mpr he) (fun s hs x => Real.sqrt_le_sqrt (hlo s hs x))
    apply ((hInv.mulLeft (hF.diff i)).scale (1/2)).congrOn
    intro s hs
    funext x
    have hd := ((hF.smooth s hs 1).differentiable one_ne_zero x).hasFDerivAt.sqrt (hPos s hs x).ne'
    change _ = fderiv ℝ (fun y => Real.sqrt (F s y)) x (axis i)
    rw [hd.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, partialD, div_eq_mul_inv, _root_.mul_inv_rev]
    ring

end UniformSpatialJets

private theorem uniform_metric_det {K : Set ℝ} {h : ℝ → Metric3} {n : ℕ}
    (hh : ∀ i j : Axis, UniformSpatialJets K .sup n (fun s x => h s x i j)) :
    UniformSpatialJets K .sup n (fun s x => (h s x).det) := by
  simp only [Matrix.det_apply', Fin.prod_univ_three]
  exact UniformSpatialJets.sum _ fun σ _ =>
    (((hh (σ 0) 0).mulLeft (hh (σ 1) 1)).mulLeft (hh (σ 2) 2)).scale _

theorem uniform_metric_coefficients {K : Set ℝ} {h : ℝ → Metric3} {n : ℕ} {e : ℝ}
    (hh : ∀ i j : Axis, UniformSpatialJets K .sup n (fun s x => h s x i j))
    (he : 0 < e) (hlo : ∀ s ∈ K, ∀ x, e ≤ (h s x).det) :
    (∀ i j : Axis, UniformSpatialJets K .sup n (fun s x => (h s x)⁻¹ i j)) ∧
    UniformSpatialJets K .sup n (fun s x => Real.sqrt (h s x).det) ∧
    UniformSpatialJets K .sup n (fun s x => (Real.sqrt (h s x).det)⁻¹) := by
  have hdet := uniform_metric_det hh
  have hv := hdet.sqrt he hlo
  refine ⟨fun i j => ?_, hv, hv.inv (Real.sqrt_pos.mpr he) (fun s hs x => Real.sqrt_le_sqrt (hlo s hs x))⟩
  let B (s : ℝ) : Metric3 := fun x => (h s x).updateRow j (Pi.single i 1)
  have hB (a b : Axis) : UniformSpatialJets K .sup n (fun s x => B s x a b) := by
    by_cases ha : a = j
    · subst a
      simp only [B, Matrix.updateRow_self]
      exact UniformSpatialJets.constant K n _
    · simpa only [B, Matrix.updateRow_ne ha] using hh a b
  have heq : (fun s x => (h s x)⁻¹ i j) = (fun s x => (h s x).det⁻¹ * (B s x).det) := by
    funext s x
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  rw [heq]
  exact (hdet.inv he hlo).mulLeft (uniform_metric_det hB)

end QG.Scalar.Geometry.Dirichlet
