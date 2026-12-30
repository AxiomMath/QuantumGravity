import QG.Scalar.Measurements.NullFaces.Flux.FaceAngularDecay
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular

/-! Uniform angular decay for radial coefficient jets on the closed cut. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Classical ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Measurements.Stations

open private seedTrace_integral_smoothAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular

set_option autoImplicit false

private def radialDerivative (f : ℝ × Space3 → ℝ) (p : ℝ × Space3) : ℝ :=
  fderiv ℝ f p (1,0)

private theorem coefficient_smooth {d : ℝ} {f : ℝ × Space3 → ℝ}
    (hf : FaceAngularSmooth d f) (H : Harmonics) (j : ModeIndex) (m : ℕ)
    {r : ℝ} (hr : r ∈ Icc 0 d) : ContDiffAt ℝ m (faceAngularCoefficient H f j) r := by
  let g (p : QuotientPoint × Space3) := f (p.1.2,p.2) * H.atMode j p.2
  have hg (n : Angle) : ContDiffAt ℝ m g ((0,r),n.val) :=
    ((hf r hr n m).comp (f := fun p : QuotientPoint × Space3 => (p.1.2,p.2))
      ((0,r),n.val) (contDiffAt_fst.snd.prodMk contDiffAt_snd)).mul
      ((H.smooth j.degree j.component m).contDiffAt.comp ((0,r),n.val) contDiffAt_snd)
  exact (seedTrace_integral_smoothAt (E := g) m hg).comp (f := fun s : ℝ => ((0:ℝ),s))
    r (contDiffAt_const.prodMk contDiffAt_id)

private theorem coefficient_iteratedDerivWithin {d : ℝ} (hd : 0 < d)
    {f : ℝ × Space3 → ℝ} (hf : FaceAngularSmooth d f) (H : Harmonics) (j : ModeIndex)
    (m : ℕ) {r : ℝ} (hr : r ∈ Icc 0 d) :
    iteratedDerivWithin m (faceAngularCoefficient H f j) (Icc 0 d) r =
      faceAngularCoefficient H (radialDerivative^[m] f) j r := by
  induction m generalizing f with
  | zero => rw [iteratedDerivWithin_zero, Function.iterate_zero_apply]
  | succ m ih =>
    have hDeriv : EqOn (derivWithin (faceAngularCoefficient H f j) (Icc 0 d))
        (faceAngularCoefficient H (radialDerivative f) j) (Icc 0 d) :=
      fun s hs => (hf.coefficient_hasDerivAt H j hs).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hd s hs)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr (n := m) hDeriv hr,
      Function.iterate_succ_apply]
    exact ih hf.radial

private theorem coefficient_bound {f : ℝ × Space3 → ℝ} (H : Harmonics) (j : ModeIndex)
    {r A : ℝ} (hA : 0 ≤ A) (hBound : ∀ n : Angle, |f (r,n.val)| ≤ A) :
    |faceAngularCoefficient H f j r| ≤ (solid.real univ + 1) * A := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  let Y (n : Angle) := H.atMode j n.val
  have hY : Continuous Y := (H.smooth j.degree j.component 0).continuous.comp continuous_subtype_val
  have hSquare : Integrable (fun n => Y n * Y n) solid :=
    (hY.mul hY).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hOrtho : (∫ n : Angle, Y n * Y n ∂solid) = 1 :=
    (H.orthogonal j.degree j.degree j.component j.component).trans (ite_eq_left ⟨rfl,rfl⟩)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (((integrable_const (1:ℝ)).add hSquare).const_mul A) ?_).trans_eq ?_
  · refine Eventually.of_forall fun n => ?_
    change ‖f (r,n.val) * Y n‖ ≤ A * (1 + Y n * Y n)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hYBound : |Y n| ≤ 1 + Y n * Y n := by
      nlinarith only [sq_nonneg (|Y n| - 1), sq_abs (Y n), abs_nonneg (Y n)]
    exact (mul_le_mul_of_nonneg_right (hBound n) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hYBound hA)
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (integrable_const _) hSquare, integral_const,
      smul_eq_mul, mul_one, hOrtho, mul_comm A]

private theorem coefficient_laplacian_iterate {d : ℝ} {f : ℝ × Space3 → ℝ}
    (hf : FaceAngularSmooth d f) (H : Harmonics) (j : ModeIndex) (hj : 2 ≤ j.degree)
    {r : ℝ} (hr : r ∈ Icc 0 d) (q : ℕ) :
    faceAngularCoefficient H (faceAngularLaplacian^[q] f) j r =
      (-angular j)^q * faceAngularCoefficient H f j r := by
  induction q generalizing f with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ q ih =>
    rw [Function.iterate_succ_apply, ih hf.laplacian, pow_succ]
    unfold faceAngularCoefficient
    rw [hf.laplacian_read H j hj hr, ← neg_mul, mul_assoc]

private theorem coefficient_decay {d : ℝ} {f : ℝ × Space3 → ℝ}
    (hf : FaceAngularSmooth d f) (H : Harmonics) (q : ℕ) (j : ModeIndex)
    {r A : ℝ} (hr : r ∈ Icc 0 d) (hA : 0 ≤ A)
    (hBound : ∀ n : Angle, |f (r,n.val)| ≤ A ∧ |(faceAngularLaplacian^[q] f) (r,n.val)| ≤ A) :
    |faceAngularCoefficient H f j r| ≤
      (4^q * (solid.real univ + 1)) * A / ((j.degree:ℝ)+1)^(2*q) := by
  have hM : 0 ≤ solid.real univ + 1 := by positivity
  apply (le_div_iff₀ (by positivity)).mpr
  by_cases hj : 2 ≤ j.degree
  · have hL := coefficient_bound H j hA (fun n => (hBound n).2)
    have hAngular : 0 ≤ angular j := by unfold angular; positivity
    rw [coefficient_laplacian_iterate hf H j hj hr q, abs_mul, abs_pow, abs_neg,
      abs_of_nonneg hAngular] at hL
    have hDegree : (2:ℝ) ≤ j.degree := by exact_mod_cast hj
    have hBase : ((j.degree:ℝ)+1)^2 ≤ 4 * angular j := by
      unfold angular
      nlinarith only [hDegree, sq_nonneg (j.degree:ℝ)]
    have hPower : ((j.degree:ℝ)+1)^(2*q) ≤ 4^q * (angular j)^q := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hBase q
    calc
      _ ≤ |faceAngularCoefficient H f j r| * (4^q * (angular j)^q) :=
        mul_le_mul_of_nonneg_left hPower (abs_nonneg _)
      _ = 4^q * ((angular j)^q * |faceAngularCoefficient H f j r|) := by ring
      _ ≤ 4^q * ((solid.real univ + 1) * A) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by ring
  · have hDegree : (j.degree:ℝ) ≤ 1 := by exact_mod_cast (by omega : j.degree ≤ 1)
    have hBase : ((j.degree:ℝ)+1)^2 ≤ 4 :=
      (pow_le_pow_left₀ (by positivity) (show (j.degree:ℝ)+1 ≤ 2 by linarith) 2).trans
        (by norm_num)
    have hPower : ((j.degree:ℝ)+1)^(2*q) ≤ 4^q := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hBase q
    have hF := coefficient_bound H j hA (fun n => (hBound n).1)
    exact (mul_le_mul hF hPower (by positivity) (mul_nonneg hM hA)).trans_eq (by ring)

theorem flight_angular_jets {d : ℝ} (hd : 0 < d) (H : Harmonics) (q k : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ {f : ℝ × Space3 → ℝ}, FaceAngularSmooth d f →
      ∀ {A : ℝ}, 0 ≤ A →
      (∀ r ∈ Icc 0 d, ∀ n : Angle, ∀ m : ℕ, m ≤ k →
        let g := (fun (h : ℝ × Space3 → ℝ) (p : ℝ × Space3) => fderiv ℝ h p (1,0))^[m] f
        |g (r,n.val)| ≤ A ∧ |(faceAngularLaplacian^[q] g) (r,n.val)| ≤ A) →
      ∀ j r, r ∈ Icc 0 d →
        ContDiffAt ℝ k (faceAngularCoefficient H f j) r ∧
        ∀ m : ℕ, m ≤ k →
          |iteratedDeriv m (faceAngularCoefficient H f j) r| ≤ K*A / ((j.degree:ℝ)+1)^(2*q) := by
  refine ⟨4^q * (solid.real univ + 1), by positivity, ?_⟩
  intro f hf A hA hBound j r hr
  refine ⟨coefficient_smooth hf H j k hr, ?_⟩
  intro m hm
  have hSmooth (k : ℕ) : FaceAngularSmooth d (radialDerivative^[k] f) := by
    induction k with
    | zero => exact hf
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.radial
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hd)
    (coefficient_smooth hf H j m hr) hr, coefficient_iteratedDerivWithin hd hf H j m hr]
  exact coefficient_decay (hSmooth m) H q j hr hA (fun n => hBound r hr n m hm)

end QG.Scalar.Fields
