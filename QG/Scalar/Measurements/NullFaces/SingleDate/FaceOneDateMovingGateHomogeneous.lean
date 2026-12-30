import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCollarPotentialTail

/-! Cartesian jets of the exact homogeneous Cauchy factors of the gate. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Boson
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding (collarDerivativeSymbol)
open QG.Scalar.Binding.PressureFillingWeylPhaseVolume (scalarTTProjection)
open QG.Boson.TensorTests (screenCoordinate contDiffAt_screenCoordinate)
open private plane momentumSquare tensorCoeff from QG.Boson.TensorTests.Screen
open private collarDerivativeSymbol_smooth collarDerivativeSymbol_smul
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCollarPotentialTail

private theorem screenCoordinate_scale (a b : Component) (k : Space3) {r : ℝ}
    (hr : r ≠ 0) (hk : k ≠ 0) :
    screenCoordinate a (r • k) b = screenCoordinate a k b := by
  have hM : momentumSquare (r • k) = r ^ 2 * momentumSquare k := by
    unfold momentumSquare
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have h (x y : Axis) : plane (r • k) x y = plane k x y := by
    have hsq : momentumSquare k = ‖k‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq k).symm
    unfold plane
    simp only [PiLp.smul_apply, smul_eq_mul, hM]
    field_simp [hr, hsq, norm_ne_zero_iff.mpr hk]
  rcases a with ⟨x,y⟩ | a <;> rcases b with ⟨i,j⟩ | b
  · simp [screenCoordinate, smul_ne_zero hr hk, hk, tensorCoeff, h]
  all_goals rfl

private def collarHomogeneous (w : ℝ) (is : List Axis) (i j : Component) (k : Space3) : ℂ :=
  collarDerivativeSymbol is k * ((‖k‖ ^ w : ℝ) : ℂ) * scalarTTProjection k i j

private theorem collarHomogeneous_smooth (w : ℝ) (is : List Axis) (i j : Component)
    {k : Space3} (hk : k ≠ 0) : ContDiffAt ℝ ∞ (collarHomogeneous w is i j) k := by
  have hNorm := (contDiffAt_norm ℝ (n := ∞) hk).rpow_const_of_ne
    (p := w) (norm_ne_zero_iff.mpr hk)
  exact ((collarDerivativeSymbol_smooth is).contDiffAt.mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp k hNorm)).mul
    (contDiffAt_screenCoordinate j i hk)

private theorem collarHomogeneous_scale (w : ℝ) (is : List Axis) (i j : Component)
    {r : ℝ} (hr : 0 < r) {k : Space3} (hk : k ≠ 0) :
    collarHomogeneous w is i j (r • k) =
      (r ^ (w + (is.length : ℝ)) : ℝ) • collarHomogeneous w is i j k := by
  unfold collarHomogeneous scalarTTProjection
  rw [collarDerivativeSymbol_smul, norm_smul, Real.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le (norm_nonneg _), screenCoordinate_scale j i k hr.ne' hk,
    Real.rpow_add hr, Real.rpow_natCast]
  simp only [Complex.ofReal_mul, Complex.real_smul]
  ring

private theorem homogeneous_jet_scale {f : Space3 → ℂ} {e : ℝ}
    (hs : ∀ k ≠ 0, ContDiffAt ℝ ∞ f k)
    (hHom : ∀ r > 0, ∀ k ≠ 0, f (r • k) = (r ^ e : ℝ) • f k)
    (n : ℕ) {r : ℝ} (hr : 0 < r) {k : Space3} (hk : k ≠ 0) :
    r^n * ‖iteratedFDeriv ℝ n f (r • k)‖ =
      r^e * ‖iteratedFDeriv ℝ n f k‖ := by
  let L : Space3 →L[ℝ] Space3 := r • ContinuousLinearMap.id ℝ Space3
  let s : Set Space3 := {0}ᶜ
  have hopen : IsOpen s := isOpen_compl_singleton
  have hks : k ∈ s := hk
  have hrs : L k ∈ s := smul_ne_zero hr.ne' hk
  have hf (x : Space3) (hx : x ∈ s) : ContDiffAt ℝ (n : ℕ∞ω) f x :=
    (hs x (show x ≠ 0 from hx)).of_le (by simp)
  have hcomp := L.iteratedFDerivWithin_comp_right
    (fun x hx => (hf x hx).contDiffWithinAt)
    hopen.uniqueDiffOn (hopen.preimage L.continuous).uniqueDiffOn (x := k) hrs
    (show (n : ℕ∞ω) ≤ n from le_rfl)
  have heq : f ∘ L =ᶠ[𝓝 k] fun x => (r^e : ℝ) • f x := by
    filter_upwards [eventually_ne_nhds hk] with x hx
    exact hHom r hr x hx
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (hopen.preimage L.continuous).uniqueDiffOn
      ((hf (L k) hrs).comp k L.contDiff.contDiffAt) (show k ∈ L ⁻¹' s from hrs),
    iteratedFDerivWithin_eq_iteratedFDeriv hopen.uniqueDiffOn (hf (L k) hrs) hrs,
    (heq.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_const_smul_apply' (hf k hks)] at hcomp
  have hmap : (iteratedFDeriv ℝ n f (L k)).compContinuousLinearMap (fun _ => L) =
      r^n • iteratedFDeriv ℝ n f (L k) := by
    ext v
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply]
    simpa only [L, smul_apply, ContinuousLinearMap.id_apply, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] using
      (iteratedFDeriv ℝ n f (L k)).map_smul_univ (fun _ => r) v
  rw [hmap] at hcomp
  have h := congrArg norm hcomp.symm
  simpa only [L, smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg (pow_nonneg hr.le n), Real.norm_of_nonneg (Real.rpow_nonneg hr.le e)] using h

private theorem homogeneous_jet_bound {f : Space3 → ℂ} {e : ℝ}
    (hs : ∀ k ≠ 0, ContDiffAt ℝ ∞ f k)
    (hHom : ∀ r > 0, ∀ k ≠ 0, f (r • k) = (r ^ e : ℝ) • f k)
    (n : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ k : Space3, k ≠ 0 →
      ‖iteratedFDeriv ℝ n f k‖ ≤ B * ‖k‖ ^ (e - n) := by
  let S := Metric.sphere (0 : Space3) 1
  have hc : ContinuousOn (fun k : Space3 => ‖iteratedFDeriv ℝ n f k‖) S := by
    intro k hk
    have hkn : ‖k‖ = 1 := by simpa [S] using hk
    exact ((hs k (norm_ne_zero_iff.mp (hkn.trans_ne one_ne_zero))).continuousAt_iteratedFDeriv
      (by simp : (n : ℕ∞ω) ≤ ∞)).norm.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : Space3) 1).bddAbove_image hc
  refine ⟨max 0 B, le_max_left _ _, fun k hk => ?_⟩
  let r := ‖k‖
  let y := r⁻¹ • k
  have hr : 0 < r := norm_pos_iff.mpr hk
  have hy : ‖y‖ = 1 := by simp [y, r, norm_smul, norm_ne_zero_iff.mpr hk]
  have hy₀ : y ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  have hyS : y ∈ S := by simpa [S] using hy
  have hky : r • y = k := by simp [y, smul_smul, hr.ne']
  have he := homogeneous_jet_scale hs hHom n hr hy₀
  rw [hky] at he
  change ‖iteratedFDeriv ℝ n f k‖ ≤ max 0 B * r ^ (e - n)
  apply (mul_le_mul_iff_right₀ (pow_pos hr n)).mp
  calc
    _ = r^e * ‖iteratedFDeriv ℝ n f y‖ := he
    _ ≤ r^e * max 0 B := mul_le_mul_of_nonneg_left
      ((hB (mem_image_of_mem _ hyS)).trans (le_max_right _ _)) (Real.rpow_nonneg hr.le _)
    _ = r^n * (max 0 B * r ^ (e - n)) := by
      rw [← Real.rpow_natCast, mul_left_comm, ← Real.rpow_add hr]
      rw [show (n : ℝ) + (e - n) = e by ring, mul_comm]

/-- The literal homogeneous factor in each component has its exact degree
after any number of Cartesian derivatives. -/
theorem oneDate_collarHomogeneous_jet (w : ℝ) (is : List Axis) (i j : Component) (n : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ k : Space3, k ≠ 0 →
      ‖iteratedFDeriv ℝ n (collarHomogeneous w is i j) k‖ ≤
        B * ‖k‖ ^ (w + (is.length : ℝ) - n) :=
  homogeneous_jet_bound (fun _ => collarHomogeneous_smooth w is i j)
    (fun _ hr _ hk => collarHomogeneous_scale w is i j hr hk) n

end QG.Scalar.Laboratory
