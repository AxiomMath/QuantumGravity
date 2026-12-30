import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapGeometry
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshScreenDerivative
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! All-order Cartesian screen estimates on the active leg annuli. -/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson.TensorTests QG.Scalar.Geometry

/-- A derivative lowers the degree of positive-scale homogeneity by
its order. The angular constant is uniform on the compact unit sphere. -/
theorem relativeEntry_wickShell_homogeneousJet_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y}
    (d : ℝ) (hf : ∀ x ≠ 0, ContDiffAt ℝ ∞ f x)
    (hscale : ∀ (s : ℝ), 0 < s → ∀ x, f (s • x) = (s ^ d) • f x) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ N, ∀ x ≠ 0,
      ‖iteratedFDeriv ℝ i f x‖ ≤ C * ‖x‖ ^ d * (‖x‖⁻¹)^i := by
  obtain ⟨C,hC,hDer⟩ := relativeEntry_wickShell_compactJet_bound (isCompact_sphere (0 : X) 1)
    (fun x hx => hf x (by intro h; simp [h] at hx)) N
  refine ⟨C,hC, ?_⟩
  intro i hi x hx
  let r := ‖x‖⁻¹
  let L : X →L[ℝ] X := r • ContinuousLinearMap.id ℝ X
  let U : Set X := {z | z ≠ 0}
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hx)
  have hU : IsOpen U := isOpen_ne_fun continuous_id continuous_const
  have hPre : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hxU : x ∈ L ⁻¹' U := smul_ne_zero hr.ne' hx
  have hLx : L x ∈ U := hxU
  have hSmooth : ContDiffOn ℝ ∞ f U := fun z hz => (hf z hz).contDiffWithinAt
  have hComp := L.iteratedFDerivWithin_comp_right hSmooth hU.uniqueDiffOn hPre.uniqueDiffOn hxU
    (show (i : ℕ∞ω) ≤ ∞ by simp)
  rw [iteratedFDerivWithin_of_isOpen i hPre hxU, iteratedFDerivWithin_of_isOpen i hU hLx] at hComp
  change iteratedFDeriv ℝ i (fun y => f (r • y)) x = _ at hComp
  simp_rw [hscale r hr] at hComp
  rw [iteratedFDeriv_const_smul_apply' ((hf x hx).of_le (by simp : (i : ℕ∞ω) ≤ ∞))] at hComp
  have hs : L x ∈ Metric.sphere (0 : X) 1 := by
    change dist (r • x) 0 = 1
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hL : ‖L‖ ≤ r := by
    change ‖r • ContinuousLinearMap.id ℝ X‖ ≤ r
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le ContinuousLinearMap.norm_id_le
  have hNorm := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ i f (L x)) (fun _ => L)
  have hrpow : 0 < r ^ d := Real.rpow_pos_of_pos hr d
  rw [← hComp, norm_smul, Real.norm_of_nonneg hrpow.le, Finset.prod_const, Finset.card_fin] at hNorm
  have hBound := hNorm.trans (mul_le_mul (hDer i hi (L x) hs)
    (pow_le_pow_left₀ (norm_nonneg _) hL i) (by positivity) (by linarith))
  rw [mul_comm (r ^ d), ← le_div_iff₀ hrpow, div_eq_mul_inv] at hBound
  have hInv : (r ^ d)⁻¹ = ‖x‖ ^ d := by
    simp [r, Real.inv_rpow]
  rw [hInv, mul_right_comm] at hBound
  exact hBound

/-- All-order Cartesian tensor-screen derivatives, uniform over the
input and output spin components. This is the actual screen projection,
which is also the coefficient of a projected constant tensor. -/
theorem relativeEntry_wickShell_screenJet_bound (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : Component, ∀ i ≤ N, ∀ (k : Space3), k ≠ 0 →
      ‖iteratedFDeriv ℝ i (fun z => screenCoordinate a z b) k‖ ≤ C * (‖k‖⁻¹)^i := by
  have h (a b : Component) := relativeEntry_wickShell_homogeneousJet_bound
    (f := fun k => screenCoordinate a k b) 0
    (fun _ hk => contDiffAt_screenCoordinate a b hk)
    (fun _ hr k => by simpa using radialMeshScreen_scale a b k hr.ne') N
  choose C hC hBound using h
  refine ⟨∑ a, ∑ b, C a b, Finset.sum_nonneg (fun a _ => Finset.sum_nonneg
    (fun b _ => (zero_le_one.trans (hC a b)))), ?_⟩
  intro a b i hi k hk
  have hSum : C a b ≤ ∑ u, ∑ v, C u v :=
    (Finset.single_le_sum (fun v _ => zero_le_one.trans (hC a v)) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => zero_le_one.trans (hC u v))
        (Finset.mem_univ a))
  have hLocal := hBound a b i hi k hk
  rw [Real.rpow_zero, mul_one] at hLocal
  exact hLocal.trans (mul_le_mul_of_nonneg_right hSum (by positivity))

/-- Each amplitude normalization contributes an inverse square root of a
leg norm, and one inverse leg norm per Cartesian derivative. -/
theorem relativeEntry_wickShell_inverseSqrtLegJet_bound (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ N, ∀ k : Space3, k ≠ 0 →
      ‖iteratedFDeriv ℝ i (fun x : Space3 => ‖x‖ ^ (-(1 / 2) : ℝ)) k‖ ≤
        C * ‖k‖ ^ (-(1 / 2) : ℝ) * (‖k‖⁻¹)^i := by
  refine relativeEntry_wickShell_homogeneousJet_bound (-(1 / 2) : ℝ) ?_ ?_ N
  · intro k hk
    exact (contDiffAt_id.norm ℝ hk).rpow_const_of_ne (norm_ne_zero_iff.mpr hk)
  · intro s hs k
    rw [norm_smul, Real.norm_of_nonneg hs.le, Real.mul_rpow hs.le (norm_nonneg _), smul_eq_mul]

end QG.Scalar.Fields
