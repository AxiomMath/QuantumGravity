import QG.Scalar.Geometry.Radial.Evolution.RadialInverseEnergy
import QG.Scalar.Geometry.MassVariation.MassRayCompactEntranceJets

/-! Compact-date spatial bounds for the actual radial principal matrices. -/

noncomputable section
open Set MeasureTheory
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The common off-diagonal coefficient of both conjugated principal
blocks is the selected lapse times the inverse square of the conformal
factor. All entries and their indicated spatial derivatives are bounded
uniformly over the compact date set and all of physical space. -/
theorem radial_principal_coefficients_on_compact
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ B ≥ (0 : ℝ), ∃ N ≥ (0 : ℝ), ∀ t ∈ K, ∀ k i j,
      ContDiff ℝ 1 (fun x => radialSymmetricPrincipalSix A t k x i j) ∧
      (∀ x, ‖radialSymmetricPrincipalSix A t k x i j‖ ≤ B) ∧
      ∀ x, ‖partialD (fun y => radialSymmetricPrincipalSix A t k y i j) k x‖ ≤ N := by
  obtain ⟨C, hC, hAux⟩ := continuation_centre_auxiliary_spatialDerivative_norms_on_compact A hK 1
  let B := 1 + C
  let D := C + B * C
  have hB : 0 ≤ B := add_nonneg zero_le_one hC
  have hD : 0 ≤ D := add_nonneg hC (mul_nonneg hB hC)
  refine ⟨B,hB,D,hD,fun t ht k i j => ?_⟩
  obtain ⟨_,_,_,hLift,_,hStat,_⟩ := A.lift t
  let H (x : Space3) := 1 + (A.a t).1.1 x
  let N (x : Space3) := 1 + (A.a t).2.1 x
  let F (x : Space3) := (Real.sqrt (H x))⁻¹
  let J (x : Space3) := N x * F x
  have hψ (x : Space3) : 1 ≤ conf (A.D t) ‖x‖ :=
    regularSolve_conformal_ge_one (regularSolve_toAmp_of_represents (A.lift t)) x
  have hHeq (x : Space3) : H x = conf (A.D t) ‖x‖ ^ 4 := by
    dsimp only [H]
    rw [(hLift x).1]
    ring
  have hH (x : Space3) : 1 ≤ H x := by
    rw [hHeq]; exact one_le_pow₀ (hψ x)
  have hS (x : Space3) : 1 ≤ Real.sqrt (H x) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hH x)
  have hN (x : Space3) : 0 < N x := (hStat.margins x).2.1
  have hHC : ContDiff ℝ 1 H := contDiff_const.add
    ((hStat.regular _ (auxiliarySlot_mem (A.a t) (false, none))).1 1)
  have hNC : ContDiff ℝ 1 N := contDiff_const.add
    ((hStat.regular _ (auxiliarySlot_mem (A.a t) (true, none))).1 1)
  have hFC : ContDiff ℝ 1 F := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have hSx : 0 < Real.sqrt (H x) := zero_lt_one.trans_le (hS x)
    exact ((Real.contDiffAt_sqrt (zero_lt_one.trans_le (hH x)).ne').comp x hHC.contDiffAt).inv hSx.ne'
  have hFpos (x : Space3) : 0 ≤ F x := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hF1 (x : Space3) : ‖F x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hFpos x)]
    exact inv_le_one_of_one_le₀ (hS x)
  have hNM (x : Space3) : ‖N x‖ ≤ B := by
    have h : ‖(A.a t).2.1 x‖ ≤ C := (hAux t ht (true, none) [] (by decide)).1 x
    have h₁ : ‖(1 : ℝ)‖ ≤ 1 := norm_one.le
    exact (norm_add_le _ _).trans (add_le_add h₁ h)
  have hAuxD (b : Bool) (x : Space3) :
      ‖partialD (auxiliarySlot (A.a t) (b,none)) k x‖ ≤ C :=
    (hAux t ht (b, none) [k] (by simp)).1 x
  have hDH (x : Space3) : ‖partialD H k x‖ ≤ C := by
    have h := (((hStat.regular _ (auxiliarySlot_mem (A.a t) (false,none))).1 1).differentiable
      one_ne_zero x).hasFDerivAt.const_add (1 : ℝ)
    have he : fderiv ℝ H x = fderiv ℝ (auxiliarySlot (A.a t) (false, none)) x := h.fderiv
    rw [partialD, he]
    exact hAuxD false x
  have hDN (x : Space3) : ‖partialD N k x‖ ≤ C := by
    have h := (((hStat.regular _ (auxiliarySlot_mem (A.a t) (true,none))).1 1).differentiable
      one_ne_zero x).hasFDerivAt.const_add (1 : ℝ)
    have he : fderiv ℝ N x = fderiv ℝ (auxiliarySlot (A.a t) (true, none)) x := h.fderiv
    rw [partialD, he]
    exact hAuxD true x
  have hDF (x : Space3) : ‖partialD F k x‖ ≤ C := by
    have hs : 0 < Real.sqrt (H x) := zero_lt_one.trans_le (hS x)
    have hder := ((Real.hasDerivAt_sqrt (zero_lt_one.trans_le (hH x)).ne').inv hs.ne')
    have hd := hder.hasFDerivAt.comp x (hHC.differentiable one_ne_zero x).hasFDerivAt
    have he : partialD F k x =
        (-(1 / (2 * Real.sqrt (H x))) / (Real.sqrt (H x)) ^ 2) * partialD H k x := by
      change fderiv ℝ (((fun y : ℝ => Real.sqrt y)⁻¹) ∘ H) x (axis k) = _
      rw [hd.fderiv]
      exact mul_comm _ _
    rw [he, norm_mul]
    have hFirst : ‖1 / (2 * Real.sqrt (H x))‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (div_le_one (by positivity)).mpr (by linarith only [hS x])
    have hSecond : 1 ≤ (Real.sqrt (H x)) ^ 2 := one_le_pow₀ (hS x)
    have hfactor : ‖-(1 / (2 * Real.sqrt (H x))) / (Real.sqrt (H x)) ^ 2‖ ≤ 1 := by
      rw [norm_div, norm_neg, Real.norm_eq_abs ((Real.sqrt (H x)) ^ 2), abs_of_nonneg (sq_nonneg _)]
      exact (div_le_one (zero_lt_one.trans_le hSecond)).mpr (hFirst.trans hSecond)
    exact (mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)).trans (by simpa using hDH x)
  have hJm (x : Space3) : ‖J x‖ ≤ B := by
    dsimp only [J]
    rw [norm_mul]
    exact (mul_le_mul (hNM x) (hF1 x) (norm_nonneg _) hB).trans_eq (mul_one _)
  have hJD (x : Space3) : ‖partialD J k x‖ ≤ D := by
    dsimp only [J]
    rw [QG.Geometry.partialD_mul (hNC.differentiable one_ne_zero x) (hFC.differentiable one_ne_zero x)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h₁ := mul_le_mul (hDN x) (hF1 x) (norm_nonneg _) hC
    have h₂ := mul_le_mul (hNM x) (hDF x) (norm_nonneg _) hB
    dsimp only [D]
    linarith only [h₁, h₂]
  have hOff (c : Component) (x : Space3) :
      Real.sqrt (radialPrincipalWeight A t x c none *
        radialPrincipalWeight A t x c (some k)) = J x := by
    let ψ := conf (A.D t) ‖x‖
    have hψn : ψ ≠ 0 := (zero_lt_one.trans_le (hψ x)).ne'
    have hsq : Real.sqrt (H x) = ψ ^ 2 := by
      rw [hHeq, show ψ ^ 4 = (ψ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    unfold J F
    rw [hsq, ← Real.sqrt_sq (mul_nonneg (hN x).le (inv_nonneg.mpr (sq_nonneg ψ)))]
    congr 1
    rcases c with c | c
    · change N x * ψ ^ 2 * (N x * (ψ ^ 6)⁻¹) = _
      field_simp [hψn]
    · change N x * (ψ ^ 6)⁻¹ * (N x * ψ ^ 2) = _
      field_simp [hψn]
  by_cases h : i.1 = j.1
  · by_cases hs : i.2 = j.2
    · simp only [radialSymmetricPrincipalSix, ite_eq_left h, ite_eq_left hs]
      refine ⟨(hStat.regular _ (auxiliarySlot_mem (A.a t) (true, some k))).1 1, ?_, ?_⟩
      · intro x
        exact ((hAux t ht (true, some k) [] (by decide)).1 x).trans (by dsimp [B]; linarith)
      · intro x
        exact ((hAux t ht (true, some k) [k] (by simp)).1 x).trans
          (le_add_of_nonneg_right (mul_nonneg hB hC))
    · by_cases hCoupled : i.2 = none ∧ j.2 = some k ∨ j.2 = none ∧ i.2 = some k
      · simp only [radialSymmetricPrincipalSix, ite_eq_left h, ite_eq_right hs, ite_eq_left hCoupled,
          hOff i.1.2]
        exact ⟨hNC.mul hFC, hJm, hJD⟩
      · simp only [radialSymmetricPrincipalSix, ite_eq_left h, ite_eq_right hs, ite_eq_right hCoupled]
        exact ⟨contDiff_const, fun _ => by simpa only [norm_zero] using hB,
          fun _ => by simpa [partialD] using hD⟩
  · simp only [radialSymmetricPrincipalSix, ite_eq_right h]
    exact ⟨contDiff_const, fun _ => by simpa only [norm_zero] using hB,
      fun _ => by simpa [partialD] using hD⟩

end QG.Scalar.Geometry.Dirichlet
