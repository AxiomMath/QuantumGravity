import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRounding
import QG.Scalar.Scattering.UpperClock.Operators.UpperFitCompletion

/-! The coarse cut compression and its two-sided leakage estimate. -/

noncomputable section
open scoped ComplexOrder

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private projection_norm_le_one from QG.Scalar.Scattering.UpperClock.Operators.UpperFitCompletion

variable {H : Hilbert}

/-- The operator rounded at a coarse boundary before replacing the trial
by its blockwise compression. -/
def coarseTrialCompression (L F P : Op H) : Op H := L + F * P * F

private theorem coarse_projection_nonneg {P : Op H} (hP : CellFrame.IsProjection P) : 0 ≤ P := by
  simpa only [hP.1.star_eq, hP.2] using star_mul_self_nonneg P

private theorem coarse_complement_nonneg {P : Op H} (hP : CellFrame.IsProjection P) :
    0 ≤ 1 - P := by
  have h : star (1-P) * (1-P) = 1-P := by
    rw [star_sub, star_one, hP.1.star_eq]
    calc
      _ = 1 - P - P + P*P := by noncomm_ring
      _ = _ := by rw [hP.2]; abel
  exact h ▸ star_mul_self_nonneg (1-P)

private theorem coarse_compression_nonneg {F P : Op H}
    (hF : CellFrame.IsProjection F) (hP : 0 ≤ P) : 0 ≤ F * P * F := by
  simpa only [← mul_assoc, hF.1.star_eq] using star_left_conjugate_nonneg hP F

private theorem coarse_compression_norm {L F U P : Op H}
    (hL : CellFrame.IsProjection L) (hF : CellFrame.IsProjection F)
    (hU : CellFrame.IsProjection U) (hP : CellFrame.IsProjection P)
    (hpart : L+F+U = 1) :
    ‖coarseTrialCompression L F P‖ ≤ 1 := by
  have hA : 0 ≤ coarseTrialCompression L F P :=
    add_nonneg (coarse_projection_nonneg hL)
      (coarse_compression_nonneg hF (coarse_projection_nonneg hP))
  have hB : 0 ≤ 1 - coarseTrialCompression L F P := by
    rw [← hpart, coarseTrialCompression]
    have he : L + F + U - (L + F * P * F) = U + F * (1-P) * F := by
      calc
        _ = U + F - F*P*F := by abel
        _ = U + (F*F) - F*P*F := by rw [hF.2]
        _ = _ := by noncomm_ring
    rw [he]
    exact add_nonneg (coarse_projection_nonneg hU)
      (coarse_compression_nonneg hF (coarse_complement_nonneg hP))
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ hA).mpr (sub_nonneg.mp hB)

private theorem coarse_compression_error {L F U P : Op H}
    (hL : CellFrame.IsProjection L) (hF : CellFrame.IsProjection F)
    (hU : CellFrame.IsProjection U) (hP : CellFrame.IsProjection P)
    (hpart : L+F+U = 1) (hLF : L*F = 0) {ℓ u : ℝ}
    (hlo : ‖(1-P)*L‖ ≤ ℓ) (hhi : ‖P*U‖ ≤ u) :
    ‖coarseTrialCompression L F P - P‖ ≤ 2*(ℓ+u) := by
  have hℓ : 0 ≤ ℓ := (norm_nonneg _).trans hlo
  have hu : 0 ≤ u := (norm_nonneg _).trans hhi
  have hFn := projection_norm_le_one hF
  have hlo' : ‖L*(1-P)‖ ≤ ℓ := by
    have he : star ((1-P)*L) = L*(1-P) := by
      rw [star_mul, star_sub, star_one, hL.1.star_eq, hP.1.star_eq]
    rw [← he, norm_star]
    exact hlo
  have hhi' : ‖U*P‖ ≤ u := by
    have he : star (P*U) = U*P := by rw [star_mul, hP.1.star_eq, hU.1.star_eq]
    rw [← he, norm_star]
    exact hhi
  have he : coarseTrialCompression L F P - P =
      ((1-P)*L - P*U) + (L*(1-P)*F - U*P*F) := by
    have hmid : P*F = L*P*F + F*P*F + U*P*F := by
      rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, hpart, one_mul]
    have hall : P = P*L + P*F + P*U := by rw [← mul_add, ← mul_add, hpart, mul_one]
    have hLF' : L*(1-P)*F = -(L*P*F) := by
      calc
        _ = L*F - L*P*F := by noncomm_ring
        _ = _ := by rw [hLF, zero_sub]
    unfold coarseTrialCompression
    calc
      _ = L + F*P*F - (P*L + (L*P*F + F*P*F + U*P*F) + P*U) := by
        rw [← hmid, ← hall]
      _ = _ := by rw [hLF']; noncomm_ring
  rw [he]
  calc
    _ ≤ ‖(1-P)*L - P*U‖ + ‖L*(1-P)*F - U*P*F‖ := norm_add_le _ _
    _ ≤ (‖(1-P)*L‖ + ‖P*U‖) + (‖L*(1-P)*F‖ + ‖U*P*F‖) :=
      add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ ≤ (ℓ+u) + (ℓ*1 + u*1) := add_le_add (add_le_add hlo hhi) (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul hlo' hFn (norm_nonneg _) hℓ))
      ((norm_mul_le _ _).trans (mul_le_mul hhi' hFn (norm_nonneg _) hu)))
    _ = _ := by ring

/-- Two small spectral tails suffice to round the exact coarse band into
an orthogonal projection. The bound retains both original tail norms. -/
theorem coarseTrialCut_of_tails {L F U P : Op H}
    (hL : CellFrame.IsProjection L) (hF : CellFrame.IsProjection F)
    (hU : CellFrame.IsProjection U) (hP : CellFrame.IsProjection P)
    (hpart : L+F+U = 1) (hLF : L*F = 0) {ℓ u : ℝ}
    (hlo : ‖(1-P)*L‖ ≤ ℓ) (hhi : ‖P*U‖ ≤ u) (hsmall : ℓ+u < 1/32) :
    let R := roundedTrialCut (coarseTrialCompression L F P)
    CellFrame.IsProjection R ∧ ‖R - P‖ ≤ 14*(ℓ+u) := by
  dsimp only
  let T := coarseTrialCompression L F P
  have hT : IsSelfAdjoint T := by
    change star (L + F*P*F) = L + F*P*F
    rw [star_add, star_mul, star_mul, hL.1.star_eq, hF.1.star_eq, hP.1.star_eq, mul_assoc]
  obtain ⟨hR, hdist⟩ := roundedTrialCut_near_projection T P hT hP
    (coarse_compression_norm hL hF hU hP hpart) (projection_norm_le_one hP)
    (coarse_compression_error hL hF hU hP hpart hLF hlo hhi) (by linarith)
  exact ⟨hR, hdist.trans_eq (by ring)⟩

/-- The rounded cut contains the whole lower free region and vanishes on
the whole upper free region. -/
theorem coarseTrialCut_localization {L F U P : Op H}
    (hL : CellFrame.IsProjection L) (hF : CellFrame.IsProjection F)
    (hP : CellFrame.IsProjection P) (hpart : L+F+U = 1)
    (hLF : L*F = 0) (hLU : L*U = 0) (hFU : F*U = 0) :
    let R := roundedTrialCut (coarseTrialCompression L F P)
    R*L = L ∧ R*U = 0 ∧ R*(L+F) = R ∧ (L+F)*R = R := by
  dsimp only
  let T := coarseTrialCompression L F P
  let R := roundedTrialCut T
  have hFL : F*L = 0 := by
    simpa only [star_mul, hF.1.star_eq, hL.1.star_eq, star_zero] using congrArg star hLF
  have hT : IsSelfAdjoint T := by
    change star (L+F*P*F) = L+F*P*F
    rw [star_add, star_mul, star_mul, hL.1.star_eq, hF.1.star_eq, hP.1.star_eq, mul_assoc]
  have hTL : T*L = L := by
    change (L+F*P*F)*L = L
    rw [ add_mul, hL.2, mul_assoc, hFL, mul_zero, add_zero]
  have hTU : T*U = 0 := by
    change (L+F*P*F)*U = 0
    rw [ add_mul, hLU, mul_assoc, hFU, mul_zero, add_zero]
  obtain ⟨hRL, hRU⟩ := roundedTrialCut_exact_columns T L U hT hTL hTU
  have hRband : R*(L+F) = R := by
    calc
      _ = R*(L+F)+R*U := by rw [hRU, add_zero]
      _ = _ := by rw [← mul_add, hpart, mul_one]
  have hR : IsSelfAdjoint R := by
    change IsSelfAdjoint (cfc _ T)
    exact cfc_predicate _ T
  refine ⟨hRL, hRU, hRband, ?_⟩
  simpa only [star_mul, star_add, hR.star_eq, hL.1.star_eq, hF.1.star_eq] using
    congrArg star hRband

/-- Disjoint transition bands in increasing order give nested rounded
coarse cuts. -/
theorem coarseTrialCut_nested {L₁ F₁ U₁ P₁ L₂ F₂ U₂ P₂ : Op H}
    (hL₁ : CellFrame.IsProjection L₁) (hF₁ : CellFrame.IsProjection F₁)
    (hP₁ : CellFrame.IsProjection P₁) (hpart₁ : L₁+F₁+U₁ = 1)
    (hLF₁ : L₁*F₁ = 0) (hLU₁ : L₁*U₁ = 0) (hFU₁ : F₁*U₁ = 0)
    (hL₂ : CellFrame.IsProjection L₂) (hF₂ : CellFrame.IsProjection F₂)
    (hP₂ : CellFrame.IsProjection P₂) (hpart₂ : L₂+F₂+U₂ = 1)
    (hLF₂ : L₂*F₂ = 0) (hLU₂ : L₂*U₂ = 0) (hFU₂ : F₂*U₂ = 0)
    (hnest : L₂*(L₁+F₁) = L₁+F₁) :
    roundedTrialCut (coarseTrialCompression L₂ F₂ P₂) *
      roundedTrialCut (coarseTrialCompression L₁ F₁ P₁) =
      roundedTrialCut (coarseTrialCompression L₁ F₁ P₁) := by
  let R₁ := roundedTrialCut (coarseTrialCompression L₁ F₁ P₁)
  let R₂ := roundedTrialCut (coarseTrialCompression L₂ F₂ P₂)
  have h₁ : (L₁+F₁)*R₁ = R₁ :=
    (coarseTrialCut_localization hL₁ hF₁ hP₁ hpart₁ hLF₁ hLU₁ hFU₁).2.2.2
  have h₂ : R₂*L₂ = L₂ :=
    (coarseTrialCut_localization hL₂ hF₂ hP₂ hpart₂ hLF₂ hLU₂ hFU₂).1
  have hLR : L₂*R₁ = R₁ := by
    calc
      _ = L₂*((L₁+F₁)*R₁) := by rw [h₁]
      _ = _ := by rw [← mul_assoc, hnest, h₁]
  change R₂*R₁ = R₁
  calc
    _ = R₂*(L₂*R₁) := by rw [hLR]
    _ = _ := by rw [← mul_assoc, h₂, hLR]

end QG.Scalar.Scattering
