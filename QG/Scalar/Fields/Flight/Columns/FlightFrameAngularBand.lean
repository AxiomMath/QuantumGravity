import QG.Scalar.Fields.Flight.Columns.FlightFrameAngularHigh
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentumWindow

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Metric

def flightFrameAngularBand (a : Space3 → ℂ) (n : ℕ) (k : Space3) : ℂ :=
  flightFrameWindow k * (a (‖k‖⁻¹ • k) / (‖k‖:ℂ)^n)

theorem flight_frame_angular_band {a : Space3 → ℂ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    {n : ℕ} (hn : 1 ≤ n) :
    ContDiff ℝ ∞ (flightFrameAngularBand a n) ∧ HasCompactSupport (flightFrameAngularBand a n) ∧
    (0:Space3) ∉ tsupport (flightFrameAngularBand a n) ∧
    ∃ C ≥ (1:ℝ), ∀ l : ℝ, 2 ≤ l →
      let A := fun k => ((l:ℂ)⁻¹)^(2*n) * flightFrameAngularBand a n ((l^2)⁻¹ • k)
      (∀ k, ‖A k‖ ≤ C*(l⁻¹)^(2*n)) ∧
      (∀ k, ‖flightFrameAngularHigh a n k - A k‖ ≤ C) ∧
      ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ k : Space3, ‖(l^2)⁻¹ • k - p‖ ≤ 1/4 →
        flightFrameAngularHigh a n k = A k := by
  obtain ⟨hW, hWC, hW0, _, _, hWOne⟩ := flight_frame_window
  let raw (k : Space3) := a (‖k‖⁻¹ • k) / (‖k‖ : ℂ) ^ n
  have hDef : flightFrameAngularBand a n = flightFrameWindow * raw := rfl
  have hNe (k : Space3) (hk : k ∈ ({0}ᶜ : Set Space3)) : k ≠ 0 := by
    simpa only [mem_compl_iff, mem_singleton_iff] using hk
  have hNorm : ContDiffOn ℝ ∞ (norm : Space3 → ℝ) {0}ᶜ :=
    fun k hk => (contDiffAt_norm ℝ (hNe k hk)).contDiffWithinAt
  have hDir : ContDiffOn ℝ ∞ (fun k : Space3 => ‖k‖⁻¹ • k) {0}ᶜ :=
    (hNorm.inv fun k hk => norm_ne_zero_iff.mpr (hNe k hk)).smul contDiffOn_id
  have hDirMaps : MapsTo (fun k : Space3 => ‖k‖⁻¹ • k) {0}ᶜ {0}ᶜ := by
    intro k hk
    simp only [mem_compl_iff, mem_singleton_iff]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hNe k hk))) (hNe k hk)
  have hDen : ContDiffOn ℝ ∞ (fun k : Space3 => (‖k‖ : ℂ) ^ n) {0}ᶜ :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hNorm).pow n
  have hRaw : ContDiffOn ℝ ∞ raw {0}ᶜ := by
    have hInvDen := hDen.fun_inv fun k hk =>
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hNe k hk)))
    simpa only [raw, div_eq_mul_inv, Function.comp_apply] using (ha.comp hDir hDirMaps).mul hInvDen
  have hOn : ContDiffOn ℝ ∞ (flightFrameAngularBand a n) {0}ᶜ := by
    rw [hDef]
    exact hW.contDiffOn.mul hRaw
  have hCompact : HasCompactSupport (flightFrameAngularBand a n) := by
    rw [hDef]
    exact hWC.mul_right
  have hZero : (0 : Space3) ∉ tsupport (flightFrameAngularBand a n) :=
    fun hz => hW0 (tsupport_mul_subset_left (f := flightFrameWindow) (g := raw) hz)
  have hSmooth : ContDiff ℝ ∞ (flightFrameAngularBand a n) := by
    apply contDiff_iff_contDiffAt.mpr
    intro k
    by_cases hk : k = 0
    · subst k
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hZero)
    · have hk' : k ∈ ({0}ᶜ : Set Space3) := by
        simpa only [mem_compl_iff, mem_singleton_iff] using hk
      exact (hOn k hk').contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hk')
  have hSphere : sphere (0 : Space3) 1 ⊆ {0}ᶜ := by
    intro k hk
    have hn' := mem_sphere_zero_iff_norm.mp hk
    simpa only [mem_compl_iff, mem_singleton_iff] using
      (norm_ne_zero_iff.mp (hn'.trans_ne one_ne_zero))
  obtain ⟨_, ⟨M, hM0, hM⟩, hHom⟩ :=
    flight_frame_angular_high (ha.continuousOn.mono hSphere) hn (b := 0) le_rfl
  have hHighBound (k : Space3) : ‖flightFrameAngularHigh a n k‖ ≤ M := by
    simpa only [zero_mul, add_zero, one_mul] using hM k
  have hCompactSet : IsCompact (tsupport (flightFrameAngularBand a n)) := hCompact
  obtain ⟨D, hD⟩ := hCompactSet.exists_bound_of_continuousOn hSmooth.continuous.continuousOn
  let B := max 0 D
  have hB0 : 0 ≤ B := le_max_left _ _
  have hBandBound (k : Space3) : ‖flightFrameAngularBand a n k‖ ≤ B := by
    by_cases hk : k ∈ tsupport (flightFrameAngularBand a n)
    · exact (hD k hk).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hk, norm_zero]
      exact hB0
  let C := max 1 (M + B)
  have hBC : B ≤ C := (le_add_of_nonneg_left hM0).trans (le_max_right _ _)
  refine ⟨hSmooth, hCompact, hZero, C, le_max_left _ _, ?_⟩
  intro l hl
  let A (k : Space3) := ((l : ℂ)⁻¹) ^ (2*n) * flightFrameAngularBand a n ((l^2)⁻¹ • k)
  have hl0 : 0 < l := by linarith
  have hInv0 : 0 ≤ l⁻¹ := inv_nonneg.mpr hl0.le
  have hInv1 : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hPow : (l⁻¹) ^ (2*n) ≤ 1 := pow_le_one₀ hInv0 hInv1
  have hBound (k : Space3) : ‖A k‖ ≤ B * (l⁻¹) ^ (2*n) := by
    dsimp only [A]
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hl0.le]
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hBandBound _) (pow_nonneg hInv0 _)
  refine ⟨fun k => (hBound k).trans (mul_le_mul_of_nonneg_right hBC (pow_nonneg hInv0 _)), ?_, ?_⟩
  · intro k
    calc
      ‖flightFrameAngularHigh a n k - A k‖ ≤ ‖flightFrameAngularHigh a n k‖ + ‖A k‖ :=
        norm_sub_le _ _
      _ ≤ M + B := add_le_add (hHighBound k) ((hBound k).trans (mul_le_of_le_one_right hB0 hPow))
      _ ≤ C := le_max_right _ _
  intro p hp hp' k hk
  let v : Space3 := (l^2)⁻¹ • k
  have hvWindow : flightFrameWindow v = 1 := by
    have h := hWOne p hp hp' (v - p) hk
    rwa [show p + (v - p) = v by abel] at h
  have hvNorm : 1/4 ≤ ‖v‖ := by
    have h := norm_sub_norm_le p v
    rw [norm_sub_rev] at h
    linarith only [h, hp, (show ‖v - p‖ ≤ 1/4 from hk)]
  have hlSq : 4 ≤ l^2 := by nlinarith [sq_nonneg (l - 2)]
  have hRad : 1 ≤ l^2 * ‖v‖ := by
    calc
      1 = 4 * (1/4 : ℝ) := by norm_num
      _ ≤ l^2 * ‖v‖ := mul_le_mul hlSq hvNorm (by norm_num) (sq_nonneg l)
  have hKv : l^2 • v = k := by
    change l^2 • ((l^2)⁻¹ • k) = k
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hl0.ne'), one_smul]
  have hHigh := hHom (sq_pos_of_pos hl0) v hRad
  rw [hKv] at hHigh
  change flightFrameAngularHigh a n k = ((l : ℂ)⁻¹) ^ (2*n) * flightFrameAngularBand a n v
  rw [hHigh, flightFrameAngularBand, hvWindow, one_mul, Complex.ofReal_pow, ← inv_pow, ← pow_mul]

end QG.Scalar.Fields
