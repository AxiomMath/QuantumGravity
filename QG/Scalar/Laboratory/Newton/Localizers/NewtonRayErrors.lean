import QG.Scalar.Laboratory.Newton.Probes.NewtonHitPerturb

/-! Guard errors from a simultaneous finite-count replacement. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_project)
open private outerSubtractionObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem ray_guard_error {H : Hilbert} (P M V : Op H)
    (hP : ∀ z, ‖P z‖ ≤ ‖z‖) (hM : ∀ z, ‖M z‖ ≤ ‖z‖) (hV : ∀ z, ‖V z‖ ≤ ‖z‖)
    {x w : H.E} (hPw : P w = w) (hMw : M w = w) :
    ‖M (V (P x)) - x‖ ≤ 4 * ‖x - w‖ + ‖V x - x‖ := by
  have hFixError (B : Op H) (hB : ∀ z, ‖B z‖ ≤ ‖z‖) (hBw : B w = w) :
      ‖B x - x‖ ≤ 2 * ‖x - w‖ := calc
    _ ≤ ‖B x - B w‖ + ‖w - x‖ := by
      simpa only [hBw] using norm_sub_le_norm_sub_add_norm_sub (B x) (B w) x
    _ ≤ ‖x - w‖ + ‖w - x‖ := by rw [← map_sub]; exact add_le_add (hB _) le_rfl
    _ = _ := by rw [norm_sub_rev w x, two_mul]
  calc
    _ ≤ ‖M (V (P x)) - M (V x)‖ + ‖M (V x) - M x‖ + ‖M x - x‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ (M x) _).trans
        (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ (M (V x)) _) le_rfl)
    _ ≤ ‖P x - x‖ + ‖V x - x‖ + ‖M x - x‖ := by
      rw [← map_sub M, ← map_sub V, ← map_sub M]
      exact add_le_add (add_le_add ((hM _).trans (hV _)) (hM _)) le_rfl
    _ ≤ _ := by linarith only [hFixError P hP hPw, hFixError M hM hMw]

/-- The simultaneous replacement supplies both guard tests. The near-position
estimates are taken on the original input and the original difference row. -/
theorem newton_ray_errors {c : Constants} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert} {C : ℝ}
    (hC : 0 ≤ C) (hidden : Hidden c visible K C) (pos : Position c first near)
    (D : NewtonLocalGroup c) :
    ∀ᶠ L : ℝ in atTop, ∀ d : ℝ, ∀ j ≥ first,
      let n := ⌈L^4⌉₊
      let T := newtonColourVisible c visible stage K d n
      let F := D.row n
      let P := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
      let M := middle c visible stage j
      ∀ x w : completedHilbert.E, finiteCount (base c) n x → finiteCount (base c) n w →
        ‖x - w‖ ≤ 8*(L^8)⁻¹ →
        P w = w → M w = w →
        P (F w) = F w → M (F w) = F w →
        P (T w) = T w → M (T w) = T w →
        let y := (F - T) x
        ‖near j x - x‖ ≤ (L^7)⁻¹ →
        ‖near j y - y‖ ≤ L⁻¹/2 →
        ‖M (near j (P x)) - x‖ ≤ (L^6)⁻¹ ∧
          ‖P (near j (M y)) - y‖ ≤ L⁻¹ := by
  filter_upwards [eventually_ge_atTop (8 : ℝ), eventually_ge_atTop (192*(D.C+C))]
    with L hL hLarge
  intro d j hj n T F P M x w hx hw hClose hPw hMw hPF hMF hPT hMT y hNearX hNearY
  have hL₁ : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 8).trans hL
  have hL₀ := zero_lt_one.trans_le hL₁
  let A := outerSubtractionObservable c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
  have hP (z : completedHilbert.E) : ‖P z‖ ≤ ‖z‖ :=
    (fromSpectral (A.spectral completedSectors)).contract (measurableSet_singleton 1) z
  have hProject := middle_project c visible stage j
  have hMProj : IsStarProjection M := ⟨hProject.2, hProject.1⟩
  have hM (z : completedHilbert.E) : ‖M z‖ ≤ ‖z‖ :=
    (M.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hMProj.norm_le)
  let z := (F - T) w
  have hPz : P z = z := by simp only [z, sub_apply, map_sub, hPF, hPT]
  have hMz : M z = z := by simp only [z, sub_apply, map_sub, hMF, hMT]
  have hRow : ‖y - z‖ ≤ L⁻¹/8 :=
    newton_ray_row_error (stage := stage) hC hidden D hL₁ hLarge d x w hx hw hClose
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ 4*‖x-w‖ + ‖near j x - x‖ := ray_guard_error P M (near j) hP hM (pos.contract j hj) hPw hMw
      _ ≤ 32*(L^8)⁻¹ + (L^7)⁻¹ := by linarith only [hClose, hNearX]
      _ = (32+L)*(L^8)⁻¹ := by field_simp
      _ ≤ L^2*(L^8)⁻¹ := mul_le_mul_of_nonneg_right
        (by nlinarith only [hL, sq_nonneg (L-8)]) (by positivity)
      _ = (L^6)⁻¹ := by field_simp
  · calc
      _ ≤ 4*‖y-z‖ + ‖near j y - y‖ := ray_guard_error M P (near j) hM hP (pos.contract j hj) hMz hPz
      _ ≤ L⁻¹ := by linarith only [hRow, hNearY]

end QG.Scalar.Laboratory
