import QG.Scalar.Fields.Newton.Profiles.NewtonColourCountPrice

/-! The applied price of a single projected shell at its input count cap. -/

noncomputable section

open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering
open Scattering.RadialRegistration (base)
open private newton_colour_count_bessel from QG.Scalar.Fields.Newton.Profiles.NewtonColourCountPrice

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- On count at most `m`, the projected shell at cap `m` has an applied
norm bound uniform in the cutoff and the bounded colour mask. -/
theorem tiny_count_shell {N : ℕ} (C : WickVertexCubeFamily N) (c : Constants)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) (w : SplittingWindows N c) :
    ∃ K ≥ (0 : ℝ), ∀ (n : ℕ) {D : ℝ}, 0 ≤ D →
      ∀ (m : ℕ) (F : ℕ → ℝ), (∀ a, |F a| ≤ 1) → ∀ U : Op completedHilbert,
      let r := (2 : ℝ)^(w.d+n)
      let ℓ := wickVertexDyadicStageLength (w.J n)
      (∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ r ℓ
        (w.I n) completedSectors m F D u v) →
      ∀ (v : completedHilbert.E), finiteCount (Scattering.RadialRegistration.base c) m v →
        ‖wickVertexDyadic_projectedShell completedSectors c.hbar
          (w.C₁/r) (w.C₂/r^2) (U+U.adjoint) v‖ ≤
          (ℓ^121 / r) * (K * ((m : ℝ)+1)^2 * ‖v‖) := by
  obtain ⟨K, hK, hForm⟩ := wickVertexDyadic_projectedWindow_annularBound C c R hρ hρ₀ hρ₁
  refine ⟨288 * K, by positivity, ?_⟩
  intro n D hD m F hF U r ℓ hU v hv
  let length (j : ℕ) := wickVertexDyadicStageLength (w.J j)
  have hLength (j : ℕ) : 1 ≤ length j :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage j).1 (w.stage j).2).1
  have hLengthPos (j : ℕ) : 0 < length j := zero_lt_one.trans_le (hLength j)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hℓ : 0 < ℓ := hLengthPos n
  let T := wickVertexDyadic_projectedShell completedSectors c.hbar
    (w.C₁/r) (w.C₂/r^2) (U+U.adjoint)
  let B := wickVertexDyadic_clippedCountWeight completedSectors c.hbar r ℓ D
  let Y (u : completedHilbert.E) := (Real.sqrt ℓ)⁻¹ * ‖B u‖
  have hTv : finiteCount (base c) (m+1) (T v) := by
    apply (field_count_iff (x := base c) (n := m+1) completedSectors rfl).mp
    exact datedColour_count C c R ρ r ℓ (w.I n) completedSectors m F D
      (w.C₁/r) (w.C₂/r^2) U hU
      ((field_count_iff (x := base c) (n := m) completedSectors rfl).mpr hv)
  have hY {j : ℕ} (u : completedHilbert.E) (hu : finiteCount (base c) j u) (hj : j ≤ m+1) :
      Y u ≤ Real.sqrt (288 * ((m : ℝ)+1)) * ‖u‖ := by
    have hBessel : Y u ^ 2 ≤ 288 * (j : ℝ) * ‖u‖^2 := by
      simpa only [Finset.sum_singleton, Y, B, r, ℓ, length] using
        newton_colour_count_bessel c w.d length hLengthPos {n} hD u hu
    have hj' : (j : ℝ) ≤ (m : ℝ)+1 := by exact_mod_cast hj
    have hSq : Y u ^ 2 ≤ 288 * ((m : ℝ)+1) * ‖u‖^2 := hBessel.trans (by gcongr)
    have hY₀ : 0 ≤ Y u := by dsimp only [Y]; positivity
    have h := Real.sqrt_le_sqrt hSq
    rwa [Real.sqrt_sq hY₀, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at h
  have hEntry : ‖⟪T v, T v⟫_ℂ‖ ≤ K * ℓ^120 * r⁻¹ * Real.sqrt ((m : ℝ)+1) *
      (‖B (T v)‖ * ‖B v‖) := by
    dsimp only [B]
    rw [wickVertexDyadic_clippedCountWeight_norm completedSectors c.quantum hr hℓ,
      wickVertexDyadic_clippedCountWeight_norm completedSectors c.quantum hr hℓ]
    exact hForm hr (hLength n) (w.I n) (w.meets n) completedSectors hD m F hF U hU
      (w.C₁/r) (w.C₂/r^2) (T v) v
  have hScale : ‖B (T v)‖ * ‖B v‖ = ℓ * (Y (T v) * Y v) := by
    rw [← Real.sq_sqrt hℓ.le]
    dsimp only [Y]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hℓ)]
  have hSqrt : Real.sqrt ((m : ℝ)+1) ≤ (m : ℝ)+1 :=
    Real.sqrt_le_self_iff.mpr (.inr (le_add_of_nonneg_left (Nat.cast_nonneg m)))
  change ‖T v‖ ≤ _
  by_cases hZero : T v = 0
  · rw [hZero, norm_zero]
    positivity
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hZero)).mp
  calc
    ‖T v‖ * ‖T v‖ = ‖⟪T v, T v⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two]
    _ ≤ K * ℓ^120 * r⁻¹ * Real.sqrt ((m : ℝ)+1) * (ℓ * (Y (T v) * Y v)) :=
      hScale ▸ hEntry
    _ ≤ K * ℓ^120 * r⁻¹ * ((m : ℝ)+1) *
        (ℓ * ((Real.sqrt (288 * ((m : ℝ)+1)) * ‖T v‖) *
          (Real.sqrt (288 * ((m : ℝ)+1)) * ‖v‖))) := by
      have hOut := hY _ hTv le_rfl
      have hIn := hY _ hv (Nat.le_succ m)
      have hY₀ (u : completedHilbert.E) : 0 ≤ Y u := by dsimp only [Y]; positivity
      gcongr
    _ = (ℓ^121 / r) * ((288 * K) * ((m : ℝ)+1)^2 * ‖v‖) * ‖T v‖ := by
      rw [show (Real.sqrt (288 * ((m : ℝ)+1)) * ‖T v‖) *
        (Real.sqrt (288 * ((m : ℝ)+1)) * ‖v‖) =
          (Real.sqrt (288 * ((m : ℝ)+1)))^2 * (‖T v‖ * ‖v‖) by ring,
        Real.sq_sqrt (by positivity), div_eq_mul_inv, show (121 : ℕ) = 120+1 by norm_num, pow_succ]
      ring

end QG.Scalar.Dynamics.Einstein
