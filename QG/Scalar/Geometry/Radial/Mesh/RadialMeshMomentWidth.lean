import QG.Scalar.Geometry.Radial.Mesh.RadialMeshFrequencyTails
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshMovingWidth

/-! Assemble the native log-angular projection and edge estimates on the
same active dyads as the moving scalar tube. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.BH
open QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule active r units)
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
variable {s : Schedule} {j : ℕ}

/-- The local Parseval data for the scalar component of the actual stage matrix. The cutoff
is the common log-frequency and angular order. -/
structure ScalarLogAngularMesh (S : Stage s j) (z : Amp) (order : ℕ) where
  windowCount : ℕ
  Mode : Type
  window : Fin windowCount → Space3 → ℝ
  reconstruction : Fin windowCount → Space3 → ℂ
  frequency : Mode → ℤ
  degree : Mode → ℕ
  coefficient : Fin windowCount → Mode → ℂ
  measurableWindow : ∀ i, Measurable (window i)
  contraction : ∀ k, ∑ i, window i k ^ 2 ≤ 1
  plateau : ∀ k, (r j ^ s.m j)⁻¹ ≤ ‖k‖ → ‖k‖ ≤ s.band j →
    ∑ i, window i k ^ 2 = 1
  reconstruct : (fun k => S.project z k sc) =ᵐ[volume]
    fun k => ∑ i, window i k • reconstruction i k
  localLp : ∀ i, MemLp (fun k => window i k • z k sc - reconstruction i k) 2 volume
  parseval : ∀ i, lpNorm (fun k => window i k • z k sc - reconstruction i k) 2 volume ^ 2 =
    ∑' l, if ⌈s.band j ^ (32 : ℕ)⌉₊ < logAngularOrder frequency degree l then
      ‖coefficient i l‖ ^ 2 else 0
  summableMoment : ∀ i, Summable (fun l =>
    (logAngularOrder frequency degree l : ℝ) ^ (2 * order) * ‖coefficient i l‖ ^ 2)

namespace ScalarLogAngularMesh

variable {S : Stage s j} {z : Amp} {order : ℕ}

def momentNorm (M : ScalarLogAngularMesh S z order) : ℝ :=
  Real.sqrt (∑ i, ∑' l, (logAngularOrder M.frequency M.degree l : ℝ) ^ (2 * order) *
    ‖M.coefficient i l‖ ^ 2)

theorem error_le (M : ScalarLogAngularMesh S z order) (hz : Amplitude z)
    (hb : 0 < s.band j) :
    lpNorm (fun k => S.project z k sc - z k sc) 2 volume ≤
      lpNorm ({k : Space3 | ‖k‖ < (r j ^ s.m j)⁻¹}.indicator (fun k => z k sc)) 2 volume +
      lpNorm ({k : Space3 | s.band j < ‖k‖}.indicator (fun k => z k sc)) 2 volume +
      M.momentNorm / s.band j ^ (32 * order) := by
  obtain ⟨hTail, hEdges⟩ := scalar_squared_window_omission_le_tails M.window
    (fun k => z k sc) (r j ^ s.m j)⁻¹ (s.band j) M.measurableWindow (hz.1 sc)
    M.contraction M.plateau
  exact (stage_project_scalar_logAngular_error S z M.window M.reconstruction M.frequency
    M.degree M.coefficient ⌈s.band j ^ (32 : ℕ)⌉₊ order
    M.contraction M.reconstruct M.localLp hTail M.parseval M.summableMoment).trans
    (add_le_add hEdges (logAngular_resolution_error hb (Real.sqrt_nonneg _) order))

end ScalarLogAngularMesh

/-- The common schedule absorbs the manuscript's logarithmic infrared
edge estimate into any fixed inverse bandwidth power. -/
theorem radial_mesh_infrared_rate (s : Schedule) (p : ℕ) :
    ∀ᶠ j in atTop, (1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j ≤
      2 / s.band j ^ p := by
  have hBand := s.slow s.band (by simp)
  have hOrder := s.slow (fun j => (s.m j : ℝ)) (by simp)
  have ht := hBand.2.1 (1 / (2 * (p + 1)) : ℝ) (by positivity)
  have hs := hOrder.2.1 (1/2) (by norm_num)
  filter_upwards [ht, hs, hOrder.1.eventually_ge_atTop 1] with j hj hm hm₁
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hr₀ : 0 < r j := zero_lt_one.trans_le hr
  have hb := hBand.2.2 j
  have hb₁ : 1 ≤ s.band j := by linarith [s.aperture j, Real.log_nonneg hr]
  have hroot : 1 ≤ Real.sqrt (r j) := by
    simpa using Real.sqrt_le_sqrt hr
  have hOrder₁ : 1 ≤ s.m j := by exact_mod_cast hm₁
  have hOrder₂ : (s.m j : ℝ) ≤ Real.sqrt (r j) := by
    simpa only [zero_add, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (s.m j)),
      Real.sqrt_eq_rpow] using hm
  have hpow : s.band j ^ (p + 1) ≤ Real.sqrt (r j) := by
    rw [zero_add, abs_of_pos hb] at hj
    refine (pow_le_pow_left₀ hb.le hj (p + 1)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr₀.le, Real.sqrt_eq_rpow]
    congr 1
    push_cast
    field_simp
  have hnum : 1 + (s.m j : ℝ) * Real.log (r j) ≤ 2 * (s.band j * Real.sqrt (r j)) := by
    have ht₁ : 1 ≤ s.band j * Real.sqrt (r j) := one_le_mul_of_one_le_of_one_le hb₁ hroot
    have ht₂ : (s.m j : ℝ) * Real.log (r j) ≤ s.band j * Real.sqrt (r j) := by
      rw [mul_comm (s.band j)]
      exact mul_le_mul hOrder₂ (by linarith [s.aperture j]) (Real.log_nonneg hr) (by positivity)
    linarith
  have hden : r j ≤ r j ^ s.m j := by
    simpa using pow_le_pow_right₀ hr hOrder₁
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    (1 + (s.m j : ℝ) * Real.log (r j)) * s.band j ^ p ≤
        (2 * (s.band j * Real.sqrt (r j))) * s.band j ^ p :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = 2 * (s.band j ^ (p + 1) * Real.sqrt (r j)) := by rw [pow_succ]; ring
    _ ≤ 2 * (Real.sqrt (r j) * Real.sqrt (r j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) (by norm_num)
    _ = 2 * r j := by rw [← _root_.sq, Real.sq_sqrt hr₀.le]
    _ ≤ 2 * r j ^ s.m j := by linarith

/-- A polynomial bound on the square root of the summed local spectral
moments gives the half-width estimate on every sufficiently late active
native window. The infrared premise is the source's far-wedge bound. -/
theorem continuation_active_native_moment_moving_halfWidth (A : Continuation g J) (t : ℝ)
    (S : ∀ j, Stage s j) (radius width : ℕ → ℝ → ℝ)
    {c C₀ C₁ : ℝ} (hc : 0 < c) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    {p q order growth : ℕ} (hpq : q < p) (hPower : p + growth ≤ 32 * order)
    (hWidth : ∀ᶠ j in atTop, ∀ R, active R j → c / s.band j ^ q ≤ width j R)
    (hInfrared : ∀ᶠ j in atTop, ∀ R, active R j →
      ∀ a ∈ closedBall (0 : Space3) (radius j R),
        lpNorm ({k : Space3 | ‖k‖ < (r j ^ s.m j)⁻¹}.indicator
          (fun k => DS.translate a (native R j (A.y t)) k sc)) 2 volume ≤
          C₀ * ((1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j))
    (hMoments : ∀ᶠ j in atTop, ∀ R, active R j →
      ∀ a ∈ closedBall (0 : Space3) (radius j R),
        ∃ M : ScalarLogAngularMesh (S j) (DS.translate a (native R j (A.y t))) order,
          M.momentNorm ≤ C₁ * s.band j ^ growth) :
    ∀ᶠ R in atTop, ∀ j, active R j → ∀ a ∈ closedBall (0 : Space3) (radius j R),
      lpNorm (fun k => (S j).project (DS.translate a (native R j (A.y t))) k sc -
        DS.translate a (native R j (A.y t)) k sc) 2 volume ≤ width j R / 2 := by
  let C₂ := (2 * 4 ^ p * xNorm p (A.y t)) / Real.sqrt units.hbar
  refine continuation_active_native_mesh_moving_halfWidth A t S radius width
    (C := 2 * C₀ + C₂ + C₁) hc hpq hWidth ?_
  filter_upwards [radial_mesh_infrared_rate s p, (s.slow s.band (by simp)).1.eventually_ge_atTop 1,
    hInfrared, hMoments] with j hir hb hlow hlocal R hR a ha
  let z := DS.translate a (native R j (A.y t))
  obtain ⟨M, hM⟩ := hlocal R hR a ha
  have hb₀ : 0 < s.band j := zero_lt_one.trans_le hb
  have hz : Amplitude z :=
    amplitude_translated (continuation_active_native_fourier A t R j hR).1 a
  have hLow := (hlow R hR a ha).trans (mul_le_mul_of_nonneg_left hir hC₀)
  have hHigh := continuation_active_native_high_tail_le A t R j hR hb p a
  have hMoment : M.momentNorm / s.band j ^ (32 * order) ≤ C₁ / s.band j ^ p := by
    calc
      _ ≤ C₁ * s.band j ^ growth / s.band j ^ (32 * order) :=
        div_le_div_of_nonneg_right hM (by positivity)
      _ ≤ C₁ * s.band j ^ growth / s.band j ^ (p + growth) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hb hPower)
      _ = _ := by rw [pow_add]; field_simp
  refine (M.error_le hz hb₀).trans ?_
  calc
    _ ≤ C₀ * (2 / s.band j ^ p) +
        (2 * 4 ^ p * xNorm p (A.y t)) / (Real.sqrt units.hbar * s.band j ^ p) +
          C₁ / s.band j ^ p := add_le_add (add_le_add hLow hHigh) hMoment
    _ = (2 * C₀ + C₂ + C₁) / s.band j ^ p := by
      dsimp only [C₂]
      rw [← mul_div_assoc, mul_comm C₀ 2, ← div_div, ← add_div, ← add_div]

end QG.Scalar.Geometry
