import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadMenuSpeed
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuIndices
import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabDerivative
import QG.Scalar.Dynamics.Einstein.Transport.OrbitArc

/-! Laboratory menus for bounded signed opening arcs. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- The scale ceiling selects a common menu for both signed arcs and all retained lists. -/
theorem orbit_menu_arc {N : ℕ} {c : Constants}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) {δ a : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) :
    ∃ F : ℕ → Set RealFrameAmbient → Set RealFrameAmbient,
      (∀ n H, TotallyBounded H → TotallyBounded (F n H)) ∧
      ∀ {j : ℕ → ℕ} {z : Bool} {L : ℕ → ℝ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp},
        Tendsto L atTop atTop → OrbitArc C w δ a j z L x f →
        ∀ᶠ n in atTop, ∀ H : Set RealFrameAmbient,
          ampLp (weightAmp (labelWeight 2) (dilate (L n) (L n • x n))) ∈ H →
          ∀ t ∈ Icc (-1:ℝ) 1, ampLp (weightAmp (labelWeight 2)
            (dilate (L n) (L n • f n t))) ∈ F ⌈L n⌉₊ H := by
  classical
  choose I hI using fun n : ℕ => orbit_menu_indices w.d (n : ℝ)
  let D (n : ℕ) : ℝ := 1 + (n : ℝ)^3
  have hD (n : ℕ) : 0 < D n := by dsimp only [D]; positivity
  have hMenu (n : ℕ) (H : Set RealFrameAmbient) (hH : TotallyBounded H) :=
    broad_menu_speed C w hδ ha (I n) (hD n) hH
  let F (n : ℕ) (H : Set RealFrameAmbient) : Set RealFrameAmbient :=
    if hH : TotallyBounded H then (hMenu n H hH).choose else univ
  refine ⟨F, ?_, ?_⟩
  · intro n H hH
    simpa only [F, dite_eq_left hH] using (hMenu n H hH).choose_spec.1
  · intro j z L x f hScale hArc
    obtain ⟨R, _, hArcMotion⟩ := hArc.motion
    filter_upwards [hArcMotion, hScale.eventually_ge_atTop R] with n hMotion hR
    obtain ⟨hL, M, T, hRetained, hMotion⟩ := hMotion
    let k := ⌈L n⌉₊
    have hCeil : L n ≤ (k : ℝ) := Nat.le_ceil _
    obtain ⟨hJ, hM, hT⟩ := (hI k).2 hL hCeil hRetained
    let i := if M.Nonempty then j n else 0
    have hIndex : i ∈ I k := by
      dsimp only [i]
      split
      next h => exact hJ h
      next _ => exact (hI k).1
    let path (t : ℝ) := dilate (L n) (L n • f n t)
    have hValid (t : ℝ) : Amplitude (path t) :=
      dilate_valid (zero_lt_one.trans_le hL) (line_valid (hArc.valid n t) (L n))
    have hLab (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :=
      orbit_lab_derivative C w δ a (j n) M T hL (hArc.valid n) (hArc.weighted n) t
        (hMotion t ht).1 ((hMotion t ht).2 2)
    have hWeighted := (hLab 0 (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)).1
    have hSpeed (t : ℝ) : openingSpeed C w δ a (j n) M T (L := 1) le_rfl (hValid t) =
        openingSpeed C w δ a i M T (L := 1) le_rfl (hValid t) := by
      by_cases hNear : M.Nonempty
      · rw [show i = j n by simp only [i, ite_eq_left hNear]]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hNear]
        simp only [openingSpeed, Finset.sum_empty, zero_add]
    have hPower : (L n)^(3/4:ℝ) ≤ L n := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (3/4:ℝ) ≤ 1)
    have hPrice : (L n)^(3/4:ℝ) * (L n * R) ≤ D k := calc
      _ ≤ (L n)^(3/4:ℝ) * (L n * L n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (zero_le_one.trans hL))
          (Real.rpow_nonneg (zero_le_one.trans hL) _)
      _ ≤ L n * (L n * L n) := mul_le_mul_of_nonneg_right hPower (by positivity)
      _ = (L n)^3 := by ring
      _ ≤ (k : ℝ)^3 := pow_le_pow_left₀ (zero_le_one.trans hL) hCeil 3
      _ ≤ D k := le_add_of_nonneg_left zero_le_one
    intro H hStart
    by_cases hH : TotallyBounded H
    · have hPathStart : ampLp (weightAmp (labelWeight 2) (path 0)) ∈ H := by
        simpa only [path, hArc.start] using hStart
      simpa only [F, dite_eq_left hH] using (hMenu k H hH).choose_spec.2 hIndex hM hT
        path hValid hWeighted hPathStart (fun t ht =>
          ⟨(hLab t ht).2.1.trans hPrice, (hSpeed t) ▸ (hLab t ht).2.2⟩)
    · simp only [F, dite_eq_right hH, mem_univ, implies_true]

end QG.Scalar.Dynamics.Einstein
