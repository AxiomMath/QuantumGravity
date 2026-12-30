import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadMenuSpeed
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadMenuIndices
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadLabDerivative
import QG.Scalar.Dynamics.Einstein.Opening.OpeningArc

/-! Laboratory menus for reached signed opening arcs. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- The ceiling of the laboratory scale selects a common menu for both
signed arcs and all reached retained lists. -/
theorem broad_menu_arc {N : ℕ} {c : Constants}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) {δ a : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) :
    ∃ F : ℕ → Set RealFrameAmbient → Set RealFrameAmbient,
      (∀ n H, TotallyBounded H → TotallyBounded (F n H)) ∧
      ∀ {j : ℕ → ℕ} {z : Bool} {L : ℕ → ℝ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp},
        OpeningArc C w δ a j z L x f →
        (∀ᶠ n in atTop, c.mass*r (j n) ≤ 8*L n) →
        ∀ᶠ n in atTop, ∀ H : Set RealFrameAmbient,
          ampLp (weightAmp (labelWeight 2) (dilate (L n) (L n • x n))) ∈ H →
          ∀ t ∈ Icc (-1:ℝ) 1, ampLp (weightAmp (labelWeight 2)
            (dilate (L n) (L n • f n t))) ∈ F ⌈L n⌉₊ H := by
  classical
  choose I hI using fun n : ℕ => broad_menu_indices c w.d (n : ℝ)
  let D (n : ℕ) : ℝ := 1 + (n : ℝ)^2
  have hD (n : ℕ) : 0 < D n := by dsimp only [D]; positivity
  have hMenu (n : ℕ) (H : Set RealFrameAmbient) (hH : TotallyBounded H) :=
    broad_menu_speed C w hδ ha (I n) (hD n) hH
  let F (n : ℕ) (H : Set RealFrameAmbient) : Set RealFrameAmbient :=
    if hH : TotallyBounded H then (hMenu n H hH).choose else univ
  refine ⟨F, ?_, ?_⟩
  · intro n H hH
    simpa only [F, dite_eq_left hH] using (hMenu n H hH).choose_spec.1
  · intro j z L x f hArc hMeeting
    filter_upwards [hArc.motion, hMeeting] with n hMotion hMeet
    obtain ⟨hL, M, T, hRetained, hMotion⟩ := hMotion
    let k := ⌈L n⌉₊
    have hCeil : L n ≤ (k : ℝ) := Nat.le_ceil _
    obtain ⟨hJ, hM, hT⟩ := hI k hL hCeil hMeet hRetained
    let path (t : ℝ) := dilate (L n) (L n • f n t)
    have hValid (t : ℝ) : Amplitude (path t) :=
      dilate_valid (zero_lt_one.trans_le hL) (line_valid (hArc.valid n t) (L n))
    have hLab (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :=
      broad_lab_derivative C w δ a (j n) M T hL (hArc.valid n) (hArc.weighted n) t
        (hMotion t ht).1 ((hMotion t ht).2 2)
    have hWeighted := (hLab 0 (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)).1
    have hPrice : (L n)^(3/4:ℝ) * L n ≤ D k := calc
      _ ≤ L n * L n := by
        have hPower : (L n)^(3/4:ℝ) ≤ L n := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (3/4:ℝ) ≤ 1)
        exact mul_le_mul_of_nonneg_right hPower (zero_le_one.trans hL)
      _ = (L n)^2 := (pow_two _).symm
      _ ≤ (k : ℝ)^2 := pow_le_pow_left₀ (zero_le_one.trans hL) hCeil 2
      _ ≤ D k := le_add_of_nonneg_left zero_le_one
    intro H hStart
    by_cases hH : TotallyBounded H
    · have hPathStart : ampLp (weightAmp (labelWeight 2) (path 0)) ∈ H := by
        simpa only [path, hArc.start] using hStart
      simpa only [F, dite_eq_left hH] using (hMenu k H hH).choose_spec.2 hJ hM hT
        path hValid hWeighted hPathStart
        (fun t ht => ⟨(hLab t ht).2.1.trans hPrice, (hLab t ht).2.2⟩)
    · simp only [F, dite_eq_right hH, mem_univ, implies_true]

end QG.Scalar.Dynamics.Radiation
