import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadVisibleColumn

/-! Transfer a high-energy phase comparison to the displaced laboratory column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The visible laboratory column lies, up to every inverse power of the
scale, above the energy floor on which the comparison is made. -/
theorem broad_round_estimate {c : Constants} {L R D : ℕ → ℝ} {x : ℕ → Amp}
    {v : ℕ → completedHilbert.E} (hL : Tendsto L atTop atTop)
    (hy : BroadLabels c L (fun n => toEnergy c (x n)))
    (hd : ∀ᶠ n in atTop, L n^(99/100 : ℝ) ≤ L n * xNorm 0 (toEnergy c (x n))^2)
    (h : BroadInputs (base c) L R D v) (U V : ℕ → Unitary completedHilbert completedHilbert)
    (hDiff : ∀ p > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ n, ∀ A > (0 : ℝ), ∀ z,
      (base c).F.energy.P (Ioi A) z = z →
      ‖U n z - V n z‖ ≤ (1+A)^(-p) * (C*|L n|) * ‖z‖) :
    ∀ k > (0 : ℝ), ∀ᶠ n in atTop,
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
      ‖U n u - V n u‖ ≤ L n^(-k) * D n := by
  intro k hk
  obtain ⟨C, hC, hHigh⟩ := hDiff (2*(k+3)) (by positivity)
  have hWidth := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9/100)).comp hL).eventually_ge_atTop 3
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hL.eventually_ge_atTop (C+2),
    hWidth, hd, h.visible_column hL hy (p := k+2) (by positivity)] with n hl hLarge hWidth hd hColumn
  intro u
  obtain ⟨z, hzNear, hzNorm, _, hzSupport⟩ := hColumn
  change ‖u - z‖ ≤ L n^(-(k+2)) * D n at hzNear
  let l := L n
  let A := l^(1/2 : ℝ)
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hA : 0 < A := Real.rpow_pos_of_pos hl₀ _
  have hD : 0 ≤ D n := (norm_nonneg z).trans hzNorm
  have hTriple : 3 * l^(9/10 : ℝ) ≤ l^(99/100 : ℝ) := calc
    _ ≤ l^(9/100 : ℝ) * l^(9/10 : ℝ) := mul_le_mul_of_nonneg_right hWidth (by positivity)
    _ = _ := by rw [← Real.rpow_add hl₀]; norm_num
  have hHalf : A ≤ l^(9/10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hFloor : A < L n * xNorm 0 (toEnergy c (x n))^2 - l^(9/10 : ℝ) := by
    linarith only [hTriple, hHalf, hd, Real.rpow_pos_of_pos hl₀ (9/10 : ℝ)]
  have hzFixed : (base c).F.energy.P (Ioi A) z = z := by
    apply completedSectors.ext
    intro m
    have hEvent := (ShellObservable.charge c.hbar).spectral_event completedSectors
      (Prod.fst ⁻¹' Ioi A) (measurable_fst measurableSet_Ioi) m z
    change ∀ᵐ s ∂volume, completedSectors.wave m ((base c).F.energy.P (Ioi A) z) s =
      if (freeTotal c.hbar s).1 ∈ Ioi A then completedSectors.wave m z s else 0 at hEvent
    filter_upwards [hEvent, hzSupport m] with s hs hSupport
    rw [hs]
    by_cases hZero : completedSectors.wave m z s = 0
    · rw [hZero, ite_self]
    · exact ite_eq_left (hFloor.trans_le (hSupport hZero).1.1)
  have hPrice : (1+A)^(-(2*(k+3))) * (C*|L n|) ≤ C * l^(-(k+2)) := calc
    _ ≤ A^(-(2*(k+3))) * (C*l) := by
      rw [abs_of_pos hl₀]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hA (by linarith) (by linarith)) (by positivity)
    _ = C * (l^(-(k+3)) * l) := by
      rw [show A^(-(2*(k+3))) = l^(-(k+3)) by
        dsimp only [A]
        rw [← Real.rpow_mul hl₀.le, show (1/2 : ℝ) * -(2*(k+3)) = -(k+3) by ring]]
      ring
    _ = _ := by rw [← Real.rpow_add_one hl₀.ne', show -(k+3)+1 = -(k+2) by ring]
  have hNear : ‖U n z - V n z‖ ≤ (C * l^(-(k+2))) * D n :=
    (hHigh n A hA z hzFixed).trans (mul_le_mul hPrice hzNorm (norm_nonneg _) (by positivity))
  calc
    _ ≤ ‖U n u - U n z‖ + (‖U n z - V n z‖ + ‖V n z - V n u‖) :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
    _ ≤ (C+2) * (l^(-(k+2)) * D n) := by
      rw [← map_sub, ← map_sub, (U n).norm_map, (V n).norm_map, norm_sub_rev z u]
      linarith only [hzNear, hNear]
    _ ≤ l^(2 : ℝ) * (l^(-(k+2)) * D n) := mul_le_mul_of_nonneg_right
      (hLarge.trans (Real.self_le_rpow_of_one_le hl (by norm_num))) (by positivity)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add hl₀, show (2 : ℝ) + -(k+2) = -k by ring]

end QG.Scalar.Dynamics.Radiation
