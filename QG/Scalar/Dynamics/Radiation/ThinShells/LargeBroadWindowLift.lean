import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadLift
import QG.Scalar.Scattering.Collision.Generators.CoreDense

/-! Lifting the broad laboratory-window comparison to the full input columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open Scattering.RadialRegistration (base)
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense
open private toAmp_zero from QG.Scalar.Fields.Operators.Restart

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- A common comparison operator on the laboratory energy window controls
the strong limit on the full columns, uniformly in the window operators. -/
theorem BroadInputs.window_lift {c : Constants} {L R D : ℕ → ℝ}
    {v : ℕ → completedHilbert.E} {a : ℕ → Amp} (hL : Tendsto L atTop atTop)
    (ha : BroadCentre c L a) (h : BroadInputs (base c) L R D v) :
    ∀ᶠ n in atTop,
      let B := L n^(201/200 : ℝ)
      let u : completedHilbert.E := pulseLabFrame (base c) completedSectors (L n) (a n) (v n)
      let M (k : ℕ) : Op completedHilbert := (base c).F.number.P (Iic (k : ℝ))
      ∀ (T : ℕ → Op completedHilbert) (W : Op completedHilbert),
        ‖W‖ ≤ L n^102 →
        (∀ k w, boundedEnergy (base c) B w → T k w = W (M k w)) →
        (∀ A ≥ B, ∀ w, boundedEnergy (base c) A w →
          (∀ k, ‖T k w‖ ≤ A^102 * ‖w‖) ∧ ∃ z, Tendsto (fun k => T k w) atTop (𝓝 z)) →
        ∃ z, Tendsto (fun k => T k u) atTop (𝓝 z) ∧ ‖z - W u‖ ≤ L n^(-10 : ℝ) * D n := by
  have hF : (base c).F = completedSectors.fock c.hbar := rfl
  obtain ⟨_, _, hMoment⟩ := h.moment completedSectors hF hL ha 103
  have hClip := h.rapid_clip completedSectors hF hL ha 102 (p := 11) (by norm_num)
  filter_upwards [hL.eventually_ge_atTop 2, h.1, hMoment, hClip] with n hLn hInput hMoment hClip
  intro B u M T W hW hAgree hT
  let E : Spectrum completedHilbert := (base c).F.energy
  obtain ⟨y, hy, _⟩ := hMoment
  have hWindow : ∀ᶠ A : ℝ in atTop, ∀ w, E.P (Iic A) w = w →
      (∀ k, ‖T k w‖ ≤ A^102 * ‖w‖) ∧ ∃ z, Tendsto (fun k => T k w) atTop (𝓝 z) :=
    (eventually_ge_atTop B).mono fun A hAB w hw => hT A hAB w hw
  obtain ⟨z, hz⟩ := broad_strong_of_energy E (k := 102) (m := 103) (by norm_num) T hWindow hy
  let w := E.P (Iic B) u
  have hw : boundedEnergy (base c) B w := by
    change E.P (Iic B) (E.P (Iic B) u) = w
    rw [← mul_apply_eq_comp, ← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hWLimit : Tendsto (fun k => T k w) atTop (𝓝 (W w)) :=
    ((W.continuous.tendsto w).comp (spectrum_Iic_tendsto (base c).F.number w)).congr
      fun k => (hAgree k w hw).symm
  let d := L n^(-11 : ℝ) * D n
  have hTClip (k : ℕ) : ‖T k u - T k w‖ ≤ d :=
    hClip (T k) (fun A hAB w' hw' => (hT A hAB w' hw').1 k)
  have hZClip : ‖z - W w‖ ≤ d := le_of_tendsto' (hz.sub hWLimit).norm hTClip
  have hL₁ : 1 ≤ L n := one_le_two.trans hLn
  have hL₀ : 0 < L n := zero_lt_one.trans_le hL₁
  have hLB : L n ≤ B := by
    rw [← Real.rpow_one (L n)]
    exact Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  have hWClip : ‖W u - W w‖ ≤ d := by
    apply hClip W
    intro A hAB w' _
    exact (W.le_opNorm w').trans (mul_le_mul_of_nonneg_right
      (hW.trans (pow_le_pow_left₀ hL₀.le (hLB.trans hAB) _)) (norm_nonneg _))
  have hd : 0 ≤ d := mul_nonneg (Real.rpow_nonneg hL₀.le _) ((norm_nonneg _).trans hInput.2.2)
  refine ⟨z, hz, ?_⟩
  calc
    ‖z - W u‖ = ‖(z - W w) + (W w - W u)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖z - W w‖ + ‖W w - W u‖ := norm_add_le _ _
    _ ≤ d + d := add_le_add hZClip (by rw [norm_sub_rev]; exact hWClip)
    _ = 2 * d := (two_mul d).symm
    _ ≤ L n * d := mul_le_mul_of_nonneg_right hLn hd
    _ = L n^(-10 : ℝ) * D n := by
      dsimp only [d]
      rw [← mul_assoc]
      nth_rw 1 [← Real.rpow_one (L n)]
      rw [← Real.rpow_add hL₀]
      norm_num

theorem broad_centre_zero (c : Constants) (L : ℕ → ℝ) :
    BroadCentre c L (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ => le_rfl, fun ε hε => Eventually.of_forall fun n => ?_⟩
  refine ⟨0, Geometry.x_zero, fun m => ?_, ?_, ?_, ?_⟩
  · rw [Geometry.xNorm_zero]
  · rw [toAmp_zero]
    exact zero_amplitude
  · rw [Geometry.xNorm_zero]
    exact hε.le
  · rw [toAmp_zero, smul_zero]

end QG.Scalar.Dynamics.Radiation
