import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingTailMoments
import QG.Scalar.Geometry.Flow.WordNorm

/-! The energy of the intermediate coherent displacements on a
bounded-count pulse. All moments here are laboratory energy moments. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private softLabel_unscaled softLabel_size from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private amp_real_smul from QG.Scalar.Fields.Operators.Continuity
open private normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private outgoing_scaling_absorbs_moment from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingTailMoments

variable {c : Constants} {x : Realized c} {L : ℝ} {M : ℕ → ℝ} {y : Amp}

/-- On each colour of a bounded-count pulse, use the unscaled energy
coordinate y. The laboratory displacement is D(dilate L (L • toAmp c y)). -/
structure PulseCentre (c : Constants) (L : ℝ) (M : ℕ → ℝ) (y : Amp) : Prop where
  smooth : SmoothEnergy y
  amplitude : Amplitude (toAmp c y)
  small : ∀ m, L * xNorm m y ^ 2 ≤ M m

theorem PulseCentre.weight (hy : PulseCentre c L M y) (hL : 1 ≤ L) (m : ℕ) :
    Amplitude (weightAmp (softConcentrationWeight c m) (toAmp c y)) ∧
      normAmp (weightAmp (softConcentrationWeight c m) (toAmp c y)) ≤
        2^m * Real.sqrt (M m) := by
  obtain ⟨hw,hn⟩ := softLabel_unscaled c hy.smooth m
  exact ⟨hw, hn.trans (mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le ((le_mul_of_one_le_left (sq_nonneg _) hL).trans (hy.small m)))
    (by positivity))⟩

private theorem pulseCentre_radius (c : Constants) (M : ℕ → ℝ) (m : ℕ) :
    ∃ K ≥ (1:ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {y}, PulseCentre c L M y →
      let g := L • toAmp c y
      Amplitude g ∧ 1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re ≤ K*L ∧
        Amplitude (weightAmp (softConcentrationWeight c m) g) ∧
        normAmp (weightAmp (softConcentrationWeight c m) g) ≤ Real.sqrt (K*L) := by
  let K := 1 + |M 0| + ((2:ℝ)^m)^2 * |M m|
  have hK : 1 ≤ K := by
    dsimp only [K]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨K,hK,?_⟩
  intro L hL y hy g
  have hL₀ := zero_le_one.trans hL
  obtain ⟨hw,hn⟩ := softLabel_unscaled c hy.smooth m
  have hCent : 1 + L^2 * normAmp y^2 ≤ K*L := by
    have hz := hy.small 0
    rw [Geometry.Dirichlet.xNorm_zero_eq_normAmp] at hz
    calc
      _ ≤ L + L*(L*normAmp y^2) := by rw [pow_two L, mul_assoc]; gcongr
      _ ≤ L + L*|M 0| := by gcongr; exact hz.trans (le_abs_self _)
      _ = (1+|M 0|)*L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hL₀
  refine ⟨line_valid hy.amplitude L, (softLabel_size c hy.smooth hL₀).le.trans hCent, ?_⟩
  dsimp only [g]
  rw [weightAmp_real_smul]
  refine ⟨line_valid hw L, ?_⟩
  rw [amp_real_smul, normAmp_smul_eq hw, Complex.norm_real, Real.norm_of_nonneg hL₀]
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ (L * (2^m * xNorm m y))^2 := by
      gcongr
      exact mul_nonneg hL₀ (Real.sqrt_nonneg _)
    _ = (((2:ℝ)^m)^2 * (L * xNorm m y^2))*L := by ring
    _ ≤ (((2:ℝ)^m)^2 * |M m|)*L :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((hy.small m).trans (le_abs_self _)) (by positivity)) hL₀
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hL₀

/-- At every prescribed laboratory order the same graph on the
undisplaced comoving column at radius L suffices. -/
theorem pulseCentre_lab (S : Sectors x.H) (M : ℕ → ℝ) (N : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {y}, PulseCentre c L M y →
      ∀ {v : x.H.E} {B : ℝ}, ‖v‖ ≤ B →
        (S.fock c.hbar).energy.graphBound N v (B*L^N) →
        (S.fock c.hbar).energy.graphBound N
          (S.scaling L (S.displacement (L • toAmp c y) v)) (C*B) := by
  obtain ⟨K,hK,hLabel⟩ := pulseCentre_radius c M (N+2)
  obtain ⟨A,hA,hMove⟩ := softBall_displacement (c := c) S N
  refine ⟨2^N * (1+A*K^N), one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (le_add_of_nonneg_right (by positivity)), ?_⟩
  intro L hL y hy v B hv hTop
  obtain ⟨hg,hd,hw,hwN⟩ := hLabel hL hy
  have hB := (norm_nonneg _).trans hv
  have hBig := le_mul_of_one_le_left (zero_le_one.trans hL) hK
  obtain ⟨z,hz,hzN⟩ := hTop
  obtain ⟨p,hp,hpN⟩ := (hMove (hL.trans hBig) hg hd hw hwN hv
    ⟨z,hz,hzN.trans (by gcongr)⟩).1
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨u,hu,huN⟩ := outgoing_scaling_absorbs_moment (c := c) S hL₀ N hp
  refine ⟨u,hu,huN.trans ?_⟩
  rw [LinearIsometryEquiv.norm_map, Real.rpow_natCast, Real.rpow_natCast]
  calc
    _ ≤ (2:ℝ)^N * (B + L⁻¹^N * (A*B*(K*L)^N)) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_left_comm (L⁻¹^N), mul_left_comm (L⁻¹^N), ← mul_pow,
        inv_mul_cancel₀ hL₀.ne', one_pow]
      ring

end QG.Scalar.Dynamics.Radiation
