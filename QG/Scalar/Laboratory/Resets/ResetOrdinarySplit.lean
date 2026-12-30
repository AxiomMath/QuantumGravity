import QG.Scalar.Laboratory.Resets.ResetOrdinaryPlane
import QG.Scalar.Laboratory.Paths.PathCoordinateJoin
import QG.Scalar.Laboratory.Paths.PathFactor

/-! Membership of a Gaussian vacuum in the actual oscillator ground
multiplicity, with no restriction on the rest of the field. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Fields Approximation

open private packet packet_int factor from QG.Scalar.Fields.Operators.PlaneVacuum

private theorem resetVolume (n : ℕ) :
    (∫ a : PhaseSpace n, (weightG 1 a : ℂ) * weightG 1 a) = gVolume 1 n := by
  have h := twisted_integral (n := n) one_pos 0 0
  simpa [twisted, weightG, phase] using h

private theorem resetVolume_pos (n : ℕ) : 0 < (gVolume 1 n).re := by
  rw [← resetVolume]
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  have hi : Integrable (fun a : PhaseSpace n => weightG 1 a * weightG 1 a) := by
    refine (weightG_int (n := n) one_pos).mono'
      (((weightG_continuous 1).mul (weightG_continuous 1)).aestronglyMeasurable) ?_
    filter_upwards with a
    rw [Real.norm_of_nonneg (mul_nonneg (weightG_pos ..).le (weightG_pos ..).le)]
    exact mul_le_of_le_one_right (weightG_pos ..).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (temp_pos one_pos).le)
        (sq_nonneg _)))
  exact integral_pos_of_integrable_nonneg_nonzero
    ((weightG_continuous 1).mul (weightG_continuous 1)) hi
    (fun a => mul_nonneg (weightG_pos ..).le (weightG_pos ..).le)
    (x := (0 : PhaseSpace n)) (mul_ne_zero (weightG_pos ..).ne' (weightG_pos ..).ne')

private theorem resetVolume_real (n : ℕ) : ((gVolume 1 n).re : ℂ) = gVolume 1 n := by
  rw [← resetVolume]
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re]

/-- A vector with the normalized Gaussian characteristic function is in
the actual ground subspace selected by the Weyl action. -/
theorem resetGaussianVacuum_mem_ground {H : Hilbert} {n : ℕ}
    (A : PlaneAction H n) (v : H.E)
    (h : ∀ a, ⟪v, A.W a v⟫_ℂ = (weightG 1 a : ℂ)) :
    v ∈ A.ground := by
  let C := (gVolume 1 n).re
  have hC : 0 < C := resetVolume_pos n
  have hCr : (C : ℂ) = gVolume 1 n := resetVolume_real n
  have hNorm : ‖v‖ ^ 2 = 1 := by
    have hv := h 0
    rw [A.zero, inner_self_eq_norm_sq_to_K] at hv
    exact_mod_cast (by simpa [weightG] using hv : ((‖v‖ : ℝ) : ℂ) ^ 2 = 1)
  have hPair : ⟪v, A.average v⟫_ℂ = (C : ℂ) := by
    change ⟪v, ∫ a, packet A v a⟫_ℂ = _
    rw [← integral_inner (packet_int A v)]
    simp only [packet, inner_smul_right, h, resetVolume, hCr]
  have hGram : ⟪A.average v,A.average v⟫_ℂ = (C : ℂ) ^ 2 := by
    have hf := factor A v v 0
    rw [A.zero] at hf
    have hz : weightG 1 (0 : PhaseSpace n) = 1 := by simp [weightG]
    rw [hz, Complex.ofReal_one, one_mul] at hf
    rw [hf]
    simp_rw [h, mul_right_comm (_ : ℂ) (gVolume 1 n)]
    rw [integral_mul_const, resetVolume, ← hCr, pow_two]
  have he : A.average v = (C : ℂ) • v := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hC.le,
      hNorm, mul_one, inner_smul_right, ← inner_conj_symm, hPair, Complex.conj_ofReal]
    rw [inner_self_eq_norm_sq_to_K] at hGram
    have hreal : ‖A.average v‖ ^ 2 = C ^ 2 := by
      apply Complex.ofReal_injective
      push_cast
      exact hGram
    rw [hreal]
    change C ^ 2 - 2 * ((C : ℂ) * (C : ℂ)).re + C ^ 2 = 0
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have havg : A.average v ∈ A.ground := Submodule.le_topologicalClosure _
    (LinearMap.mem_range_self A.average v)
  rw [he] at havg
  exact (Submodule.smul_mem_iff _ (Complex.ofReal_ne_zero.mpr hC.ne')).mp havg

open Oscillator Boson Recognition

open private split_copy quarter_point rotatedAction from QG.Scalar.Laboratory.Paths.PathFactor

/-- The ordinary finite prefix is a Schrödinger factor of the whole
Fock carrier. Its Gaussian vacuum has a single normalized spectator. -/
theorem resetOrdinary_split {H : Hilbert} (S : Sectors H) (b : WhiteBasis) (n : ℕ) :
    ∃ (K : Hilbert) (F : Split (oscillatorSpace n) K H) (v : K.E), ‖v‖ = 1 ∧
      F.pair (coordinateVacuum n) v = S.vac ∧
      ∀ z : PhaseSpace n,
        F.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 z.fst z.snd)) =
          unitaryOp (S.displacement (resetPlaneAmplitude b z)) := by
  let A := rotatedAction (resetOrdinaryPlane S b n)
  obtain ⟨m, hm⟩ := dense_axes
  let B := splitResolution m hm n 0
  let U : (oscillatorSpace n).E ≃ₗᵢ[ℂ] Osc (n + 0) := LinearIsometryEquiv.refl ℂ _
  have ht := hermiteKet_total one_pos B U
  obtain ⟨F, hF, hp⟩ := split_copy A B U ht
  have hVac (y : PhaseSpace n) : ⟪S.vac, A.W y S.vac⟫_ℂ = (weightG 1 y : ℂ) := by
    change ⟪S.vac, (resetOrdinaryPlane S b n).W (quarter y) S.vac⟫_ℂ = _
    rw [resetOrdinaryPlane_vacuum, weightG, quarter_norm]
    rfl
  let v : A.spectator.E := ⟨S.vac, resetGaussianVacuum_mem_ground A S.vac hVac⟩
  have hn : ‖v‖ = 1 := by
    have h := hVac 0
    rw [A.zero, inner_self_eq_norm_sq_to_K] at h
    have hsq : ‖S.vac‖ ^ 2 = 1 := by
      exact_mod_cast (by simpa [weightG] using h : ((‖S.vac‖ : ℝ) : ℂ) ^ 2 = 1)
    change ‖S.vac‖ = 1
    nlinarith [norm_nonneg (S.vac : H.E)]
  refine ⟨A.spectator, F, v, hn, ?_, fun z => ?_⟩
  · have hk : Approximation.ket one_pos B U 0 = coordinateVacuum n := by
      unfold Approximation.ket
      rw [disp_zero]
      rfl
    rw [hp, ← hk, A.copy_ket B U ht, PlaneAction.orbit]
    have hzero : PlaneAction.point B 0 = 0 := by
      simp [PlaneAction.point, project_zero]
    rw [hzero, A.zero]
    rfl
  · let y : Label := (writeSlice B z.fst, writeSlice B z.snd)
    have hq : B.project y.1 = z.fst := project_written B _
    have hp : B.project y.2 = z.snd := project_written B _
    have hd : disp one_pos B U y = weylCoord 1 z.fst z.snd := by
      apply LinearIsometryEquiv.ext
      intro u
      change weylCoord 1 (B.project y.1) (B.project y.2) u = _
      rw [hq, hp]
      rfl
    rw [← hd, hF]
    change unitaryOp ((resetOrdinaryPlane S b n).W (quarter (PlaneAction.point B y))) = _
    have hqtr : quarter (PlaneAction.point B y) = z := by
      exact (quarter_point B y).trans (congrArg (WithLp.toLp 2) (Prod.ext hq hp))
    rw [hqtr]
    rfl

end QG.Scalar.Laboratory
