import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinarySlots
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingOddTransfer
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Fourier screen and radial contraction for the modulated tensor. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission MeasureTheory
open scoped ContDiff SchwartzMap

set_option autoImplicit false

open private modulatedSchwartz modulatedSchwartz_apply modulatedSchwartz_fourier
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingOddTransfer
open private fourier_injective radial radial_apply rowDiv fourier_radial
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingOddMultiplier
open private grazingComplexFourier_eq_faceFlat from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume
open private phase_circle phase_norm from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope
open private faceFlatComplexFourier_parseval from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality

private def spectrumTensor (N q : ℕ) {l : ℝ} (hl : 0 < l)
    (y p : Space3) (H : Axis → Axis → 𝓢(Space3, ℂ)) (i j : Axis) : 𝓢(Space3, ℂ) :=
  (N:ℂ)^q • modulatedSchwartz hl y p (H i j)

private theorem spectrumTensor_apply (N q : ℕ) {l : ℝ} (hl : 0 < l)
    (y p : Space3) (H : Axis → Axis → 𝓢(Space3, ℂ)) (i j : Axis) (x : Space3) :
    spectrumTensor N q hl y p H i j x = (N:ℂ)^q * pilotGrazingModulate l y p (H i j) x := by
  simp only [spectrumTensor, smul_apply, smul_eq_mul, modulatedSchwartz_apply]

private theorem spectrumTensor_radial_apply (N q : ℕ) {l : ℝ} (hl : 0 < l)
    (y p : Space3) (H : Axis → Axis → 𝓢(Space3, ℂ)) (x : Space3) :
    radial (spectrumTensor N q hl y p H) x =
      (N:ℂ)^q * ∑ i : Axis, ∑ j : Axis,
        (x i:ℂ) * (x j:ℂ) * pilotGrazingModulate l y p (H i j) x := by
  simp only [radial_apply, spectrumTensor_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem spectrumTensor_fourier (N q : ℕ) {K : ℝ} (hK : 0 < K)
    (y p : Space3) (H : Axis → Axis → 𝓢(Space3, ℂ)) (i j : Axis) (k : Space3) :
    grazingComplexFourier (spectrumTensor N q (Real.sqrt_pos.mpr hK) y p H i j) k =
      pilotGrazingSpectrum N q K y p H k (tt i j) := by
  let l := Real.sqrt K
  let ξ := l^2 • p
  let a : ℂ := (N:ℂ)^q
  have hξ : ξ = K • p := congrArg (fun s : ℝ => s • p) (Real.sq_sqrt hK.le)
  have hPhase : grazingCarrierPhase (-ξ) y * grazingCarrierPhase (ξ-k) y =
      grazingCarrierPhase (-k) y := by
    rw [phase_circle]
    congr 1
    abel
  simp only [spectrumTensor, map_smul, smul_apply, smul_eq_mul]
  rw [modulatedSchwartz_fourier]
  change a * ((l⁻¹^3 : ℝ) • (grazingCarrierPhase (-ξ) y * grazingCarrierPhase (ξ-k) y *
    grazingComplexFourier (H i j) (l⁻¹ • (k-ξ)))) = _
  rw [hPhase, hξ, grazingComplexFourier_eq_faceFlat, Complex.real_smul]
  change a * ((l⁻¹^3 : ℝ) * (grazingCarrierPhase (-k) y *
    faceFlatComplexFourier (H i j) (l⁻¹ • (k-K • p)))) =
      ((l⁻¹^3 : ℝ) : ℂ) * a * grazingCarrierPhase (-k) y *
        faceFlatComplexFourier (H i j) (l⁻¹ • (k-K • p))
  ring

private theorem spectrum_constraints {N : ℕ} (hN : 0 < N) (q : ℕ) {K : ℝ} (hK : 0 < K)
    (y p : Space3) (H : Axis → Axis → 𝓢(Space3, ℂ)) :
    let f := pilotGrazingSpectrum N q K y p H
    let l := Real.sqrt K
    let G := fun i j => pilotGrazingModulate l y p (H i j)
    let T := spectrumTensor N q (Real.sqrt_pos.mpr hK) y p H
    (∀ k, ScalarModel.Screen k (f k)) →
    (∀ i j, G i j = G j i) ∧ (∀ x, (∑ i : Axis, G i i x) = 0) ∧
    (∀ j x, (∑ i : Axis, grazingD i (G i j) x) = 0) ∧
    ∀ k, grazingComplexFourier (radial T) k =
      -(∑ i : Axis, ∑ j : Axis, grazingD i (grazingD j (fun v => f v (tt i j))) k) := by
  intro f l G T hScreen
  let a : ℂ := (N:ℂ)^q
  have ha : a ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))
  let FT (i j : Axis) := grazingComplexFourier (T i j)
  have hFourier (i j : Axis) (k : Space3) : FT i j k = f k (tt i j) :=
    spectrumTensor_fourier N q hK y p H i j k
  have hFourierFun (i j : Axis) : (FT i j : Space3 → ℂ) = fun k => f k (tt i j) :=
    funext (hFourier i j)
  have hSym (i j : Axis) : T i j = T j i := by
    apply fourier_injective
    ext1 k
    change FT i j k = FT j i k
    rw [hFourier, hFourier]
    exact (hScreen k).1 i j
  have hTrace : (∑ i : Axis, T i i) = 0 := by
    apply fourier_injective
    rw [map_zero]
    ext1 k
    simp only [map_sum, sum_apply, zero_apply]
    change (∑ i : Axis, FT i i k) = 0
    simp only [hFourier]
    exact (hScreen k).2.1
  have hDiv (j : Axis) : (∑ i : Axis, grazingSchwartzD i (T i j)) = 0 := by
    apply fourier_injective
    rw [map_zero]
    ext1 k
    simp only [map_sum, grazingComplexFourier_D, sum_apply, smul_apply, smul_eq_mul,
      grazingSchwartzX_apply, grazingCoordinate, zero_apply]
    change (∑ i : Axis, Complex.I * ((k i : ℂ) * FT i j k)) = 0
    simp only [hFourier, ← Finset.mul_sum, (hScreen k).2.2 j, mul_zero]
  have hRow (i : Axis) : (rowDiv FT i : Space3 → ℂ) =
      fun k => ∑ j : Axis, grazingD j (fun v => f v (tt i j)) k := by
    funext k
    simp only [rowDiv, sum_apply, grazingSchwartzD_apply, hFourierFun]
  have hSmooth (i j : Axis) : ContDiff ℝ ∞ (grazingD j (fun v => f v (tt i j))) := by
    rw [← hFourierFun]
    exact (grazingSchwartzD j (FT i j)).smooth ⊤
  have hTerm (i : Axis) (k : Space3) : grazingSchwartzD i (rowDiv FT i) k =
      ∑ j : Axis, grazingD i (grazingD j (fun v => f v (tt i j))) k := by
    rw [grazingSchwartzD_apply, hRow, grazingD_sum _ _ _ (fun j _ => hSmooth i j)]
  have hPhysical (i j : Axis) : G i j = fun x => a⁻¹ * T i j x := by
    funext x
    change G i j x = a⁻¹ * spectrumTensor N q (Real.sqrt_pos.mpr hK) y p H i j x
    rw [spectrumTensor_apply, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    rw [hPhysical i j, hPhysical j i, hSym i j]
  · intro x
    have hx : (∑ i : Axis, T i i x) = 0 := by
      simpa only [sum_apply, zero_apply] using congrArg (fun u : 𝓢(Space3, ℂ) => u x) hTrace
    simp only [hPhysical, ← Finset.mul_sum, hx, mul_zero]
  · intro j x
    have hx : (∑ i : Axis, grazingD i (T i j) x) = 0 := by
      simpa only [sum_apply, grazingSchwartzD_apply, zero_apply] using
        congrArg (fun u : 𝓢(Space3, ℂ) => u x) (hDiv j)
    simp only [hPhysical, grazingD_mul _ contDiff_const ((T _ _).smooth ⊤), grazingD_const,
      mul_zero, add_zero, ← Finset.mul_sum, hx]
  · intro k
    rw [fourier_radial]
    change -(∑ i : Axis, grazingSchwartzD i (rowDiv FT i)) k = _
    simp only [sum_apply, hTerm]

theorem pilotGrazingSpectrum_radial {N : ℕ} (hN : 0 < N) (q : ℕ) {K : ℝ} (hK : 0 < K)
    (y p : Space3) (H : Axis → Axis → 𝓢(Space3, ℂ)) :
    let f := pilotGrazingSpectrum N q K y p H
    let l := Real.sqrt K
    let G := fun i j => pilotGrazingModulate l y p (H i j)
    let e := fun X : Space3 => let x := y + l⁻¹ • X
      ∑ i : Axis, ∑ j : Axis, (x i:ℂ)*(x j:ℂ)*H i j X
    (∀ k, ScalarModel.Screen k (f k)) →
    (∀ i j, G i j = G j i) ∧ (∀ x, (∑ i : Axis, G i i x) = 0) ∧
    (∀ j x, (∑ i : Axis, grazingD i (G i j) x) = 0) ∧
    (∫ k, ‖∑ i : Axis, ∑ j : Axis, grazingD i (grazingD j (fun v => f v (tt i j))) k‖^2) =
      (N:ℝ)^(2*q) * (l⁻¹)^3 * ∫ X, ‖e X‖^2 := by
  intro f l G e hScreen
  obtain ⟨hSym, hTrace, hDiv, hFourier⟩ := spectrum_constraints hN q hK y p H hScreen
  refine ⟨hSym, hTrace, hDiv, ?_⟩
  have hl : 0 < l := Real.sqrt_pos.mpr hK
  let T := spectrumTensor N q hl y p H
  have hDensity (x : Space3) : ‖radial T x‖^2 = (N:ℝ)^(2*q) * ‖e (l • (x-y))‖^2 := by
    have hx : y + l⁻¹ • (l • (x-y)) = x := by
      rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
      abel
    have he : e (l • (x-y)) =
        ∑ i : Axis, ∑ j : Axis, (x i:ℂ) * (x j:ℂ) * H i j (l • (x-y)) := by
      dsimp only [e]
      rw [hx]
    have hValue : radial T x =
        (N:ℂ)^q * (grazingCarrierPhase (l^2 • p) (x-y) * e (l • (x-y))) := by
      rw [spectrumTensor_radial_apply, he]
      congr 1
      simp only [pilotGrazingModulate, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hValue, norm_mul, norm_mul, phase_norm, one_mul, mul_pow, norm_pow,
      Complex.norm_natCast, ← pow_mul, Nat.mul_comm q 2]
  have hNorm (k : Space3) : ‖∑ i : Axis, ∑ j : Axis,
        grazingD i (grazingD j (fun v => f v (tt i j))) k‖ =
      ‖faceFlatComplexFourier (radial T) k‖ := by
    rw [← grazingComplexFourier_eq_faceFlat, hFourier k, norm_neg]
  calc
    _ = ∫ k, ‖faceFlatComplexFourier (radial T) k‖^2 := by simp_rw [hNorm]
    _ = ∫ x, ‖radial T x‖^2 := by
      have h := faceFlatComplexFourier_parseval (radial T) (radial T)
      simpa only [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal,
        Complex.ofReal_inj] using h
    _ = _ := by
      simp_rw [hDensity]
      rw [integral_const_mul, integral_sub_right_eq_self (fun x => ‖e (l • x)‖^2) y,
        Measure.integral_comp_smul_of_nonneg volume (fun X => ‖e X‖^2) l (hR := hl.le),
        finrank_euclideanSpace_fin, smul_eq_mul, ← inv_pow, ← mul_assoc]

theorem pilotGrazingSpectrum_odd {N : ℕ} (hN : 0 < N) (q : ℕ) {K : ℝ} (hK : 0 < K)
    (y p : Space3) (H : Axis → Axis → 𝓢(Space3, ℂ)) :
    let f := pilotGrazingSpectrum N q K y p H
    (∀ k, ScalarModel.Screen k (f k)) →
    (∀ k, (∑ i : Axis, ∑ j : Axis, grazingD i (grazingD j (fun v => f v (tt i j))) k) = 0) →
    PilotGrazingOddTensor (fun i j => pilotGrazingModulate (Real.sqrt K) y p (H i j)) := by
  intro f hScreen hDouble
  obtain ⟨hSym, hTrace, hDiv, hFourier⟩ := spectrum_constraints hN q hK y p H hScreen
  let T := spectrumTensor N q (Real.sqrt_pos.mpr hK) y p H
  have hRadial : radial T = 0 := by
    apply fourier_injective
    rw [map_zero]
    ext1 k
    exact (hFourier k).trans (by rw [hDouble k, neg_zero, zero_apply])
  refine ⟨fun i j => pilotGrazingModulate_smooth _ y p (H i j), hSym, hTrace, hDiv, ?_⟩
  intro x
  have hx := congrArg (fun u : 𝓢(Space3, ℂ) => u x) hRadial
  rw [spectrumTensor_radial_apply, zero_apply] at hx
  exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)))

end QG.Scalar.Measurements.Stations
