import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingWeakOdd
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumOdd

/-! Parseval for the weak radial test of a modulated tensor spectrum. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter MeasureTheory ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped SchwartzMap ComplexConjugate

set_option autoImplicit false

open private spectrumTensor spectrumTensor_fourier spectrumTensor_radial_apply
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumOdd
open private radial radial_apply from QG.Scalar.Measurements.Survey.Launches.PilotGrazingOddMultiplier
open private grazingComplexFourier_eq_faceFlat from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume
open private faceFlatComplexFourier_parseval from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality

/-- The unprojected Fourier test measures the physical radial contraction of the packet. -/
theorem pilotGrazingRadialPair (N q : ℕ) {K : ℝ} (hK : 0 < K)
    (y p : Space3) (H : Axis → Axis → 𝓢(Space3, ℂ)) :
    let f := pilotGrazingSpectrum N q K y p H
    (∀ k, Screen k (f k)) →
    Amplitude f ∧
    ∀ e : 𝓢(Space3, ℂ), (∀ X : Space3, let x := y + (Real.sqrt K)⁻¹ • X
        e X = ∑ i : Axis, ∑ j : Axis, (x i:ℂ)*(x j:ℂ)*H i j X) →
    ∀ φ : 𝓢(Space3, ℂ),
    pairAmp f (pilotGrazingRadialTest φ) =
      (N:ℂ)^q * ∫ x, conj (pilotGrazingModulate (Real.sqrt K) y p e x) * φ x := by
  intro f hScreen
  let l := Real.sqrt K
  have hl : 0 < l := Real.sqrt_pos.mpr hK
  let T := spectrumTensor N q hl y p H
  have hFourier (i j : Axis) (k : Space3) : grazingComplexFourier (T i j) k = f k (tt i j) :=
    spectrumTensor_fourier N q hK y p H i j k
  refine ⟨⟨fun d => ?_, ae_of_all _ hScreen⟩, ?_⟩
  · rcases d with ⟨i,j⟩ | ⟨⟩
    · exact MemLp.ae_eq (ae_of_all _ (hFourier i j))
        ((grazingComplexFourier (T i j)).memLp 2 volume)
    · exact MemLp.zero
  intro e he φ
  let P (d : Axis × Axis) := grazingSchwartzX d.1 (grazingSchwartzX d.2 φ)
  let A (d : Axis × Axis) (k : Space3) :=
    conj (grazingComplexFourier (T d.1 d.2) k) * grazingComplexFourier (P d) k
  let B (d : Axis × Axis) (x : Space3) := conj (T d.1 d.2 x) * P d x
  have hA (d : Axis × Axis) : Integrable (A d) :=
    ((grazingComplexFourier (T d.1 d.2)).memLp 2 volume).star.integrable_mul
      ((grazingComplexFourier (P d)).memLp 2 volume)
  have hB (d : Axis × Axis) : Integrable (B d) :=
    ((T d.1 d.2).memLp 2 volume).star.integrable_mul ((P d).memLp 2 volume)
  have hValue (x : Space3) : radial T x = (N:ℂ)^q * pilotGrazingModulate l y p e x := by
    have hx : y + l⁻¹ • (l • (x-y)) = x := by
      rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
      abel
    have hE : e (l • (x-y)) =
        ∑ i : Axis, ∑ j : Axis, (x i:ℂ) * (x j:ℂ) * H i j (l • (x-y)) := by
      simpa only [l, hx] using he (l • (x-y))
    have hRad := spectrumTensor_radial_apply N q hl y p H x
    change radial T x = _ at hRad
    rw [hRad]
    congr 1
    simp only [pilotGrazingModulate, hE, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  calc
    pairAmp f (pilotGrazingRadialTest φ) = ∫ k, ∑ d, A d k := by
      unfold pairAmp
      apply integral_congr_ae
      exact ae_of_all _ fun k => by
        change (∑ d : Component, conj (f k d) * pilotGrazingRadialTest φ k d) =
          ∑ d : Axis × Axis, A d k
        rw [Fintype.sum_sum_type]
        simp only [pilotGrazingRadialTest, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr rfl fun d _ => ?_
        change conj (f k (tt d.1 d.2)) * grazingComplexFourier (P d) k = A d k
        simp only [A, hFourier]
    _ = ∑ d, ∫ k, A d k := integral_finsetSum _ fun d _ => hA d
    _ = ∑ d, ∫ x, B d x := by
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [A, B, grazingComplexFourier_eq_faceFlat, faceFlatComplexFourier_parseval]
    _ = ∫ x, ∑ d, B d x := (integral_finsetSum _ fun d _ => hB d).symm
    _ = ∫ x, conj (radial T x) * φ x := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        simp only [Fintype.sum_prod_type, B, P, grazingSchwartzX_apply, grazingCoordinate,
          radial_apply, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      simp only [hValue, map_mul, map_pow, map_natCast, mul_assoc, integral_const_mul, l]

end QG.Scalar.Measurements.Stations
