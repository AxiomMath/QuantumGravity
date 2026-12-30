import QG.Scalar.Measurements.Stations.QuantumFields.StationWickTransition

/-! Rectangular precut comparison from a bounded difference column and finite probes. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {H : Hilbert} {h : ℝ}

/-- The one-label estimate on a single cut. -/
def StationWickIncrement (A : FaceWickCubic) (h : ℝ) (S : Sectors H) (b : WhiteBasis)
    (P : Op H) (W : Space3 → ℝ) (K : ℝ) : Prop :=
  ∀ f : Amp, Amplitude f → Amplitude (weightAmp W f) → ∀ v : H.E,
    ‖A.weyl h S b f (P v) - P v‖ ≤ K * normAmp (weightAmp W f) * ‖v‖

/-- An estimate at the high endpoint transfers to the physical endpoint
by one application of the low insertion. Large labels cost at most two. -/
theorem stationWickIncrement_of_column {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B : FaceWickCubic) (hh : 0 < h) (S : Sectors H) (b : WhiteBasis)
    (P : Op H) (hP : IsStarProjection P) (W : Space3 → ℝ) {K D : ℝ}
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hSmall : h⁻¹ * D ≤ 1)
    (hB : StationWickIncrement B h S b P W K)
    (hCol : ∀ f : Amp, Amplitude f → Amplitude (weightAmp W f) → ∀ v : H.E,
      ∃ (z : E) (Y : StationWickColumn E H.E), ‖z‖ ≤ normAmp (weightAmp W f) ∧
        Y.Bound (D * ‖v‖) ∧ Graph (((A.form (shift f)).sub (B.form (shift f))).stoneSpectrum
          S b).operator (P v) (Y.eval z)) :
    StationWickIncrement A h S b P W (K + 3) ∧ StationWickIncrement B h S b P W (K + 3) := by
  constructor
  · intro f hf hw v
    let m := normAmp (weightAmp W f)
    have hm : 0 ≤ m := Real.sqrt_nonneg _
    by_cases hm' : m ≤ 1
    · obtain ⟨z,Y,hz,hY,hy⟩ := hCol f hf hw v
      have hz' := hz.trans hm'
      have hp (k : ℕ) (hk : k ≠ 0) : ‖z‖ ^ k ≤ m :=
        (pow_le_of_le_one (norm_nonneg _) hz' hk).trans hz
      have hC : ‖z‖ + ‖z‖ ^ 2 + ‖z‖ ^ 3 ≤ 3 * m := by
        linarith only [show ‖z‖ ≤ m from hz, hp 2 (by decide), hp 3 (by decide)]
      have he : h⁻¹ * ‖Y.eval z‖ ≤ 3 * m * ‖v‖ := calc
        _ ≤ h⁻¹ * (D * ‖v‖ * (3*m)) :=
          mul_le_mul_of_nonneg_left ((hY.eval_norm z).trans
            (mul_le_mul_of_nonneg_left hC (by positivity))) (by positivity)
        _ = h⁻¹ * D * (3 * m * ‖v‖) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hSmall
      refine (norm_sub_le_norm_sub_add_norm_sub _ (B.weyl h S b f (P v)) _).trans ?_
      exact (add_le_add ((stationWickTransition_label A B hh S b f hy).trans he)
        (hB f hf hw v)).trans_eq (by dsimp only [m]; ring)
    · have hSize : 2 ≤ (K+3)*m := by nlinarith
      have hPv : ‖P v‖ ≤ ‖v‖ :=
        (P.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (hP.norm_le _))
      refine (norm_sub_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map, ← two_mul]
      exact mul_le_mul hSize hPv (norm_nonneg _) (by positivity [hm])
  · intro f hf hw v
    refine (hB f hf hw v).trans ?_
    have hm : 0 ≤ normAmp (weightAmp W f) := Real.sqrt_nonneg _
    gcongr
    exact le_add_of_nonneg_right (by norm_num)

/-- Sandwich the smoothed path between the two endpoint estimates. A
single numerical test controls every finite polynomial with these data. -/
theorem stationWickPrecut {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {n : ℕ} (A B : FaceWickCubic) (hh : 0 < h) (S : Sectors H) (b : WhiteBasis)
    (P : Op H) (hP : IsStarProjection P) (W : Space3 → ℝ) {K D δ : ℝ}
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hA : StationWickIncrement A h S b P W K) (hB : StationWickIncrement B h S b P W K)
    (r : ι → ℕ) (f : ι → Amp) (a : ι → ℂ) (hf : ∀ i, Amplitude (f i))
    (g : Fin n → Amp) (hg : ∀ j, Amplitude (g j)) (hw : ∀ j, Amplitude (weightAmp W (g j)))
    (u : Fin n → E)
    (hCol : ∀ v : H.E, ∃ Y : StationWickColumn E H.E, Y.Bound (D * ‖v‖) ∧
      ∀ i, Graph (((A.form (shift (f i))).sub (B.form (shift (f i)))).stoneSpectrum S b).operator
        (P v) (Y.eval (∑ j, (pairAmp (g j) (f i)).re • u j)))
    (hCost : let U := Real.sqrt (∑ j, ‖u j‖ ^ 2)
      6*K*Real.sqrt (∑ j, normAmp (weightAmp W (g j)) ^ 2) + h⁻¹*D*(U+U^2+U^3) ≤ δ) :
    FaceWriterPrecut (H := H) (K := joint H ℕ) P (amplify ℕ P)
      (stationWickPolynomial A h S b r f a) (stationWickPolynomial B h S b r f a) δ := by
  let T := fun R => stationWickPolynomial R h S b r f a
  let Q := amplify ℕ P
  let p := fun i j => (pairAmp (g j) (f i)).re
  let U := Real.sqrt (∑ j, ‖u j‖ ^ 2)
  let G := Real.sqrt (∑ j, normAmp (weightAmp W (g j)) ^ 2)
  have hQ (z : Idle H ℕ) : ‖Q z‖ ≤ ‖z‖ :=
    (Q.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((amplifyBound ℕ P).trans (hP.norm_le _)))
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hδ (norm_nonneg _))
  intro v
  let M := fun R => stationWickAverage R h S b r f a p (P v)
  have hEnd (R : FaceWickCubic) (hR : StationWickIncrement R h S b P W K) :
      ‖Q (M R) - Q (T R (P v))‖ ≤ 3*K*G*‖T A‖*‖v‖ := by
    rw [show ‖T A‖ = ‖T R‖ from stationWickPolynomial_norm A R h S b r f a hf]
    exact stationWickAverage_error R h S b r f a hf P hP W hK hR g hg hw v
  obtain ⟨Y,hY,hy⟩ := hCol v
  have hMid : ‖Q (M A) - Q (M B)‖ ≤ h⁻¹*(D*‖v‖)*(U+U^2+U^3)*‖T A‖ := by
    rw [← map_sub]
    exact (hQ _).trans (stationWickTransition_average A B hh S b r f a hf g hg u (P v)
      Y (mul_nonneg hD (norm_nonneg v)) hY hy)
  change ‖Q (T A (P v) - T B (P v))‖ ≤ δ * ‖T A‖ * ‖v‖
  rw [map_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Q (M A)) _).trans ?_
  rw [norm_sub_rev (Q (T A (P v)))]
  refine (add_le_add (hEnd A hA) ((norm_sub_le_norm_sub_add_norm_sub _ (Q (M B)) _).trans
    (add_le_add hMid (hEnd B hB)))).trans ?_
  calc
    _ = (6*K*G + h⁻¹*D*(U+U^2+U^3)) * ‖T A‖ * ‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCost (norm_nonneg _)) (norm_nonneg _)

end QG.Scalar.Measurements.Stations
