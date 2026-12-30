import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionCappedRemoval

/-! Installation of the weighted correction at the exact physical active cut. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.PhysicalCorrectionInstallation
open ScalarModel ScalarModel.BH Boson Boson.Removal Recognition QG.Spectral QG.Scalar.Fields
open NativeCountPair NativeTranslatedPairFit PhysicalEnergyWindow
open PhysicalCorrectionCappedRemoval PhysicalCorrectionSeed

variable {H : Hilbert} {ι : Type*}

/-- Both wide analyses for the same probes give the same bounded correction.
This permits choosing the required `D` before the compression supplier
chooses its existential analysis. -/
theorem correctionSeed_same_analysis [Fintype ι] (S : Sectors H) (c : Constants) (s : Schedule) (j : ℕ)
    (wide : Plateau) (hbar L : ℝ) {probe : ι → Amp}
    {A A' : RegularCutPairAnalysis H ι}
    (hA : RegularCutPairRealizes S c s j wide probe A)
    (hA' : RegularCutPairRealizes S c s j wide probe A')
    (M : Op H) (B V : H.E →L[ℂ] RemovalSpace) :
    correctionSeed S hbar L M B V A = correctionSeed S hbar L M B V A' := by
  rw [regularCutPairRealizes_unique S c s j wide probe hA hA']

/-- The correction's extra label is the physical active-energy removal
on the actual wide pair, including translation of its spectator vector.
The same map applies after the narrow entrance, by using the paired
vector `T v` in the row law. -/
theorem physical_correction_removal_exists (S : Sectors H) (c : Constants) (s : Schedule) (j : ℕ)
    (wide : Plateau) {probe : ι → Amp} {A : RegularCutPairAnalysis H ι}
    (hA : RegularCutPairRealizes S c s j wide probe A) :
    ∃ B : H.E →L[ℂ] RemovalSpace, ‖B‖ ≤ Real.sqrt (2 * wide.edge j) ∧
      ∀ i k v, ∀ᵐ y : Space3 ∂volume, ∀ n,
        (B (spatialTranslation S c.hbar y (A i k v y)) n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
          weightedWave S (activeWeight c s j) (spatialTranslation S c.hbar y (A i k v y)) n := by
  let w := activeWeight c s j
  have hw : Measurable w := (measurable_scaledEdge (s.band j) (r j)).comp
    (by unfold frequency; fun_prop)
  have hr : 0 < r j := by unfold r; positivity
  have hFreq (a : Space3) : 0 ≤ frequency c a := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hBounds (a : Space3) := scaledEdge_bounds (s.band j) hr (hFreq a)
  have hc : 0 ≤ 2 * wide.edge j := mul_nonneg (by norm_num) (wide.smooth j).1.le
  obtain ⟨B, hB, hWave⟩ := cappedWeightedRemoval_exists S hw (fun a => (hBounds a).1)
    (fun a => (hBounds a).2.2) hc
  refine ⟨B, hB, ?_⟩
  intro i k v
  filter_upwards [transported_wide_pair_spectator_cap S c.hbar c s j wide hA i k v] with y hy
  intro n
  let u := spatialTranslation S c.hbar y (A i k v y)
  have h := hWave u n
  change ((sharpAdditiveObservable w hw).spectral S).P (Iic (2 * wide.edge j)) u = u at hy
  rw [hy] at h
  exact h

/-- The bounded structured seed and its exact compressed physical form.
`V` is the vector coherent integral on the same labelled Hilbert space.
The two mixed terms pair it with the actual unregularized weighted row
of a cut-and-transported input. -/
theorem physical_correction_seed_exists [Fintype ι] (S : Sectors H) (c : Constants) (s : Schedule) (j : ℕ)
    (small wide : Plateau) (hNest : 2 * small.edge j ≤ wide.edge j)
    {probe : ι → Amp} {A : RegularCutPairAnalysis H ι}
    (hA : RegularCutPairRealizes S c s j wide probe A)
    (M : Op H) (hM : IsSelfAdjoint M) (V : H.E →L[ℂ] RemovalSpace) :
    let L := length c (r j)
    let E := (activeObservable c (s.band j) (r j)).spectral S
    let T := small.window E j 1
    let C (i k : ι) (x : H.E) (y : Space3) := spatialTranslation S c.hbar y (A i k (T x) y)
    ∃ (D : Op H) (B : H.E →L[ℂ] RemovalSpace),
      D = correctionSeed S c.hbar L M B V A ∧ IsSelfAdjoint D ∧
      ‖D‖ ≤ |(L^3)⁻¹| * ∑ i, ∑ k,
        (‖M‖ + 2 * Real.sqrt (2 * wide.edge j) * ‖V‖) * ‖A i k‖^2 ∧
      RegularCutPairRealizes S c s j small probe (fun i k => (A i k).comp T) ∧
      (∀ i k x, ∀ᵐ y : Space3 ∂volume, ∀ n,
        (B (C i k x y) n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
          weightedWave S (activeWeight c s j) (C i k x y) n) ∧
      ∀ u v,
        ⟪u, (T * D * T) v⟫_ℂ = ((L^3)⁻¹ : ℝ) • ∑ i, ∑ k, ∫ y : Space3,
          ⟪C i k u y, M (C i k v y)⟫_ℂ +
            ⟪B (C i k u y), V (C i k v y)⟫_ℂ +
            ⟪V (C i k u y), B (C i k v y)⟫_ℂ := by
  intro L E T C
  obtain ⟨B, hB, hWave⟩ := physical_correction_removal_exists S c s j wide hA
  let D := correctionSeed S c.hbar L M B V A
  have hT : IsSelfAdjoint T := (plateauWindow_spec small E j 1).1
  refine ⟨D, B, rfl, correctionSeed_selfAdjoint S c.hbar L M hM B V A, ?_,
    regularCutPairRealizes_narrow S c s j small wide hNest probe A hA,
    fun i k x => hWave i k (T x), correctionSeed_narrow_entry S c.hbar L M B V A T hT⟩
  refine (correctionSeed_norm_le S c.hbar L M B V A).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by gcongr

end QG.Scalar.Geometry.PhysicalCorrectionInstallation
