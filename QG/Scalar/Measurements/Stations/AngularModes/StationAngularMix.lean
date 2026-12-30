import QG.Scalar.Measurements.Stations.AngularModes.StationOddGram

/-! Finite angular mixtures and the congruence of their odd-column Gram matrices. -/

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open scoped BigOperators ContDiff Matrix

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {ι : Type} [Fintype ι]

/-- Column `j` of the mixture uses the coefficients in column `j` of `R`. -/
noncomputable def stationAngularMix (g : ι → Function3) (R : Matrix ι ι ℝ)
    (j : ι) (x : Space3) : ℝ :=
  ∑ i, R i j * g i x

/-- The unweighted Gram matrix of the canonical odd columns on the sphere. -/
noncomputable def stationAngularGram (g : ι → Function3) : Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    ∑' m, stationOddColumn Barriers.modes (g i) m * stationOddColumn Barriers.modes (g j) m

/-- A finite mixture preserves smoothness and compact support in the common region. -/
theorem stationAngularMix_support (g : ι → Function3) (R : Matrix ι ι ℝ) {U : Set Space3}
    (hg : ∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i) ∧ tsupport (g i) ⊆ U) (j : ι) :
    ContDiff ℝ ∞ (stationAngularMix g R j) ∧ HasCompactSupport (stationAngularMix g R j) ∧
      tsupport (stationAngularMix g R j) ⊆ U := by
  have hSupport : tsupport (stationAngularMix g R j) ⊆ ⋃ i, tsupport (g i) := by
    refine closure_minimal (fun x hx => ?_)
      (isClosed_iUnion_of_finite fun i => isClosed_tsupport (g i))
    by_contra hn
    apply hx
    exact Finset.sum_eq_zero fun i _ =>
      mul_eq_zero_of_right (R i j)
        (image_eq_zero_of_notMem_tsupport (fun hi => hn (Set.mem_iUnion.mpr ⟨i, hi⟩)))
  refine ⟨ContDiff.sum (fun i _ => ContDiff.const_smul (R i j) (hg i).1), ?_,
    hSupport.trans (Set.iUnion_subset fun i => (hg i).2.2)⟩
  exact (isCompact_iUnion fun i => (hg i).2.1).of_isClosed_subset (isClosed_tsupport _) hSupport

/-- An odd-mode read of a finite mixture is the corresponding mixture of reads. -/
theorem stationAngularMix_read (g : ι → Function3) (R : Matrix ι ι ℝ)
    (H : Harmonics) (hg : ∀ i, Continuous (g i)) (j : ι) (m : ModeIndex) :
    stationOddColumn H (stationAngularMix g R j) m =
      ∑ i, R i j * stationOddColumn H (g i) m := by
  by_cases hm : m.type = .odd
  · let _ : IsFiniteMeasure solid := by unfold solid; infer_instance
    have hInt (i : ι) :
        Integrable (fun n : Angle => R i j * (g i n.val * H.atMode m n.val)) solid := by
      have hY : Continuous (H.atMode m) := (H.smooth m.degree m.component 0).continuous
      exact (((hg i).mul hY).comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) |>.const_mul (R i j)
    have hRead :
        readScalar H m (stationAngularMix g R j) = ∑ i, R i j * readScalar H m (g i) := by
      have hIntegrand : (fun n : Angle => stationAngularMix g R j n.val * H.atMode m n.val) =
          fun n => ∑ i, R i j * (g i n.val * H.atMode m n.val) := by
        funext n
        simp only [stationAngularMix, Finset.sum_mul, mul_assoc]
      simp only [readScalar, hIntegrand, integral_finsetSum _ (fun i _ => hInt i),
        integral_const_mul]
    simp only [stationOddColumn, hm, ↓reduceIte, hRead, Finset.sum_mul, mul_assoc]
  · simp [stationOddColumn, hm]

/-- Mixing the potentials by columns of `R` acts on the Gram matrix by congruence. -/
theorem stationAngularGram_mix (g : ι → Function3) (R : Matrix ι ι ℝ)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) :
    stationAngularGram (stationAngularMix g R) = Rᵀ * stationAngularGram g * R := by
  let c (k : ι) (m : ModeIndex) := stationOddColumn Barriers.modes (g k) m
  have hPair (k l : ι) : HasSum (fun m => c k m * c l m) (stationAngularGram g k l) := by
    have hs : Summable (fun m => c k m * c l m) := by
      simpa only [c, Polynomial.eval_one, one_mul] using
        (stationOddColumn_gram 1 (hg k).continuous (hg l)).summable
    exact hs.hasSum
  ext i j
  calc
    stationAngularGram (stationAngularMix g R) i j =
        ∑' m, ∑ l, ∑ k, R k i * (c k m * c l m) * R l j := by
      apply tsum_congr
      intro m
      simp only [stationAngularMix_read g R Barriers.modes (fun k => (hg k).continuous)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by dsimp only [c]; ring
    _ = ∑ l, ∑ k, R k i * stationAngularGram g k l * R l j :=
      (hasSum_sum (s := Finset.univ) fun l _ =>
        hasSum_sum (s := Finset.univ) fun k _ =>
          ((hPair k l).mul_left (R k i)).mul_right (R l j)).tsum_eq
    _ = (Rᵀ * stationAngularGram g * R) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]

end QG.Scalar.Measurements.Stations
