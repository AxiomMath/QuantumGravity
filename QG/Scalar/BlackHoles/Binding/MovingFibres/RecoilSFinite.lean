import QG.Scalar.BlackHoles.Binding.MovingFibres.HardFibreProduct
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHardMeasure

/-! Countable finiteness of the actual recoil measure. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel
open QG.Canonical.ReserveFibre
open scoped ENNReal

namespace QG.Scalar.Binding.HardFibreProduct

open private kernel kernel_measurable from QG.Scalar.BlackHoles.Binding.MovingFibres.HardFibreProduct

private theorem bind_sFinite_of_finite {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure S) [SFinite μ] (K : S → Measure T) (hK : Measurable K)
    (hfinite : ∀ x, K x univ < ∞) : SFinite (μ.bind K) := by
  let A (j : ℕ) := {x : S | K x univ ≤ j}
  have hA (j : ℕ) : MeasurableSet (A j) :=
    measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hK) measurable_const
  have hcover : ⋃ j, A j = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨j, hj⟩ := exists_nat_ge (K x univ).toReal
    refine mem_iUnion.mpr ⟨j, ?_⟩
    change K x univ ≤ j
    have h := ENNReal.ofReal_le_ofReal hj
    simpa only [ENNReal.ofReal_toReal (hfinite x).ne, ENNReal.ofReal_natCast] using h
  have hdisj (j : ℕ) : MeasurableSet (disjointed A j) :=
    MeasurableSet.disjointed hA j
  let M (i j : ℕ) := (sfiniteSeq μ i).restrict (disjointed A j)
  have hsum (i : ℕ) : (Measure.sum fun j => M i j) = sfiniteSeq μ i := by
    rw [← Measure.restrict_iUnion (disjoint_disjointed A) hdisj, iUnion_disjointed, hcover,
      Measure.restrict_univ]
  have inst (i j : ℕ) : IsFiniteMeasure ((M i j).bind K) := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable]
    have hcap : (∫⁻ x, K x univ ∂M i j) ≤ ∫⁻ _ : S, (j : ℝ≥0∞) ∂M i j :=
      lintegral_mono_ae ((ae_restrict_mem (hdisj j)).mono fun x hx => disjointed_subset A j hx)
    exact hcap.trans_lt (by rw [lintegral_const]; finiteness)
  have heq : μ.bind K = Measure.sum fun i => Measure.sum fun j => (M i j).bind K := by
    conv_lhs => rw [← sum_sfiniteSeq μ, Measure.bind_sum _ _ hK.aemeasurable]
    congr 1
    funext i
    rw [← hsum i, Measure.bind_sum _ _ hK.aemeasurable]
  rw [heq]
  infer_instance

/-- The physical recoil kernel defines an s-finite measure on every total. -/
instance recoiling_sFinite {c : Constants} {n : ℕ} [NeZero n]
    (P : HardFibreDensity.Patch c n) (d : ℝ) (p : Space3) :
    SFinite (P.hardMeasure.recoiling d p) := by
  let : SFinite occupationMeasure := by unfold occupationMeasure; infer_instance
  change SFinite (occupationMeasure.bind (kernel c n d p))
  refine bind_sFinite_of_finite _ _ (kernel_measurable c n d p) fun q => ?_
  have hm : Measurable (fun k : Shell (n+1) => (k,q)) :=
    measurable_id.prodMk measurable_const
  rw [kernel, Measure.map_apply hm MeasurableSet.univ, preimage_univ]
  exact vacancyMovingFibre_univ_lt_top c _

/-- Both choices of the canonical cell hard count give s-finite recoil. -/
instance movingRecoiling_sFinite (c : Constants) (a : QG.Canonical.MovingProduct.Cell)
    (d : ℝ) (p : Space3) : SFinite ((MovingHardGeometry.hardMeasure c a).recoiling d p) := by
  cases a with
  | mk j side parity k =>
    cases parity
    · exact recoiling_sFinite (MovingHardGeometry.densityPatch c (n := 8) (Or.inr rfl)) d p
    · exact recoiling_sFinite (MovingHardGeometry.densityPatch c (n := 7) (Or.inl rfl)) d p

end QG.Scalar.Binding.HardFibreProduct
