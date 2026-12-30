import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingClosedTensorRead
import QG.Boson.TensorTests
import QG.Witness.Split

/-! The ordered tensor spaces of the literal product Lebesgue position wave. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Witness QG.Recognition QG.Boson
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingPositionTensorModel

open QG.Scalar.Records (swapLegs)
open PressureHardExterior (TensorModel)
open PressureFillingTensorRead (positionHilbert productWave productWave_inner)
open PressureFillingOccupationLocalization (PositionSector)
open PressureFillingWeylHilbert (ComponentSpace)
open PressureSymmetricCounts (orderedProduct orderedProduct_inner)
open PressureFillingClosedTensorRead (Band positionClosure positionIsometry denseSynthesis
  denseSynthesis_dense positionIsometry_synthesis positionSynthesis tensorSynthesis)
open private orderedProduct_total from QG.Scalar.BlackHoles.Binding.Pressure.PressureSymmetricCounts
open private sectorRep sectorRep_memLp sectorInner_rep from QG.Boson.Completion
open private ambient_eq ambientWave_rep from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private positionAmp product_mem_of_memLp from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization

private def carrier : ℕ → Hilbert :=
  Nat.rec (Register Unit) fun _ previous => (hasSplit positionHilbert previous).choose

/-- The ordered tensor model starts with the one-dimensional vacuum
register and adjoins the physical one-particle position Hilbert space at each step. -/
def model : TensorModel positionHilbert where
  carrier := carrier
  vacuum := LinearIsometryEquiv.refl ℂ _
  split n := Classical.choice (hasSplit positionHilbert (carrier n)).choose_spec

/-- The unit vector of the vacuum register in the chosen tensor model. -/
def vacuum : (model.carrier 0).E := model.vacuum (ket ())

theorem vacuum_norm : ‖vacuum‖ = 1 :=
  (model.vacuum.norm_map _).trans ((EuclideanSpace.basisFun Unit ℂ).norm_eq_one ())

private theorem orderedProduct_smul (T : TensorModel positionHilbert) (n : ℕ)
    (f : Fin n → positionHilbert.E) (a : ℂ) (z : (T.carrier 0).E) :
    orderedProduct T n f (a • z) = a • orderedProduct T n f z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orderedProduct, orderedProduct, ih]
    exact (pairWith (swapLegs (T.split n)) (f 0)).map_smul a _

private theorem vacuum_spans (z : (model.carrier 0).E) : ∃ a : ℂ, z = a • vacuum := by
  change EuclideanSpace ℂ Unit at z
  refine ⟨z (), ?_⟩
  apply WithLp.ofLp_injective 2
  funext i
  cases i
  have hKet : vacuum = ket () := rfl
  rw [hKet]
  change z () = (z () • (ket () : EuclideanSpace ℂ Unit)) ()
  simp [ket]

private theorem vacuumProduct_total (n : ℕ) :
    Total (fun f : Fin n → positionHilbert.E => orderedProduct model n f vacuum) := by
  apply (totalSpan _).mpr
  apply ((totalSpan _).mp (orderedProduct_total model n)).mono
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨f, z⟩, rfl⟩
  obtain ⟨a, rfl⟩ := vacuum_spans z
  change orderedProduct model n f (a • vacuum) ∈ _
  rw [orderedProduct_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)

private def rectangleLeg (a : Component) {s : Set Space3} (hs : MeasurableSet s)
    (hf : volume s ≠ ∞) : ComponentSpace Component :=
  WithLp.toLp 2 fun b => if b = a then indicatorConstLp 2 hs hf (1 : ℂ) else 0

private theorem rectangleLeg_ae (a : Component) {s : Set Space3} (hs : MeasurableSet s)
    (hf : volume s ≠ ∞) :
    ∀ᵐ k ∂volume, ∀ b, positionAmp (rectangleLeg a hs hf) k b =
      if b = a then s.indicator (1 : Space3 → ℂ) k else 0 := by
  apply ae_all_iff.mpr
  intro b
  by_cases h : b = a
  · subst b
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hf) (c := (1 : ℂ))]
      with k hk
    by_cases hm : k ∈ s <;> simpa [rectangleLeg, positionAmp, hm] using hk
  · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Space3)] with k hk
    simp [rectangleLeg, positionAmp, h]

private theorem rectangle_integral_eq_zero {n : ℕ} (v : PositionSector n)
    (hv : ∀ f : Fin n → positionHilbert.E, ⟪productWave f, v⟫_ℂ = 0)
    (a : Spins n) (s : Fin n → Set Space3) (hs : ∀ j, MeasurableSet (s j))
    (hf : ∀ j, volume (s j) ≠ ∞) :
    ∫ k in Set.univ.pi s, sectorRep v k a = 0 := by
  let f (j : Fin n) := rectangleLeg (a j) (hs j) (hf j)
  have hInner := hv f
  rw [← sectorInner_rep] at hInner
  have hProd : sectorRep (productWave f) =ᵐ[volume] productSector (positionAmp ∘ f) :=
    ambientWave_rep _ (product_mem_of_memLp (fun j b => Lp.memLp (f j b)))
  have hLeg (j : Fin n) : ∀ᵐ k : Shell n ∂volume, ∀ b, positionAmp (f j) (k j) b =
      if b = a j then (s j).indicator (1 : Space3 → ℂ) (k j) else 0 :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) j).ae
      (rectangleLeg_ae (a j) (hs j) (hf j))
  rw [← integral_indicator (MeasurableSet.univ_pi hs), ← hInner, sectorInner]
  apply integral_congr_ae
  filter_upwards [hProd, ae_all_iff.mpr hLeg] with k hp hLeg
  have hCoeff (b : Spins n) : productSector (positionAmp ∘ f) k b =
      if b = a then (Set.univ.pi s).indicator (1 : Shell n → ℂ) k else 0 := by
    simp only [productSector, Function.comp_apply, hLeg]
    by_cases h : b = a
    · subst b
      simpa only [ite_true, Finset.coe_univ] using
        (Set.indicator_pi_one_apply (M₀ := ℂ) Finset.univ s k).symm
    · obtain ⟨j, hj⟩ : ∃ j, b j ≠ a j := by
        by_contra! hEq
        exact h (funext hEq)
      rw [ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  rw [hp]
  by_cases hk : k ∈ Set.univ.pi s
  · simp [hCoeff, hk]
  · simp [hCoeff, hk]

/-- Ordered products of unrestricted position waves span a dense subspace of the
whole product Lebesgue space, including all spin slots. -/
theorem productWave_total (n : ℕ) :
    Total (fun f : Fin n → positionHilbert.E => productWave f) := by
  rw [totalSpan, Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  have hOrth (f : Fin n → positionHilbert.E) : ⟪productWave f, v⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨f, rfl⟩))
  have hLocal (a : Spins n) (m : Fin n → ℕ) :
      ∀ᵐ k : Shell n ∂volume, k ∈ Set.univ.pi (fun j => Metric.closedBall 0 (m j)) →
        sectorRep v k a = 0 := by
    let s (j : Fin n) : Set Space3 := Metric.closedBall 0 (m j)
    let B : Set (Shell n) := Set.univ.pi s
    have hs (j : Fin n) : MeasurableSet (s j) := measurableSet_closedBall
    have hB : MeasurableSet B := MeasurableSet.univ_pi hs
    have hFinite : volume B < ∞ := by
      rw [show B = Set.univ.pi s from rfl, volume_pi_pi]
      exact ENNReal.prod_lt_top fun _ _ => measure_closedBall_lt_top
    have : IsFiniteMeasure ((volume : Measure (Shell n)).restrict B) :=
      ⟨by simpa using hFinite⟩
    apply (ae_restrict_iff' hB).1
    have hInt : Integrable (fun k => sectorRep v k a) ((volume : Measure (Shell n)).restrict B) :=
      ((sectorRep_memLp v a).restrict B).integrable (by norm_num)
    apply ae_zero_of_rectangles hInt
    intro t ht
    rw [Measure.restrict_restrict (MeasurableSet.univ_pi ht)]
    change ∫ k in (Set.univ.pi t) ∩ (Set.univ.pi s), sectorRep v k a = 0
    rw [← Set.pi_inter_distrib]
    exact rectangle_integral_eq_zero v hOrth a (fun j => t j ∩ s j)
      (fun j => (ht j).inter (hs j)) fun j =>
        ((measure_mono Set.inter_subset_right).trans_lt
          (measure_closedBall_lt_top (μ := (volume : Measure Space3)))).ne
  apply ambient_eq
  filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (hLocal a)),
    Lp.coeFn_zero (E := EuclideanSpace ℂ (Spins n)) (p := 2) (μ := (volume : Measure (Shell n)))]
    with k hk hz
  have hZero : sectorRep (0 : PositionSector n) k = 0 := congrArg WithLp.ofLp hz
  rw [hZero]
  funext a
  choose m hm using (fun j => exists_nat_ge ‖k j‖)
  exact hk a m fun j _ => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hm j

private theorem equivalence_exists (n : ℕ) :
    ∃ U : PositionSector n ≃ₗᵢ[ℂ] (model.carrier n).E,
      ∀ f, U (productWave f) = orderedProduct model n f vacuum := by
  apply totalEquiv (productWave_total n) (vacuumProduct_total n)
  ext f g
  rw [Matrix.gram_apply, Matrix.gram_apply, productWave_inner, orderedProduct_inner,
    inner_self_eq_norm_sq_to_K, vacuum_norm]
  simp

/-- The whole position space is unitarily identified with the chosen ordered tensor space. -/
def equivalence (n : ℕ) : PositionSector n ≃ₗᵢ[ℂ] (model.carrier n).E :=
  (equivalence_exists n).choose

theorem equivalence_productWave (n : ℕ) (f : Fin n → positionHilbert.E) :
    equivalence n (productWave f) = orderedProduct model n f vacuum :=
  (equivalence_exists n).choose_spec f

/-- The already constructed closed-band isometry is the restriction of the
onto position-space equivalence. -/
theorem equivalence_eq_positionIsometry (B : Band) (n : ℕ) (v : positionClosure B n) :
    equivalence n (v : PositionSector n) = positionIsometry B model n vacuum vacuum_norm v := by
  refine isClosed_property (denseSynthesis_dense B n) (p := fun u : positionClosure B n =>
    equivalence n (u : PositionSector n) = positionIsometry B model n vacuum vacuum_norm u)
    ?_ ?_ v
  · apply isClosed_eq <;> fun_prop
  · intro q
    rw [positionIsometry_synthesis]
    change equivalence n (positionSynthesis B n q) = tensorSynthesis B model n vacuum q
    simp only [positionSynthesis, tensorSynthesis, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, map_smul, equivalence_productWave]

end QG.Scalar.Binding.PressureFillingPositionTensorModel
