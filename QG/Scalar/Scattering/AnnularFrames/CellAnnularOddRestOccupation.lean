import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCommon
import QG.Scalar.Scattering.AnnularFrames.CellAnnularOccupationRestMate
import QG.Scalar.Scattering.AnnularFrames.CellAnnularOccupationRestMeasurable

/-! The closed odd-particle-number subspaces of the physical occupation sum. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel QG.Scalar.Binding

open private lpTwoIsometryEquiv from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCommon
open private norm_lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle
open private separable_fixedTotalOccupationSum from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupation

set_option maxHeartbeats 900000

private abbrev UnitRestSum := FixedTotalOccupationSum (1, 0) unitOccupationTotal_future

/-- All physical occupations of odd particle number, starting at particle count
`first`. All screened tensor and scalar coefficients are retained. -/
def oddRestOccupation (first : ℕ) : Submodule ℂ UnitRestSum where
  carrier := {f | ∀ n, ¬ (first ≤ 2+n ∧ Odd (2+n)) → f n = 0}
  zero_mem' _ _ := rfl
  add_mem' {f g} hf hg n hn := by
    change f n + g n = 0
    rw [hf n hn, hg n hn, zero_add]
  smul_mem' c f hf n hn := by
    change c • f n = 0
    rw [hf n hn, smul_zero]

theorem isClosed_oddRestOccupation (first : ℕ) :
    IsClosed (oddRestOccupation first : Set UnitRestSum) := by
  let E (n : ℕ) := (fixedTotalOccupationHilbert n (1, 0) unitOccupationTotal_future).E
  change IsClosed {f : UnitRestSum | ∀ n, ¬ (first ≤ 2+n ∧ Odd (2+n)) → f n = 0}
  simp only [← Set.iInter_ofPred]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_eq (lp.evalCLM ℂ E 2 n).continuous continuous_const

instance oddRestOccupationComplete (first : ℕ) : CompleteSpace (oddRestOccupation first) :=
  (isClosed_oddRestOccupation first).completeSpace_coe

instance oddRestOccupationSecondCountable (first : ℕ) :
    SecondCountableTopology (oddRestOccupation first) := by
  let : TopologicalSpace.SeparableSpace UnitRestSum :=
    separable_fixedTotalOccupationSum (1, 0) unitOccupationTotal_future
  infer_instance

instance oddRestOccupationMeasurable (first : ℕ) : MeasurableSpace (oddRestOccupation first) := borel _
instance oddRestOccupationBorel (first : ℕ) : BorelSpace (oddRestOccupation first) := ⟨rfl⟩

private def unitRestSumRotation (g : VacancySO3) : UnitRestSum ≃ₗᵢ[ℂ] UnitRestSum :=
  lpTwoIsometryEquiv (fun n => restOccupationRotation n g)

private theorem unitRestSumRotation_apply (g : VacancySO3) (u : UnitRestSum) (n : ℕ) :
    unitRestSumRotation g u n = restOccupationRotation n g (u n) := rfl

private theorem unitRestSumRotation_symm_apply (g : VacancySO3) (u : UnitRestSum) (n : ℕ) :
    (unitRestSumRotation g).symm u n = (restOccupationRotation n g).symm (u n) := rfl

/-- Proper rotations on the whole odd-number subspace of the unit-rest sum. -/
def oddRestRotation (first : ℕ) (g : VacancySO3) :
    oddRestOccupation first ≃ₗᵢ[ℂ] oddRestOccupation first :=
  LinearIsometryEquiv.submoduleMap (oddRestOccupation first) (unitRestSumRotation g) |>.trans
    (LinearIsometryEquiv.ofEq _ _ (by
      ext f
      constructor
      · rintro ⟨u, hu, rfl⟩ n hn
        change unitRestSumRotation g u n = 0
        rw [unitRestSumRotation_apply, hu n hn]
        exact (restOccupationRotation n g).map_zero
      · intro hf
        refine ⟨(unitRestSumRotation g).symm f, fun n hn => ?_, (unitRestSumRotation g).apply_symm_apply f⟩
        rw [unitRestSumRotation_symm_apply, hf n hn]
        exact (restOccupationRotation n g).symm.map_zero))

theorem oddRestRotation_apply (first : ℕ) (g : VacancySO3) (u : oddRestOccupation first) (n : ℕ) :
    (oddRestRotation first g u).val n = restOccupationRotation n g (u.val n) := rfl

theorem oddRestRotation_mul (first : ℕ) (g h : VacancySO3) (u : oddRestOccupation first) :
    oddRestRotation first (g*h) u = oddRestRotation first g (oddRestRotation first h u) := by
  apply Subtype.ext
  apply lp.ext
  funext n
  simp only [oddRestRotation_apply]
  exact restOccupationRotation_mul n g h (u.val n)

theorem measurable_oddRestRotation (first : ℕ) (u : oddRestOccupation first) :
    Measurable (fun g : VacancySO3 => oddRestRotation first g u) := by
  let E (n : ℕ) := (fixedTotalOccupationHilbert n (1, 0) unitOccupationTotal_future).E
  let : MeasurableSpace (lp E 2) := borel _
  let : BorelSpace (lp E 2) := ⟨rfl⟩
  let : TopologicalSpace.SeparableSpace (lp E 2) :=
    separable_fixedTotalOccupationSum (1, 0) unitOccupationTotal_future
  have he : Topology.IsClosedEmbedding (Subtype.val : oddRestOccupation first → lp E 2) :=
    Topology.IsClosedEmbedding.subtypeVal (isClosed_oddRestOccupation first)
  apply he.measurableEmbedding.measurable_comp_iff.mp
  change Measurable (fun g : VacancySO3 => ((oddRestRotation first g u).val : lp E 2))
  apply measurable_of_tendsto_metrizable
    (f := fun k (g : VacancySO3) => ∑ n ∈ Finset.range k,
      lp.single (E := E) 2 n (restOccupationRotation n g (u.val n)))
  · intro k
    apply Finset.measurable_sum
    intro n _
    let : MeasurableSpace (E n) := restOccupationMeasurable n
    let : BorelSpace (E n) := restOccupationBorel n
    exact (lp.singleContinuousLinearMap ℂ E 2 n).continuous.measurable.comp
      (measurable_restOccupationRotation n (u.val n))
  · apply tendsto_pi_nhds.mpr
    intro g
    simpa only [oddRestRotation_apply] using
      (lp.hasSum_single ENNReal.ofNat_ne_top (oddRestRotation first g u).val).tendsto_sum_nat

private def unitRestSumMate : UnitRestSum →ₛₗᵢ[starRingEnd ℂ] UnitRestSum where
  toFun u := ⟨fun n => restOccupationMate n (u n), (lp.memℓp u).mono' fun n =>
    ((restOccupationMate n).norm_map _).le⟩
  map_add' x y := lp.ext (funext fun n => (restOccupationMate n).map_add (x n) (y n))
  map_smul' c x := lp.ext (funext fun n => (restOccupationMate n).map_smulₛₗ c (x n))
  norm_map' u := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [norm_lp_sq, norm_lp_sq u]
    exact tsum_congr fun n => congrArg (fun r : ℝ => r^2) ((restOccupationMate n).norm_map (u n)))

private theorem unitRestSumMate_apply (u : UnitRestSum) (n : ℕ) :
    unitRestSumMate u n = restOccupationMate n (u n) := rfl

private def oddRestMateMap (first : ℕ) :
    oddRestOccupation first →ₛₗᵢ[starRingEnd ℂ] oddRestOccupation first where
  toFun u := ⟨unitRestSumMate u.val, fun n hn => by
    rw [unitRestSumMate_apply, u.property n hn]
    exact (restOccupationMate n).map_zero⟩
  map_add' x y := Subtype.ext (unitRestSumMate.map_add x.val y.val)
  map_smul' c x := Subtype.ext (unitRestSumMate.map_smulₛₗ c x.val)
  norm_map' x := unitRestSumMate.norm_map x.val

private theorem oddRestMateMap_involutive (first : ℕ) :
    Involutive (oddRestMateMap first) :=
  fun u => Subtype.ext (lp.ext (funext fun n => restOccupationMate_involutive n (u.val n)))

/-- Conjugated momentum reversal on the full odd-number rest fibre. -/
def oddRestMate (first : ℕ) : oddRestOccupation first ≃ₗᵢ⋆[ℂ] oddRestOccupation first :=
  LinearIsometryEquiv.ofSurjective (oddRestMateMap first) (oddRestMateMap_involutive first).surjective

theorem oddRestMate_apply (first : ℕ) (u : oddRestOccupation first) (n : ℕ) :
    (oddRestMate first u).val n = restOccupationMate n (u.val n) := rfl

theorem oddRestMate_involutive (first : ℕ) : Involutive (oddRestMate first) :=
  oddRestMateMap_involutive first

theorem oddRestMate_commutes (first : ℕ) (g : VacancySO3) :
    Function.Commute (oddRestMate first) (oddRestRotation first g) := by
  intro u
  apply Subtype.ext
  apply lp.ext
  funext n
  rw [oddRestMate_apply, oddRestRotation_apply, oddRestRotation_apply, oddRestMate_apply]
  exact restOccupationMate_commutes n g (u.val n)

end QG.Scalar.Scattering.AnnularFrame
