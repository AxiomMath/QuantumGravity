import QG.Scalar.Scattering.Trees.Vertices.FastFiveTree
import QG.Scalar.Scattering.Trees.Vertices.FastFiveBoost
import QG.Scalar.Scattering.Trees.Vertices.FastFiveMargin
import QG.Scalar.Scattering.Collision.Generators.BlockMeasurable

/-! Positive rest fractions persist through a change of log mass.
The band with index zero contains the whole surviving kernel.
The first power of the mass in the compensated marginal gives the
third power after cutting at the energy of the unchanged column. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace QG.Scalar.Scattering
open ScalarModel hiding block
open Canonical.ActiveBands

theorem exists_fastFive_lab_bound (c : Constants) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : CollisionData) (p : Shell 2) (q : Shell 3),
      total p = total q → (∀ a, δ ≤ markedRho p q a) →
      ∀ (i : Spins 2) (j : Spins 3), (∀ a, i a = sc) → (∀ a, j a ≠ sc) →
        ‖ordinaryBlock A c p q i j‖ ≤ K * invariantMass (total p)^2 :=
  fastFive_boost_bound c hδ hd (exists_fastFive_rest_bound c hδ hd)

/-- The marked slots are zero individually, before weighting by
the angular bands, even at nonconserving exterior momenta. -/
theorem fastFive_bands (A : CollisionData) (c : Constants) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ (p : Shell 2) (q : Shell 3),
      invariantMass (total p) ∈ Ioc 0 m₀ → (∀ a, δ ≤ markedRho p q a) →
      ∀ (i : Spins 2) (j : Spins 3), (∀ a, j a ≠ sc) →
        prescribedBlock A c true 2 3 p q i j = ordinaryBlock A c p q i j ∧
        ∀ d n, block d A c n 2 3 p q i j =
          if n = 0 then ordinaryBlock A c p q i j else 0 := by
  obtain ⟨m₀,hm,h⟩ := fastFive_mark_zero_all A c hδ
  refine ⟨m₀,hm,fun p q hp hq i j hj => ?_⟩
  obtain ⟨hmark,hweighted⟩ := h p q hp hq i j hj
  constructor
  · simp [prescribedBlock, hmark]
  intro d n
  cases n with
  | zero => rfl
  | succ n =>
    rw [block]
    split <;> simp [originalLaw, otherLaw, hweighted]

def fastFiveCut (A : CollisionData) (c : Constants) (δ E : ℝ) : KernelRS 2 3 :=
  fun p q i j =>
    if (∀ a, i a = sc) ∧ (∀ a, j a ≠ sc) ∧ invariantMass (total p) ≤ E ∧
        ∀ a, δ ≤ markedRho p q a then ordinaryBlock A c p q i j else 0

theorem measurable_fastFiveCut (A : CollisionData) (c : Constants) (δ E : ℝ)
    (i : Spins 2) (j : Spins 3) :
    Measurable (fun z : Shell 2 × Shell 3 => fastFiveCut A c δ E z.1 z.2 i j) := by
  have hmass : Measurable (fun z : Shell 2 × Shell 3 => invariantMass (total z.1)) := by
    unfold invariantMass total minkowski nullVec
    fun_prop
  have hrho (a : Fin 3) : Measurable (fun z : Shell 2 × Shell 3 => markedRho z.1 z.2 a) := by
    unfold markedRho
    refine Measurable.div ?_ (hmass.pow_const _)
    unfold minkowski total nullVec
    fun_prop
  unfold fastFiveCut
  refine Measurable.ite ?_ (measurable_ordinaryBlock A c i j) measurable_const
  have hconst (p : Prop) : MeasurableSet {_z : Shell 2 × Shell 3 | p} := by
    by_cases h : p <;> simp [h]
  simp only [ofPred_and, ofPred_forall]
  refine (MeasurableSet.iInter fun _ => hconst _).inter
    ((MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => hconst False).inter
      ((measurableSet_le hmass measurable_const).inter (MeasurableSet.iInter fun a =>
        measurableSet_le measurable_const (hrho a))))

theorem exists_fastFiveCut_bound (c : Constants) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : CollisionData) (E : ℝ), 0 ≤ E →
      ∀ (p : Shell 2) (q : Shell 3), total p = total q → ∀ i j,
        ‖fastFiveCut A c δ E p q i j‖ * invariantMass (total p) ≤ K * E^3 := by
  obtain ⟨K,hK,h⟩ := exists_fastFive_lab_bound c hδ hd
  refine ⟨K,hK,fun A E hE p q ht i j => ?_⟩
  have hm : 0 ≤ invariantMass (total p) := Real.sqrt_nonneg _
  unfold fastFiveCut
  split
  · next hc =>
    calc
      _ ≤ (K * invariantMass (total p)^2) * invariantMass (total p) :=
        mul_le_mul_of_nonneg_right (h A p q ht hc.2.2.2 i j hc.1 hc.2.1) hm
      _ = K * invariantMass (total p)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hc.2.2.1 _) hK
  · rw [norm_zero,zero_mul]
    positivity

end QG.Scalar.Scattering
