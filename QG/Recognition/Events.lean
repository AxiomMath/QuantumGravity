import QG.Recognition.Transfer

/-! Event projections from scalar laws on a total family. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

open Finsupp

variable {X A ι : Type} [MeasurableSpace X] {H : Hilbert} {x y : ι → H.E}

def ind (s : Set X) : X → ℂ := s.indicator 1

theorem indBB {s : Set X} (hs : MeasurableSet s) : IsBoundedBorel (ind s) := bbInd hs bbOne

omit [MeasurableSpace X] in
@[simp] theorem starInd (s : Set X) : star (ind s) = ind s := by
  ext x
  by_cases h : x ∈ s <;> simp [ind, h]

omit [MeasurableSpace X] in
@[simp] theorem mulInd (s t : Set X) : ind s * ind t = ind (s ∩ t) := by
  ext x
  by_cases h : x ∈ s <;> by_cases k : x ∈ t <;> simp [ind, h, k]

omit [MeasurableSpace X] in
@[simp] theorem indUniv : ind (Set.univ : Set X) = 1 := by simp [ind]

omit [MeasurableSpace X] in
@[simp] theorem indEmpty : ind (∅ : Set X) = 0 := by ext; simp [ind]

theorem indIntegral (μ : Measure X) {s : Set X} (hs : MeasurableSet s) :
    (∫ p, ind s p ∂μ) = (μ.real s : ℂ) := by
  rw [ind, integral_indicator hs, show (1 : X → ℂ) = (fun _ => 1) from rfl,
    setIntegral_const, Complex.real_smul, mul_one]

theorem innerProjection (u v : H.E) (h : ⟪v, v⟫_ℂ = ⟪u, v⟫_ℂ) : ‖v‖ ≤ ‖u‖ := by
  have hn : ‖v‖ * ‖v‖ ≤ ‖u‖ * ‖v‖ := by
    have hb := norm_inner_le_norm (𝕜 := ℂ) u v
    rwa [← h, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_norm, sq] at hb
  by_cases hv : ‖v‖ = 0
  · rw [hv]; exact norm_nonneg _
  exact le_of_mul_le_mul_right hn (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))

theorem extendProjection (hx : Total x)
    (hy : ∀ i j, ⟪y i, y j⟫_ℂ = ⟪x i, y j⟫_ℂ) :
    ∃ T : Op H, ∀ i, T (x i) = y i := by
  have hb (f : ι →₀ ℂ) : ‖linearCombination ℂ y f‖ ≤ 1 * ‖linearCombination ℂ x f‖ := by
    rw [one_mul]
    apply innerProjection
    simp only [linearCombination_apply, Finsupp.sum, sum_inner, inner_smul_left, inner_sum,
      inner_smul_right, hy]
  refine ⟨(linearCombination ℂ y).extendOfNorm (linearCombination ℂ x), ?_⟩
  intro i
  simpa only [linearCombination_single, one_smul] using
    LinearMap.extendOfNorm_eq hx ⟨1, hb⟩ (single i 1)

structure Events (H : Hilbert) (X : Type) [MeasurableSpace X] where
  P : Set X → Op H
  unit : P Set.univ = 1
  symm : ∀ s, MeasurableSet s → IsSelfAdjoint (P s)
  inter : ∀ s t, MeasurableSet s → MeasurableSet t → P (s ∩ t) = P s * P t

variable {F : TestsL2 X A} {R : Action F H} {μ : ι → Measure X}

theorem projectionEvents (hx : Total x) (h : ∀ i, Represents R (x i) (μ i)) :
    ∃ E : Events H X, ∀ s, MeasurableSet s → ∀ i, E.P s (x i) = (h i).vec (ind s) := by
  have hm {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) (i j : ι) :
      ⟪(h i).vec (ind s), (h j).vec (ind t)⟫_ℂ = ⟪x i, (h j).vec (ind (s ∩ t))⟫_ℂ := by
    rw [(h i).transfer (h j) (indBB hs) (indBB ht), starInd, mulInd]
  have he (s : Set X) : ∃ T : Op H, MeasurableSet s → ∀ i, T (x i) = (h i).vec (ind s) := by
    by_cases hs : MeasurableSet s
    · obtain ⟨T, hT⟩ := extendProjection hx (y := fun i => (h i).vec (ind s))
        (by intro i j; rw [hm hs hs, Set.inter_self])
      exact ⟨T, fun _ => hT⟩
    exact ⟨0, fun hs' => False.elim (hs hs')⟩
  choose P hp using he
  have hu : P Set.univ = 1 := by
    apply onTotal hx
    intro i
    rw [hp _ MeasurableSet.univ, indUniv, (h i).one, one_apply_eq_self]
  have hint (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      P (s ∩ t) = (P s).adjoint * P t := by
    apply onTotal hx
    intro j
    apply eqByTotal hx
    intro i
    change _ = ⟪x i, (P s).adjoint (P t (x j))⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, hp s hs, hp t ht, hm hs ht,
      hp _ (hs.inter ht)]
  have hs (s : Set X) (ms : MeasurableSet s) : (P s).adjoint = P s := by
    simpa [hu] using (hint s _ ms MeasurableSet.univ).symm
  refine ⟨⟨P, hu, fun s ms => (ContinuousLinearMap.isSelfAdjoint_iff').mpr (hs s ms), ?_⟩, hp⟩
  intro s t ms mt
  rw [hint s t ms mt, hs s ms]

variable (E : Events H X) {s t : Set X}

theorem Events.flip (hs : MeasurableSet s) (v w : H.E) :
    ⟪E.P s v, w⟫_ℂ = ⟪v, E.P s w⟫_ℂ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (E.symm _ hs)) v w

theorem Events.pair (hs : MeasurableSet s) (ht : MeasurableSet t) (v w : H.E) :
    ⟪E.P s v, E.P t w⟫_ℂ = ⟪v, E.P (s ∩ t) w⟫_ℂ := by
  rw [E.flip hs, E.inter _ _ hs ht]
  rfl

theorem Events.self (hs : MeasurableSet s) (v : H.E) :
    ⟪E.P s v, E.P s v⟫_ℂ = ⟪v, E.P s v⟫_ℂ := by rw [E.pair hs hs, Set.inter_self]

theorem Events.contract (hs : MeasurableSet s) (v : H.E) :
    ‖E.P s v‖ ≤ ‖v‖ := innerProjection _ _ (E.self hs _)

theorem Events.expect (hs : MeasurableSet s) (v : H.E) :
    ⟪v, E.P s v⟫_ℂ = (↑(‖E.P s v‖ ^ 2) : ℂ) := by
  rw [← E.self hs, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

end QG.Recognition
