import QG.Scalar.Measurements.Stations.InteriorFits
import Mathlib.Data.Fintype.Vector

/-! Compact parameter derivative bounds for the physical interior jets and marks. -/

noncomputable section

open Set
open scoped Classical ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations

set_option autoImplicit false

/-- The ambient derivative in the parameter alone exists on every slice
and is continuous jointly in the parameter and observation point. -/
structure ParameterDerivativeOn {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set Param) (V : Set X) (F : Param → X → E) : Prop where
  differentiable : ∀ θ ∈ S, ∀ p ∈ V, DifferentiableAt ℝ (fun y => F y p) θ
  continuous : ContinuousOn (fun q : Param × X => fderiv ℝ (fun y => F y q.2) q.1) (S ×ˢ V)

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H}

private theorem exists_slice_lipschitz {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set X} (hV : IsCompact V) {F : Param → X → E} (hF : ParameterDerivativeOn P.box V F) :
    ∃ A ≥ (0 : ℝ), ∀ (β y : P.box), ∀ p ∈ V, ‖F y.val p - F β.val p‖ ≤ A * ‖y.val - β.val‖ := by
  have hCompact : IsCompact P.box := isCompact_closedBall P.center P.radius
  obtain ⟨A, hA⟩ := (hCompact.prod hV).exists_bound_of_continuousOn hF.continuous
  refine ⟨max A 0, le_max_right _ _, fun β y p hp => ?_⟩
  exact (convex_closedBall P.center P.radius).norm_image_sub_le_of_norm_fderiv_le
    (fun θ hθ => hF.differentiable θ hθ p hp)
    (fun θ hθ => (hA (θ, p) ⟨hθ, hp⟩).trans (le_max_left _ _)) β.property y.property

private theorem exists_finite_slice_lipschitz {ι X E : Type*} [Fintype ι] [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set X} (hV : IsCompact V)
    {F : ι → Param → X → E} (hF : ∀ i, ParameterDerivativeOn P.box V (F i)) :
    ∃ A ≥ (0 : ℝ), ∀ i (β y : P.box), ∀ p ∈ V,
      ‖F i y.val p - F i β.val p‖ ≤ A * ‖y.val - β.val‖ := by
  choose A hA hLip using fun i => exists_slice_lipschitz hV (hF i)
  refine ⟨∑ i, A i, Finset.sum_nonneg (fun i _ => hA i), fun i β y p hp => ?_⟩
  exact (hLip i β y p hp).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ => hA k) (Finset.mem_univ i)) (norm_nonneg _))

private abbrev JetWords (j : ℕ) := Σ n : Fin (j + 1), List.Vector Index n.val

private theorem jetWords_length {j : ℕ} (w : JetWords j) : w.2.val.length ≤ j := by
  rw [w.2.property]
  exact Nat.le_of_lt_succ w.1.isLt

private def toJetWords {j : ℕ} (js : List Index) (h : js.length ≤ j) : JetWords j :=
  ⟨⟨js.length, Nat.lt_succ_of_le h⟩, ⟨js, rfl⟩⟩

/-- Compact parameter derivative bounds for the finite jet lists can
be combined with a separate uniform Lipschitz estimate for the marks. -/
theorem exists_interiorLipschitz_of_jet_derivatives {K : Set Four} {j : ℕ} {A₃ : ℝ}
    (hK : IsCompact K)
    (hScalar : ∀ js : List Index, js.length ≤ j →
      ParameterDerivativeOn P.box K (fun θ => jet4 (P.D θ).field js))
    (hMetric : ∀ js : List Index, js.length ≤ j → ∀ i k : Index,
      ParameterDerivativeOn P.box K (fun θ => jet4 (fun p => (P.D θ).g p i k) js))
    (hMarks : ∀ (β y : P.box), ∀ v ∈ Icc (0 : ℝ) 1,
      ‖marks P y v - marks P β v‖ ≤ A₃ * ‖y.val - β.val‖) :
    ∃ A, InteriorLipschitz P K j A := by
  let F (l : JetWords j) (θ : Param) := jet4 (P.D θ).field l.2.val
  let G (a : JetWords j × Index × Index) (θ : Param) :=
    jet4 (fun p => (P.D θ).g p a.2.1 a.2.2) a.1.2.val
  obtain ⟨A₁, hA₁, hF⟩ := exists_finite_slice_lipschitz (F := F) hK
    (fun l => hScalar l.2.val (jetWords_length l))
  obtain ⟨A₂, _, hG⟩ := exists_finite_slice_lipschitz (F := G) hK
    (fun a => hMetric a.1.2.val (jetWords_length a.1) a.2.1 a.2.2)
  refine ⟨max A₁ (max A₂ A₃), ⟨hA₁.trans (le_max_left _ _), ?_, ?_, ?_⟩⟩
  · intro β y p hp js hjs
    rw [abs_sub_comm]
    have hJet := hF (toJetWords js hjs) β y p hp
    exact (by simpa only [F, toJetWords, Real.norm_eq_abs] using hJet :
      |jet4 (P.D y.val).field js p - jet4 (P.D β.val).field js p| ≤ A₁ * ‖y.val - β.val‖).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · intro β y p hp js hjs i k
    rw [abs_sub_comm]
    have hJet := hG (toJetWords js hjs, i, k) β y p hp
    exact (by simpa only [G, toJetWords, Real.norm_eq_abs] using hJet :
      |jet4 (fun p => (P.D y.val).g p i k) js p -
        jet4 (fun p => (P.D β.val).g p i k) js p| ≤ A₂ * ‖y.val - β.val‖).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  · intro β y v hv
    exact (hMarks β y v hv).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))

/-- With a fixed accuracy allowance cap, the interior RMS constant is
uniform in the pilot count, scale, design, parameter and occupied state. -/
theorem exists_fitsInterior_of_lipschitz {K U : Set Four} {j : ℕ} {A : ℝ}
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hScalar : ∀ θ : P.box, ContDiffOn ℝ j (P.D θ.val).field U)
    (hMetric : ∀ (θ : P.box) (i k : Index), ContDiffOn ℝ j (fun p => (P.D θ.val).g p i k) U)
    (hA : InteriorLipschitz P K j A) (C : ℝ) :
    ∃ B > (0 : ℝ), ∀ {N : ℕ} {L C' : ℝ} (T : PilotPlan w P N L C') (β : P.box)
      (σ : State x.H), C' ≤ C → Accuracy T β σ →
        fitsInterior T σ β K j (B * (N : ℝ)^(-4 : ℤ)) := by
  let D := 17 * A * max C 0
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (by norm_num) hA.nonneg) (le_max_right _ _)
  refine ⟨D + 1, by linarith, fun {N L C'} T β σ hC hAccuracy => ?_⟩
  have hu : 0 ≤ (N : ℝ)^(-4 : ℤ) := zpow_nonneg (Nat.cast_nonneg N) _
  have hA₀ : 0 ≤ 17 * A := mul_nonneg (by norm_num) hA.nonneg
  have hAllowance : 17 * A * C' ≤ D :=
    mul_le_mul_of_nonneg_left (hC.trans (le_max_left _ _)) hA₀
  have hBound : 17 * A * C' ≤ D + 1 := hAllowance.trans (by linarith)
  obtain ⟨E, hE, hPoint⟩ :=
    fitsInterior_of_accuracy T β σ hU hKU hScalar hMetric hA hAccuracy
  exact ⟨E, hE.trans (mul_le_mul_of_nonneg_right hBound hu), hPoint⟩

end QG.Scalar.Measurements.Stations
