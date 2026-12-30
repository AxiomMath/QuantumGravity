import QG.Scalar.Measurements.Survey.Estimation.SurveyAccuracy

/-! From uniform parameter estimates to interior fits on the occupied pilot law. -/

noncomputable section

open Filter Set
open scoped Classical ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations

set_option autoImplicit false

private theorem jet4_contDiffOn {U : Set Four} (hU : IsOpen U) {f : Function4}
    (js : List Index) (m : ℕ) (hf : ContDiffOn ℝ (m + js.length : ℕ) f U) :
    ContDiffOn ℝ m (jet4 f js) U := by
  induction js generalizing m with
  | nil => simpa only [jet4, List.foldr_nil, List.length_nil, add_zero] using hf
  | cons i js ih =>
    have hs : m + 1 + js.length = m + (i :: js).length := by
      simp only [List.length_cons]
      omega
    have hj : ContDiffOn ℝ (m + 1 : ℕ) (jet4 f js) U := ih (m + 1) (by rwa [hs])
    exact (hj.fderiv_of_isOpen hU (by simp only [Nat.cast_succ, le_refl])).clm_apply
      contDiffOn_const

/-- In an open spacetime region an ordered jet of a difference is the
difference of the two jets, using only the regularity through its order. -/
theorem jet4_sub_of_contDiffOn {U : Set Four} (hU : IsOpen U) {f g : Function4}
    (js : List Index) (hf : ContDiffOn ℝ (js.length : ℕ) f U)
    (hg : ContDiffOn ℝ (js.length : ℕ) g U) :
    EqOn (jet4 (f - g) js) (jet4 f js - jet4 g js) U := by
  induction js with
  | nil => intro p _; rfl
  | cons i js ih =>
    have hle : (js.length : ℕ∞ω) ≤ ((i :: js).length : ℕ∞ω) := by
      exact_mod_cast Nat.le_succ js.length
    intro p hp
    have he : jet4 (f - g) js =ᶠ[𝓝 p] jet4 f js - jet4 g js :=
      (show ∀ᶠ q in 𝓝 p, q ∈ U from hU.mem_nhds hp).mono fun q hq =>
        ih (hf.of_le hle) (hg.of_le hle) hq
    have hDiff {a : Function4} (ha : ContDiffOn ℝ ((i :: js).length : ℕ) a U) :
        DifferentiableAt ℝ (jet4 a js) p := by
      have h := jet4_contDiffOn hU js 1 (by simpa only [List.length_cons, Nat.add_comm] using ha)
      exact (h.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
    change d4 (jet4 (f - g) js) i p = d4 (jet4 f js) i p - d4 (jet4 g js) i p
    rw [d4, he.fderiv_eq, fderiv_sub (hDiff hf) (hDiff hg)]
    rfl

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {L C : ℝ}

/-- One parameter Lipschitz bound for each measured jet and the normalized
mark, with the maximum norm on the prior parameters. -/
structure InteriorLipschitz (P : Prior e χ b H) (K : Set Four) (j : ℕ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  scalar : ∀ (β y : P.box) (p : Four), p ∈ K → ∀ js : List Index, js.length ≤ j →
    |jet4 (P.D β.val).field js p - jet4 (P.D y.val).field js p| ≤ A * ‖y.val - β.val‖
  metric : ∀ (β y : P.box) (p : Four), p ∈ K → ∀ js : List Index, js.length ≤ j → ∀ i k : Index,
    |jet4 (fun q => (P.D β.val).g q i k) js p -
      jet4 (fun q => (P.D y.val).g q i k) js p| ≤ A * ‖y.val - β.val‖
  mark : ∀ (β y : P.box), ∀ v ∈ Icc (0 : ℝ) 1,
    ‖marks P y v - marks P β v‖ ≤ A * ‖y.val - β.val‖

private theorem rms_mul (T : PilotPlan w P N L C) (σ : State x.H)
    (f : P.box → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    T.rms σ (fun y => a * f y) = a * T.rms σ f := by
  unfold PilotPlan.rms
  simp only [mul_pow, mul_left_comm (T.probability σ _), ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

/-- Use the same parameter-distance majorant for the scalar and all
sixteen metric coefficients, and for the normalized marks. -/
theorem fitsInterior_of_parameter_rms (T : PilotPlan w P N L C) (β : P.box) (σ : State x.H)
    {K U : Set Four} {j : ℕ} {A B : ℝ} (hU : IsOpen U) (hKU : K ⊆ U)
    (hScalar : ∀ θ : P.box, ContDiffOn ℝ j (P.D θ.val).field U)
    (hMetric : ∀ (θ : P.box) (i k : Index), ContDiffOn ℝ j (fun p => (P.D θ.val).g p i k) U)
    (hLip : InteriorLipschitz P K j A)
    (hRms : T.rms σ (fun y => ‖y.val - β.val‖) ≤ B * (N : ℝ)^(-4 : ℤ)) :
    fitsInterior T σ β K j ((17 * A * B) * (N : ℝ)^(-4 : ℤ)) := by
  have hA : 0 ≤ 17 * A := mul_nonneg (by norm_num) hLip.nonneg
  refine ⟨fun y => 17 * A * ‖y.val - β.val‖, ?_, fun y => ⟨?_, ?_⟩⟩
  · rw [rms_mul T σ (fun y => ‖y.val - β.val‖) hA]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hRms hA
  · intro p hp js hjs
    have hOrder : (js.length : ℕ∞ω) ≤ (j : ℕ∞ω) := by exact_mod_cast hjs
    have hS := jet4_sub_of_contDiffOn hU js ((hScalar β).of_le hOrder)
      ((hScalar y).of_le hOrder) (hKU hp)
    have hM (i k : Index) := jet4_sub_of_contDiffOn hU js ((hMetric β i k).of_le hOrder)
      ((hMetric y i k).of_le hOrder) (hKU hp)
    simp only [geometricError, hS, Pi.sub_apply]
    simp_rw [show ∀ i k : Index, jet4 (fun q => (P.D β.val).g q i k - (P.D y.val).g q i k) js p =
      jet4 (fun q => (P.D β.val).g q i k) js p - jet4 (fun q => (P.D y.val).g q i k) js p
      from hM]
    calc
      _ ≤ A * ‖y.val - β.val‖ + ∑ _i : Index, ∑ _k : Index, A * ‖y.val - β.val‖ :=
        add_le_add (hLip.scalar β y p hp js hjs)
          (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hLip.metric β y p hp js hjs i k)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · intro v hv
    refine (hLip.mark β y v hv).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith [hLip.nonneg]

/-- Accuracy supplies the parameter RMS estimate of the same occupied state. -/
theorem fitsInterior_of_accuracy (T : PilotPlan w P N L C) (β : P.box) (σ : State x.H)
    {K U : Set Four} {j : ℕ} {A : ℝ} (hU : IsOpen U) (hKU : K ⊆ U)
    (hScalar : ∀ θ : P.box, ContDiffOn ℝ j (P.D θ.val).field U)
    (hMetric : ∀ (θ : P.box) (i k : Index), ContDiffOn ℝ j (fun p => (P.D θ.val).g p i k) U)
    (hLip : InteriorLipschitz P K j A) (hAccuracy : Accuracy T β σ) :
    fitsInterior T σ β K j ((17 * A * C) * (N : ℝ)^(-4 : ℤ)) :=
  fitsInterior_of_parameter_rms T β σ hU hKU hScalar hMetric hLip hAccuracy.1

end QG.Scalar.Measurements.Stations
