import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferSharpEnd
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierSliceEnd

/-! The replacement slice has the metric end required for its ADM flux. -/

noncomputable section
open Filter Set Metric QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian
open scoped ENNReal ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private falls_of_bracket_bound from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierSliceEnd

private theorem falls_of_exterior_inversePower {m d : ℕ} {f : Function3}
    (hf : Continuous f) (hd : d ≤ 4 * m) {R C : ℝ}
    (hR : 1 ≤ R) (h : ∀ x : Space3, R ≤ ‖x‖ → ‖f x‖ ≤ C / ‖x‖ ^ m) :
    Falls d f := by
  have hContinuous : Continuous (fun x => ScalarModel.bracket x ^ m * ‖f x‖) := by
    refine ((?_: Continuous ScalarModel.bracket).pow m).mul hf.norm
    unfold ScalarModel.bracket
    fun_prop
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : Space3) R).exists_bound_of_continuousOn
    hContinuous.continuousOn
  apply falls_of_bracket_bound hf hd (C := max K (2 ^ m * C))
  intro x
  by_cases hx : R ≤ ‖x‖
  · have hx₁ := hR.trans hx
    have hx₀ : 0 < ‖x‖ := zero_lt_one.trans_le hx₁
    have hb : ScalarModel.bracket x ≤ 2 * ‖x‖ := by
      unfold ScalarModel.bracket
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      nlinarith [mul_le_mul_of_nonneg_left hx₁ hx₀.le]
    calc
      _ ≤ (2 * ‖x‖)^m * (C / ‖x‖^m) :=
        mul_le_mul (pow_le_pow_left₀ (by unfold ScalarModel.bracket; positivity) hb m)
          (h x hx) (norm_nonneg _) (by positivity)
      _ = 2 ^ m * C := by rw [mul_pow]; field_simp
      _ ≤ _ := le_max_right _ _
  · have hball : x ∈ closedBall (0 : Space3) R := by
      simpa only [mem_closedBall, dist_zero_right] using (le_of_not_ge hx)
    have hh := hK x hball
    change ‖ScalarModel.bracket x ^ m * ‖f x‖‖ ≤ K at hh
    rw [Real.norm_of_nonneg (by unfold ScalarModel.bracket; positivity)] at hh
    exact hh.trans (le_max_left _ _)

private theorem norm_partialD_le_iteratedFDeriv_one (f : Function3) (k : Axis) (x : Space3) :
    ‖partialD f k x‖ ≤ ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [norm_iteratedFDeriv_one]
  simpa only [partialD, show ‖axis k‖ = 1 by simp [axis], mul_one]
    using (fderiv ℝ f x).le_opNorm (axis k)

private theorem freeRestart_position_end {S ξ : ℝ} {v : CarrierData} (hv : RestartInput S ξ v)
    (i : Component) :
    Falls 3 (v.q i 0) ∧ ∀ k, Falls 7 (partialD (v.q i 0) k) := by
  obtain ⟨q,_,hq,_,_,_⟩ := hv.physical 0 i
  have hs : ContDiff ℝ 2 (v.q i 0) := hq ▸ q.smooth 2
  have hb (m n : ℕ) : ∃ K : ℝ, ∀ x : Space3,
      ‖x‖^m * ‖iteratedFDeriv ℝ n (v.q i 0) x‖ ≤ K := by
    obtain ⟨K,hK⟩ := (hv.2 i).1.bounds (v.regular i).1 0 m n
    refine ⟨K,fun x => ?_⟩
    have he : alongCarrier 0 0 (v.q i) = v.q i 0 := by
      funext y
      simp [alongCarrier]
    simpa only [he] using hK 0 x
  obtain ⟨C,hC⟩ := hb 1 0
  obtain ⟨D,hD⟩ := hb 2 1
  constructor
  · apply falls_of_exterior_inversePower (m := 1) hs.continuous (by decide) (R := 1)
      le_rfl (C := C)
    intro x hx
    apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le hx) _)).mpr
    simpa only [norm_iteratedFDeriv_zero, mul_comm] using hC x
  · intro k
    apply falls_of_exterior_inversePower (m := 2) (partialD_continuous (hs.of_le (by decide)) k)
      (by decide) (R := 1) le_rfl (C := D)
    intro x hx
    apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le hx) _)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (norm_partialD_le_iteratedFDeriv_one _ k x)
      (sq_nonneg _)).trans (hD x)

/-- The old flight, the free TT change, and the literal solved conformal
correction give the two quarter-order norm bounds used by the ADM surface
comparison. Only zero and first spatial derivatives enter this conclusion. -/
theorem reopenedOffer_metric_chargeEnd {c : Constants} {S ξ t : ℝ} {v : CarrierData}
    {Z : Development} {a : Aux} (hv : RestartInput S ξ v)
    (hOld : RegularOfferDensity c (fun y => offerDensityValues Z (t,y))
      (fun y => offerDensityRates c Z (t,y)) (fun y => Z.2 (t,y)))
    (hEnd : ∀ i j, Lab.decays 1 (fun x => Lab.sliceMetric Z t x i j - kr i j))
    (ha : ContDiff ℝ 1 (auxiliarySlot a (false,none))) {R C : ℝ}
    (hR : 1 ≤ R)
    (hAux : ∀ (x : Space3), R ≤ ‖x‖ →
      ‖auxiliarySlot a (false,none) x‖ ≤ C / ‖x‖ ∧
      ∀ i, ‖partialD (auxiliarySlot a (false,none)) i x‖ ≤ C / ‖x‖ ^ 2) :
    let H := fun x => (reopenedOfferValues c v Z t a x).metric
    (∀ i j, Falls 3 (fun x => H x i j - kr i j)) ∧
      (∀ k i j, Falls 7 (entryD H k i j)) := by
  intro H
  let b := auxiliarySlot a (false,none)
  let G := Lab.sliceMetric Z t
  have hG : MatSmooth 2 G := hOld.metric.of_le (by decide)
  obtain ⟨hG₀,hG₁⟩ := sliceMetric_chargeEnd hG hEnd
  have hb₀ : Falls 3 b :=
    falls_of_exterior_inversePower (m := 1) ha.continuous (by decide) hR
      (fun x hx => by simpa only [pow_one] using (hAux x hx).1)
  have hb₁ (k : Axis) : Falls 7 (partialD b k) :=
    falls_of_exterior_inversePower (m := 2) (partialD_continuous ha k)
      (by decide) hR (fun x hx => (hAux x hx).2 k)
  have hVal (i j : Axis) : (fun x => H x i j) =
      fun x => G x i j + c.kappa * v.q (tt i j) 0 x + kr i j * b x := by
    funext x
    simp [H,G,Lab.sliceMetric,offerDensityValues,reopenedOfferValues,DensityValues.shiftBy,
      restartFreeValueIncrement,valuesOfJet_at,densityValuesDirection,b,auxiliarySlot,mul_comm]
  constructor
  · intro i j
    have he : (fun x => H x i j - kr i j) =
        fun x => (G x i j - kr i j + c.kappa * v.q (tt i j) 0 x) + kr i j * b x := by
      funext x
      rw [congrFun (hVal i j) x]
      ring
    rw [he]
    exact ((hG₀ i j).add ((freeRestart_position_end hv (tt i j)).1.scale c.kappa)).add
      (hb₀.scale (kr i j))
  · intro k i j
    obtain ⟨q,_,hq,_,_,_⟩ := hv.physical 0 (tt i j)
    have hq' : ContDiff ℝ 1 (v.q (tt i j) 0) := hq ▸ q.smooth 1
    have he : entryD H k i j = fun x => (entryD G k i j x +
        c.kappa * partialD (v.q (tt i j) 0) k x) + kr i j * partialD b k x := by
      funext x
      unfold entryD
      rw [hVal i j]
      have h₀ := ((hG i j).differentiable (by decide) x)
      have h₁ := hq'.differentiable (by decide) x
      have h₂ : DifferentiableAt ℝ b x := ha.differentiable (by decide) x
      have hd := ((h₀.hasFDerivAt.add (h₁.hasFDerivAt.const_mul c.kappa)).add
        (h₂.hasFDerivAt.const_mul (kr i j))).fderiv
      exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis k)) hd
    rw [he]
    exact ((hG₁ k i j).add ((freeRestart_position_end hv (tt i j)).2 k |>.scale c.kappa)).add
      ((hb₁ k).scale (kr i j))

end QG.Scalar.Geometry.AuxiliaryPrice
