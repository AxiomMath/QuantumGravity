import QG.Scalar.Measurements.Stations.Rays.StationRayData

/-! The compact line packet determined by degree-zero radial Cauchy data. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationRayLine {t : ℝ} (ht : 0 < t) (d : ℝ) {q p : ℝ → ℝ}
    (hq : StationRayData t 0 q) (hp : StationRayData t 0 p) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ Ioo ((d-t)/2) ((d+t)/2) ∧
      ∀ r ≥ (0:ℝ), q r = g ((d+r)/2) - g ((d-r)/2) ∧
        p r = (deriv g ((d-r)/2) - deriv g ((d+r)/2))/2 := by
  obtain ⟨u, hu, huEven, huSupp, huRead⟩ := hq
  obtain ⟨v, hv, hvEven, hvSupp, hvRead⟩ := hp
  let Q (r : ℝ) := r * u r
  let P (r : ℝ) := r * v r
  let V (r : ℝ) := ∫ x in r..t, P x
  let ξ (s : ℝ) := 2*s-d
  let g (s : ℝ) := (Q (ξ s) + V (ξ s))/2
  have hQ : ContDiff ℝ ∞ Q := contDiff_id.mul hu
  have hP : ContDiff ℝ ∞ P := contDiff_id.mul hv
  have hQOdd (r : ℝ) : Q (-r) = -Q r := by simp [Q, huEven]
  have hPOdd (r : ℝ) : P (-r) = -P r := by simp [P, hvEven]
  have hQD (r : ℝ) : deriv Q (-r) = deriv Q r := by
    have h := deriv_comp_neg Q r
    rw [show (fun s => Q (-s)) = -Q from funext hQOdd, deriv.neg] at h
    exact neg_injective h.symm
  have hQSupp : tsupport Q ⊆ Ioo (-t) t := tsupport_mul_subset_right.trans huSupp
  have hPSupp : tsupport P ⊆ Ioo (-t) t := tsupport_mul_subset_right.trans hvSupp
  have hVD (r : ℝ) : HasDerivAt V (-P r) r :=
    intervalIntegral.integral_hasDerivAt_left (hP.continuous.intervalIntegrable r t)
      hP.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hP.continuous.continuousAt
  have hV : ContDiff ℝ ∞ V := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun r => (hVD r).differentiableAt, ?_⟩
    rw [show deriv V = fun r => -P r from funext fun r => (hVD r).deriv]
    exact hP.neg
  have hVEven (r : ℝ) : V (-r) = V r := by
    have hChange := intervalIntegral.integral_comp_neg (f := P) (a := (0:ℝ)) (b := r)
    rw [show (fun s => P (-s)) = fun s => -P s from funext hPOdd,
      intervalIntegral.integral_neg, neg_zero,
      intervalIntegral.integral_symm (a := (0:ℝ)) (b := -r)] at hChange
    have hPrimitive := neg_injective hChange.symm
    have hLeft := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hP.continuous.intervalIntegrable 0 (-r)) (hP.continuous.intervalIntegrable (-r) t)
    have hRight := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hP.continuous.intervalIntegrable 0 r) (hP.continuous.intervalIntegrable r t)
    dsimp only [V]
    linarith only [hPrimitive, hLeft, hRight]
  have hVSupp : tsupport V ⊆ Ioo (-t) t := by
    have hOut : t ∈ (tsupport P)ᶜ := fun h => (hPSupp h).2.false
    obtain ⟨a,b,htI,hNear⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp ((isClosed_tsupport P).isOpen_compl.mem_nhds hOut)
    let c := max 0 a
    have hct : c < t := max_lt ht htI.1
    have hOff (r : ℝ) (hr : c < r) : V r = 0 := by
      calc
        V r = ∫ s in r..t, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          have hcs : c < s := (lt_min hr hct).trans_le hs.1
          exact image_eq_zero_of_notMem_tsupport fun h =>
            hNear ⟨(le_max_right 0 a).trans_lt hcs, (hPSupp h).2.trans htI.2⟩ h
        _ = 0 := by simp
    refine (closure_minimal ?_ isClosed_Icc).trans (Icc_subset_Ioo (neg_lt_neg hct) hct)
    intro r hr
    exact ⟨le_of_not_gt (fun h => hr ((hVEven r).symm.trans (hOff (-r) (by linarith only [h])))),
      le_of_not_gt (fun h => hr (hOff r h))⟩
  have hξ : ContDiff ℝ ∞ ξ := (contDiff_const.mul contDiff_id).sub contDiff_const
  have hξD (s : ℝ) : HasDerivAt ξ 2 s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (2:ℝ)).sub_const d
  have hgDeriv (s : ℝ) : deriv g s = deriv Q (ξ s) - P (ξ s) := by
    have h := ((((hQ.differentiable (by simp) (ξ s)).hasDerivAt.add (hVD (ξ s))).comp
      s (hξD s)).div_const 2).deriv
    change deriv g s = (deriv Q (ξ s) + -P (ξ s)) * 2 / 2 at h
    rw [h]
    ring
  refine ⟨g, ((hQ.comp hξ).add (hV.comp hξ)).div_const 2, ?_, ?_⟩
  · have hSupp : tsupport g ⊆ ξ ⁻¹' (tsupport Q ∪ tsupport V) := by
      apply closure_minimal ?_ (((isClosed_tsupport Q).union (isClosed_tsupport V)).preimage hξ.continuous)
      intro s hs
      by_contra hOut
      have hZeroQ : Q (ξ s) = 0 := image_eq_zero_of_notMem_tsupport fun h => hOut (Or.inl h)
      have hZeroV : V (ξ s) = 0 := image_eq_zero_of_notMem_tsupport fun h => hOut (Or.inr h)
      exact hs (by simp [g, hZeroQ, hZeroV])
    intro s hs
    have hInside : ξ s ∈ Ioo (-t) t := (union_subset hQSupp hVSupp) (hSupp hs)
    change -t < 2*s-d ∧ 2*s-d < t at hInside
    exact ⟨by linarith only [hInside.1], by linarith only [hInside.2]⟩
  · intro r hr
    have hPlus : ξ ((d+r)/2) = r := by dsimp only [ξ]; ring
    have hMinus : ξ ((d-r)/2) = -r := by dsimp only [ξ]; ring
    have hReadQ : q r = Q r := by simpa only [Nat.zero_add, pow_one] using huRead r hr
    have hReadP : p r = P r := by simpa only [Nat.zero_add, pow_one] using hvRead r hr
    constructor
    · dsimp only [g]
      rw [hPlus, hMinus, hQOdd, hVEven, hReadQ]
      ring
    · rw [hgDeriv, hgDeriv, hPlus, hMinus, hQD, hPOdd, hReadP]
      ring

end QG.Scalar.Measurements.Stations
