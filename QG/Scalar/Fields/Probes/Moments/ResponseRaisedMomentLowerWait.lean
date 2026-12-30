import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentRow
import QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

/-! The capped lower radial factors and their error in the installed signed wait. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Fields
open ScalarModel QG.Boson Recognition QG.Spectral QG.Scalar.Scattering
open QG.Canonical.LowerClock (low low_boundedEnergy)
open private response_projection_complement response_lower_displacement_of_fixes
  from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {f : Factors x}

private theorem response_first_graph_of_cap (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {R : ℝ} (hR : 0 ≤ R) {v : x.H.E} (hv : boundedEnergy x R v) :
    (S.fock c.hbar).energy.graphBound 1 v ((1 + R) * ‖v‖) := by
  let E := (S.fock c.hbar).energy
  have hFix : E.P (Iic R) v = v := by
    simpa only [boundedEnergy, hF] using hv
  have hLaw : ∀ᵐ e ∂E.law v, e ∈ Iic R := by
    rw [ae_iff]
    apply (lawZero E measurableSet_Iic.compl v).mpr
    have hh := response_projection_complement (x := x) (Iic R) measurableSet_Iic v
    rw [hF, hFix, add_eq_left] at hh
    exact hh
  refine graphOfDomination (powerMeas 1) bbOne.1 (graphOne E v) (by positivity) ?_
  filter_upwards [positiveAE (S.energyScale c.quantum).nonnegative v, hLaw] with e he heR
  have hh : e ≤ R := heR
  simp only [powerSymbol, Real.rpow_one, Complex.norm_real, Pi.one_apply, norm_one, mul_one,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 + e)]
  exact add_le_add_right hh 1

private theorem response_lower_radial_displacement (D : QG.Canonical.RadialProduct.Data p A f) :
    ∀ v, low x (c.mass * D.M.B) (D.low.apply v - v) = D.low.apply v - v := by
  apply response_lower_displacement_of_fixes
  intro v
  change D.low.insert.run 1 (D.low.shift.run 1 _) = _
  rw [(D.lowOutside v).1, (D.lowOutside v).2]

/-- The two installed lower factors, as a unitary pair in either order
prescribed by the assigned chain, add only a capped first-energy error.
The mixed graph price is additive in the incident Hilbert norm. -/
theorem response_lower_radial_mixed_price (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (D : QG.Canonical.RadialProduct.Data p A f) :
    ∃ C ≥ (0 : ℝ), ∀ {v z y : x.H.E},
      Graph ((S.fock c.hbar).energy.power (1 / 2)) v z → ResponseMomentGraph S 2 v y →
      ∀ U ∈ [D.low.apply, D.low.apply.symm], ∃ z' y',
        Graph ((S.fock c.hbar).energy.power (1 / 2)) (U v) z' ∧
        ResponseMomentGraph S 2 (U v) y' ∧ ‖z'‖ + ‖y'‖ ≤ ‖z‖ + ‖y‖ + C * ‖v‖ := by
  let B := c.mass * D.M.B
  let K := 1 + Real.sqrt ((max 1 ((2 : ℝ) ^ (8 / 15 : ℝ) / c.hbar)) ^ (2 : ℕ))
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) D.M.low.le
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨2 * (1 + B) * K, by positivity, fun {v z y} hz hy U hU => ?_⟩
  have hDisp : low x B (U v - v) = U v - v := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl
    · exact response_lower_radial_displacement D v
    · exact lowerClock_displacement_symm D.low.apply (response_lower_radial_displacement D) v
  have hCap : boundedEnergy x B (U v - v) := hDisp ▸ low_boundedEnergy B (U v - v)
  obtain ⟨e, he, hen⟩ := response_first_graph_of_cap S hF hB hCap
  obtain ⟨z', y', hz', hy', hn⟩ := response_raised_moment_add_error S c.quantum hz hy he
  have hNorm : ‖U v - v‖ ≤ 2 * ‖v‖ := (norm_sub_le _ _).trans_eq (by rw [U.norm_map, two_mul])
  refine ⟨z', y', hz', hy', hn.trans ?_⟩
  apply add_le_add_right
  calc
    _ ≤ K * ((1 + B) * (2 * ‖v‖)) := mul_le_mul_of_nonneg_left
      (hen.trans (mul_le_mul_of_nonneg_left hNorm (by positivity))) hK
    _ = _ := by ring

/-- Removing the lower pair from both ends of the actual signed wait
introduces a first cut-energy error at fixed Hilbert price. The two
cap premises test only displaced vectors in bounded bands, through
the upper return and the inverse prefix respectively. -/
theorem response_assigned_wait_lower_difference_first (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (h : Assigned x f)
    (D : QG.Canonical.RadialProduct.Data p A f) (t : ℝ) {R M : ℝ} (hM : 0 ≤ M) :
    let B := c.mass * D.M.B
    let U := (((((((f.emission.trans f.occupied).trans f.clockRotation.symm).trans
      f.binding).trans f.placement).trans f.regular).trans D.pulse.apply).trans D.upper.fit.map)
    let V := D.upper.frame.swap.trans (D.upper.insert.run 1)
    let G := fun v => V.symm (x.F.free t (V v))
    (∀ {v}, boundedEnergy x B v → boundedEnergy x R (G v)) →
    (∀ {v}, boundedEnergy x (max B R) v → boundedEnergy x M (U.symm v)) →
    ∀ v, (S.fock c.hbar).energy.graphBound 1
      (x.J.symm (x.wait t (x.J v)) - U.symm (G (U v))) (2 * (1 + M) * ‖v‖) := by
  intro B U V G hUpper hPrefix v
  let u := U v
  let w := G (D.low.apply u)
  have hWait : x.J.symm (x.wait t (x.J v)) = U.symm (D.low.apply.symm w) := by
    rw [response_assigned_cut_wait f h t, response_radial_product_eq D]
    rfl
  let e₁ := D.low.apply.symm w - w
  let e₂ := D.low.apply u - u
  have h₁ : boundedEnergy x B e₁ := by
    have hDisp : low x B e₁ = e₁ :=
      lowerClock_displacement_symm D.low.apply (response_lower_radial_displacement D) w
    exact hDisp ▸ low_boundedEnergy B e₁
  have h₂ : boundedEnergy x B e₂ := by
    have hDisp : low x B e₂ = e₂ := response_lower_radial_displacement D u
    exact hDisp ▸ low_boundedEnergy B e₂
  have hSum : boundedEnergy x (max B R) (e₁ + G e₂) := by
    have h₁' := boundedEnergy_mono (le_max_left B R) h₁
    have h₂' := boundedEnergy_mono (le_max_right B R) (hUpper h₂)
    change x.F.energy.P (Iic (max B R)) (e₁ + G e₂) = _
    rw [map_add, h₁', h₂']
  have hDifference :
      x.J.symm (x.wait t (x.J v)) - U.symm (G u) = U.symm (e₁ + G e₂) := by
    rw [hWait, ← map_sub]
    congr 1
    have hG : G e₂ = w - G u := by simp only [G, e₂, w, map_sub]
    rw [hG]
    exact (sub_add_sub_cancel _ _ _).symm
  have hNorm : ‖x.J.symm (x.wait t (x.J v)) - U.symm (G u)‖ ≤ 2 * ‖v‖ := by
    refine (norm_sub_le _ _).trans_eq ?_
    change ‖x.J.symm (x.wait t (x.J v))‖ +
      ‖U.symm (V.symm (lowerClock_freeUnitary x t (V (U v))))‖ = _
    simp only [LinearIsometryEquiv.norm_map, two_mul]
  have hCap : boundedEnergy x M (x.J.symm (x.wait t (x.J v)) - U.symm (G u)) :=
    hDifference.symm ▸ hPrefix hSum
  obtain ⟨z, hz, hzn⟩ := response_first_graph_of_cap S hF hM hCap
  refine ⟨z, hz, hzn.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hNorm (by positivity)).trans_eq (by ring)

end QG.Scalar.Fields
