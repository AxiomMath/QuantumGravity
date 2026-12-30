import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentLowerWait
import QG.Scalar.Integration.Placement.RegisteredRadialGraph
import QG.Scalar.Fields.Probes.Moments.ResponseCutSuffix
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered

/-! The bounded initial-scale branch for the exact first marked probe
and the next signed wait. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Scattering
open QG.Canonical.RadialGroup
open QG.Witness QG.Approximation QG.Scalar.Integration
open QG.Canonical.LowerClock (low low_boundedEnergy)
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds
open private response_lower_radial_displacement from QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentLowerWait
open private graph_add from QG.Scalar.Scattering.Radial.RadialTranslateComposition
open private energyMap_wait from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- The two assigned graph controls and the exact integer cut-power
probe bound give polynomial graph transport to the spectral entrance
of the next signed wait. The input exponent is selected before the date
and the incident ceiling. -/
theorem response_post_probe_spectral_of_higher_graph
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (h : Assigned x f) (hMap : GraphControl x.F.energy x.energyMap)
    (label : Label) {L p : ℝ} (hL : 0 < L) (hp : 0 ≤ p) :
    ∃ q ≥ (0 : ℝ), ∃ C > (0 : ℝ), ∀ (t : ℝ) {u y : x.H.E},
      Graph (x.F.energy.power q) u y →
      x.F.energy.graphBound p
        (x.energyMap (w.W (responseProbe L (amplitude c.hbar label)) (x.wait t (x.F.scaling L u))))
        (C * ‖y‖) := by
  let E := x.F.energy
  let U := x.J.trans x.energyMap
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  obtain ⟨b, A, hb, hA, hForward⟩ := h.2.2.2.1 p hp
  obtain ⟨n, hn⟩ := exists_nat_ge b
  let m := n + 1
  have hbm : b ≤ (m : ℝ) := hn.trans (Nat.cast_le.mpr (Nat.le_succ n))
  obtain ⟨d, D, hd, hD, hInverse⟩ := h.2.2.2.2 m (Nat.cast_nonneg m)
  obtain ⟨q, K, hq, hK, hEntrance⟩ := hMap d hd
  obtain ⟨P, hP, hProbe⟩ := response_literal_probe_cut_price w a S B hx label hL
    (show 0 < m from Nat.succ_pos n)
  let F := (max 1 L⁻¹) ^ q
  have hFpos : 0 < F := Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _
  refine ⟨q, hq, A * (P * (D * (K * F))), by positivity, ?_⟩
  intro t u y hy
  have hScale : E.graphBound q (x.F.scaling L u) (F * ‖y‖) := by
    change Graph (x.F.energy.power q) u y at hy
    change x.F.energy.graphBound q (x.F.scaling L u) (F * ‖y‖)
    rw [hF] at hy ⊢
    exact sharpReturn_scaling_power c S hL hq hy
  obtain ⟨y₀, hy₀, hy₀N⟩ := hScale
  obtain ⟨y₁, hy₁, hy₁N⟩ := closing_apply_graphControl hEntrance hy₀
  obtain ⟨hFree, hFreeN⟩ := response_free_energyGraph d t hy₁
  obtain ⟨y₂, hy₂, hy₂N⟩ := closing_apply_graphControl hInverse hFree
  rw [hFreeN] at hy₂N
  have hWait : Graph ((S.fock c.hbar).energy.power m) (x.J.symm (x.wait t (x.F.scaling L u))) y₂ := by
    rw [← hF]
    change Graph (E.power m) (x.J.symm (x.wait t (x.F.scaling L u))) y₂
    simpa only [U, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
      ← energyMap_wait, LinearIsometryEquiv.symm_apply_apply] using hy₂
  let v := w.W (responseProbe L (amplitude c.hbar label)) (x.wait t (x.F.scaling L u))
  obtain ⟨y₃, hy₃, hy₃N⟩ := hProbe (x.wait t (x.F.scaling L u)) y₂ hWait
  change Graph ((S.fock c.hbar).energy.power m) (x.J.symm v) y₃ at hy₃
  rw [← hF] at hy₃
  obtain ⟨y₄, hy₄, hy₄N⟩ := powerMono hE hbm hy₃
  obtain ⟨z, hz, hzN⟩ := closing_apply_graphControl hForward hy₄
  refine ⟨z, ?_, ?_⟩
  · simpa only [U, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply] using hz
  · calc
      ‖z‖ ≤ A * ‖y₄‖ := hzN
      _ ≤ A * (P * (D * (K * (F * ‖y‖)))) := by
        apply mul_le_mul_of_nonneg_left (hy₄N.trans (hy₃N.trans ?_)) hA.le
        apply mul_le_mul_of_nonneg_left (hy₂N.trans ?_) (zero_le_one.trans hP)
        apply mul_le_mul_of_nonneg_left (hy₁N.trans ?_) hD.le
        exact mul_le_mul_of_nonneg_left hy₀N hK.le
      _ = _ := by ring

/-- For the original incident energy cap, the graph needed for spectral
re-entry after the literal probe has polynomial dependence on the cap.
Both the spectral and cut identifications use their assigned maps. -/
theorem response_assigned_post_probe_spectral_of_cap
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (h : Assigned x f) (hFactors : QG.Canonical.FactorBounds f)
    (label : Label) {L p : ℝ} (hL : 0 < L) (hp : 0 ≤ p) :
    ∃ q ≥ (0 : ℝ), ∃ C > (0 : ℝ), ∀ {R : ℝ}, 0 ≤ R →
      ∀ (t : ℝ) {u y : x.H.E}, boundedEnergy x R u →
      Graph (x.F.energy.power (23 / 15)) u y →
      x.F.energy.graphBound p
        (x.energyMap (w.W (responseProbe L (amplitude c.hbar label)) (x.wait t (x.F.scaling L u))))
        (C * (1 + R) ^ q * ‖y‖) := by
  have hMap : GraphControl x.F.energy x.energyMap := by
    rw [h.1]
    exact QG.Canonical.graphControl_trans
      (hFactors f.particle (by simp)).2 (hFactors f.radial (by simp)).1
  obtain ⟨q, hq, C, hC, hPrice⟩ :=
    response_post_probe_spectral_of_higher_graph w a S B hx hF h hMap label hL hp
  let loss := max 0 (q - 23 / 15)
  have hLoss : 0 ≤ loss := le_max_left _ _
  refine ⟨loss, hLoss, C, hC, ?_⟩
  intro R hR t u y hCap hy
  have hE := (freeOrbit x.F c.quantum).positive
  have hSupport : ∀ᵐ e ∂x.F.energy.law u, e ∈ Iic R := by
    change x.F.energy.P (Iic R) u = u at hCap
    rw [← hCap, projLaw x.F.energy measurableSet_Iic]
    exact ae_restrict_mem measurableSet_Iic
  have hHigh : x.F.energy.graphBound q u ((1 + R) ^ loss * ‖y‖) := by
    refine graphOfDomination (powerMeas q) (powerMeas (23 / 15)) hy
      (Real.rpow_nonneg (by positivity) _) ?_
    filter_upwards [hSupport, positiveAE hE u] with e he he₀
    have heR : e ≤ R := he
    have hBase : 1 ≤ 1 + e := by linarith
    have hBase₀ : 0 ≤ 1 + e := zero_le_one.trans hBase
    simp only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hBase₀ _)]
    calc
      (1 + e) ^ q ≤ (1 + e) ^ (loss + 23 / 15) := by
        apply Real.rpow_le_rpow_of_exponent_le hBase
        linarith only [show q - 23 / 15 ≤ loss from le_max_right _ _]
      _ = (1 + e) ^ loss * (1 + e) ^ (23 / 15 : ℝ) :=
        Real.rpow_add (zero_lt_one.trans_le hBase) _ _
      _ ≤ (1 + R) ^ loss * (1 + e) ^ (23 / 15 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hBase₀ (by linarith only [heR]) hLoss) (Real.rpow_nonneg hBase₀ _)
  obtain ⟨z, hz, hzN⟩ := hHigh
  obtain ⟨d, hd, hdN⟩ := hPrice t hz
  refine ⟨d, hd, hdN.trans ((mul_le_mul_of_nonneg_left hzN hC.le).trans_eq ?_)⟩
  exact (mul_assoc _ _ _).symm

/-- The literal wait–probe–wait suffix has both maximal cut graphs on
every bounded incident energy branch. The gain is uniform in the two
signed wait times, and polynomial in the original incident ceiling. -/
theorem response_assigned_post_probe_wait_mixed_of_cap
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (h : Assigned x f) (hFactors : QG.Canonical.FactorBounds f)
    (label : Label) {L : ℝ} (hL : 0 < L) :
    ∃ q ≥ (0 : ℝ), ∃ C > (0 : ℝ), ∀ {R : ℝ}, 0 ≤ R →
      ∀ (t s : ℝ) {u y : x.H.E}, boundedEnergy x R u →
        Graph (x.F.energy.power (23 / 15)) u y →
        let v := x.J.symm (x.wait s
          (w.W (responseProbe L (amplitude c.hbar label)) (x.wait t (x.F.scaling L u))))
        ∃ z m, Graph ((S.fock c.hbar).energy.power (1 / 2)) v z ∧
          ResponseMomentGraph S 2 v m ∧ ‖z‖ + ‖m‖ ≤ C * (1 + R) ^ q * ‖y‖ := by
  let U := x.J.trans x.energyMap
  let M := Real.sqrt ((max 1 ((2 : ℝ) ^ (8 / 15 : ℝ) / c.hbar)) ^ (2 : ℕ))
  obtain ⟨p, D, hp, hD, hInverse⟩ := h.2.2.2.2 1 zero_le_one
  obtain ⟨q, hq, C, hC, hPrice⟩ :=
    response_assigned_post_probe_spectral_of_cap w a S B hx hF h hFactors label hL hp
  refine ⟨q, hq, (1 + M) * D * C, by positivity, ?_⟩
  intro R hR t s u y hCap hy v
  obtain ⟨d, hd, hdN⟩ := hPrice hR t hCap hy
  obtain ⟨hFree, hFreeN⟩ := response_free_energyGraph p s hd
  obtain ⟨z₁, hz₁, hz₁N⟩ := closing_apply_graphControl hInverse hFree
  rw [hFreeN] at hz₁N
  have hFirst : Graph ((S.fock c.hbar).energy.power 1) v z₁ := by
    rw [← hF]
    simpa only [U, v, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
      ← energyMap_wait, LinearIsometryEquiv.symm_apply_apply] using hz₁
  obtain ⟨z, hz, hzN⟩ := powerMono (S.energyScale c.quantum).nonnegative
    (show (1 / 2 : ℝ) ≤ 1 by norm_num) hFirst
  have hMoment : Graph ((S.fock c.hbar).energy.power ((2 : ℕ) / (2 : ℝ))) v z₁ := by
    norm_num
    exact hFirst
  obtain ⟨m, hm, hmN⟩ := response_momentGraph_of_energy S c.quantum 2 hMoment
  change ‖m‖ ≤ M * ‖z₁‖ at hmN
  refine ⟨z, m, hz, hm, ?_⟩
  calc
    ‖z‖ + ‖m‖ ≤ (1 + M) * ‖z₁‖ := by simpa only [add_mul, one_mul] using add_le_add hzN hmN
    _ ≤ (1 + M) * (D * (C * (1 + R) ^ q * ‖y‖)) := by
      exact mul_le_mul_of_nonneg_left (hz₁N.trans (mul_le_mul_of_nonneg_left hdN hD.le)) (by positivity)
    _ = _ := by ring

/-- Removing the installed lower radial pair changes the exact signed wait
by a bounded map from the Hilbert norm to each fixed cut energy graph.
Only the two lower displacements need their original exact band. The
installed end graph bounds transport that band price through the upper
return, and the assigned inverse then returns the error to cut coordinates. -/
theorem response_assigned_wait_lower_difference_of_end_graphs
    (h : Assigned x f) {packets : Packets x} {collision : CollisionData}
    (D : QG.Canonical.RadialProduct.Data packets collision f)
    {out : Bool} (hEnd : D.EndGraphBounds out) {a : ℝ} (ha : 0 ≤ a) :
    let U := (((((((f.emission.trans f.occupied).trans f.clockRotation.symm).trans
      f.binding).trans f.placement).trans f.regular).trans D.pulse.apply).trans D.upper.fit.map)
    let V := D.upper.frame.swap.trans (D.upper.insert.run 1)
    ∃ C > (0 : ℝ), ∀ (t : ℝ) (v : x.H.E), x.F.energy.graphBound a
      (x.J.symm (x.wait t (x.J v)) - U.symm (V.symm (x.F.free t (V (U v))))) (C * ‖v‖) := by
  intro U V
  let E := x.F.energy
  let T := x.J.trans x.energyMap
  let B := c.mass * D.M.B
  let L := D.low.apply
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) D.M.low.le
  have hTotal : T = (U.trans L).trans V := by
    rw [show T = x.J.trans x.energyMap from rfl, response_assigned_cut_to_spectral f h,
      response_radial_product_eq D]
    rfl
  let V₁ := D.upper.frame.swap
  let V₂ := D.upper.insert.run 1
  let L₁ := D.low.shift.run 1
  let L₂ := D.low.insert.run 1
  have hV₁ := hEnd V₁ (by simp [V₁])
  have hV₂ := hEnd V₂ (by simp [V₂])
  have hL₁ := hEnd L₁ (by simp [L₁])
  have hL₂ := hEnd L₂ (by simp [L₂])
  have hVf : UniformTranslateGraphBound x V out :=
    UniformTranslateGraphBound.trans (U := V₁) (V := V₂) hV₁.1 hV₂.1
  have hVi : UniformTranslateGraphBound x V.symm out := by
    change UniformTranslateGraphBound x (V₁.trans V₂).symm out
    rw [LinearIsometryEquiv.symm_trans]
    exact UniformTranslateGraphBound.trans (U := V₂.symm) (V := V₁.symm) hV₂.2 hV₁.2
  have hLower : UniformTranslateGraphBound x L out :=
    UniformTranslateGraphBound.trans (U := L₁) (V := L₂) hL₁.1 hL₂.1
  obtain ⟨q, A, hq, hA, hInverse⟩ := h.2.2.2.2 a ha
  obtain ⟨K, hK, hV⟩ := QG.Scalar.Integration.powerOrderOn_of_uniformTranslateGraphBound hE hVf hq
  obtain ⟨J, hJ, hVinv⟩ := QG.Scalar.Integration.powerOrderOn_of_uniformTranslateGraphBound hE hVi hq
  obtain ⟨P, hP, hL⟩ := QG.Scalar.Integration.powerOrderOn_of_uniformTranslateGraphBound hE hLower hq
  let Q := (1 + B) ^ q
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨1 + 2 * A * K * P * (1 + J * K) * Q, by positivity, ?_⟩
  intro t v
  let G := (V.trans (lowerClock_freeUnitary x t)).trans V.symm
  let u := U v
  let w := G (L u)
  let e₁ := L.symm w - w
  let e₂ := L u - u
  have h₁ : boundedEnergy x B e₁ := by
    have hDisp : low x B e₁ = e₁ :=
      lowerClock_displacement_symm L (response_lower_radial_displacement D) w
    exact hDisp ▸ low_boundedEnergy B e₁
  have h₂ : boundedEnergy x B e₂ := by
    have hDisp : low x B e₂ = e₂ := response_lower_radial_displacement D u
    exact hDisp ▸ low_boundedEnergy B e₂
  have he₁ : ‖e₁‖ ≤ 2 * ‖v‖ := by
    exact (norm_sub_le _ _).trans_eq (by simp only [w, u, LinearIsometryEquiv.norm_map, two_mul])
  have he₂ : ‖e₂‖ ≤ 2 * ‖v‖ := by
    exact (norm_sub_le _ _).trans_eq (by simp only [u, LinearIsometryEquiv.norm_map, two_mul])
  obtain ⟨y₁, hy₁, hy₁N⟩ := reached_wait_capped_power E hE hB hq h₁
  obtain ⟨y₂, hy₂, hy₂N⟩ := reached_wait_capped_power E hE hB hq h₂
  obtain ⟨y₃, hy₃, hy₃N⟩ := hV _ (mem_univ _) _ hy₂
  obtain ⟨hy₄, hy₄N⟩ := response_free_energyGraph q t hy₃
  obtain ⟨y₅, hy₅, hy₅N⟩ := hVinv _ (mem_univ _) _ hy₄
  rw [hy₄N] at hy₅N
  have hSum : Graph (E.power q) (e₁ + G e₂) (y₁ + y₅) := graph_add hy₁ hy₅
  obtain ⟨y₆, hy₆, hy₆N⟩ := hL _ (mem_univ _) _ hSum
  obtain ⟨y₇, hy₇, hy₇N⟩ := hV _ (mem_univ _) _ hy₆
  obtain ⟨z, hz, hzN⟩ := closing_apply_graphControl hInverse hy₇
  have hWait : x.J.symm (x.wait t (x.J v)) = U.symm (L.symm w) := by
    rw [response_cut_wait_spectral x t v, ← show T = x.J.trans x.energyMap from rfl, hTotal]
    rfl
  have hDifference :
      x.J.symm (x.wait t (x.J v)) - U.symm (G u) = T.symm (V (L (e₁ + G e₂))) := by
    rw [hWait, hTotal]
    simp only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply, ← map_sub U.symm]
    congr 1
    have hG : G e₂ = w - G u := by simp only [e₂, w, map_sub]
    rw [hG]
    exact (sub_add_sub_cancel _ _ _).symm
  change E.graphBound a (x.J.symm (x.wait t (x.J v)) - U.symm (G u)) _
  rw [hDifference]
  refine ⟨z, hz, ?_⟩
  have hSumN : ‖y₁ + y₅‖ ≤ Q * (2 * ‖v‖) + J * (K * (Q * (2 * ‖v‖))) := by
    refine (norm_add_le _ _).trans (add_le_add (hy₁N.trans ?_) (hy₅N.trans ?_))
    · exact mul_le_mul_of_nonneg_left he₁ hQ
    · apply mul_le_mul_of_nonneg_left (hy₃N.trans ?_) hJ
      exact mul_le_mul_of_nonneg_left (hy₂N.trans (mul_le_mul_of_nonneg_left he₂ hQ)) hK
  calc
    ‖z‖ ≤ A * (K * (P * (Q * (2 * ‖v‖) + J * (K * (Q * (2 * ‖v‖)))))) := by
      refine hzN.trans (mul_le_mul_of_nonneg_left (hy₇N.trans ?_) hA.le)
      exact mul_le_mul_of_nonneg_left (hy₆N.trans (mul_le_mul_of_nonneg_left hSumN hP)) hK
    _ = (2 * A * K * P * (1 + J * K) * Q) * ‖v‖ := by ring
    _ ≤ _ := by gcongr; linarith

/-- On the registered final cut the factor family provides the graph
controls used in the bounded initial-scale branch. -/
theorem response_registered_post_probe_wait_mixed_of_cap
    {F : FactorFamily (elementaryBoundary c)} {axes : WeightedAxes} {n : ℕ → ℕ}
    (p : CutPlan F.finalLaws axes n) (o : OperatingData completedHilbert)
    (w : Field (finalCut F p o)) (a : Shear c) (B : WhiteBasis)
    (hx : (finalCut F p o).θ.boundary = a.boundary completedSectors B)
    (label : Label) {L : ℝ} (hL : 0 < L) :
    let x := finalCut F p o
    ∃ q ≥ (0 : ℝ), ∃ C > (0 : ℝ), ∀ {R : ℝ}, 0 ≤ R →
      ∀ (t s : ℝ) {u y : completedHilbert.E}, boundedEnergy x R u →
        Graph (x.F.energy.power (23 / 15)) u y →
        let v := x.J.symm (x.wait s
          (w.W (responseProbe L (amplitude c.hbar label)) (x.wait t (x.F.scaling L u))))
        ∃ z m, Graph ((completedSectors.fock c.hbar).energy.power (1 / 2)) v z ∧
          ResponseMomentGraph completedSectors 2 v m ∧ ‖z‖ + ‖m‖ ≤ C * (1 + R) ^ q * ‖y‖ := by
  let f := registeredFactors F p o
  exact response_assigned_post_probe_wait_mixed_of_cap w a completedSectors B hx rfl
    ((F.finalLaws.registeredAssignment p o f rfl rfl).1.2.2)
    (F.controlsAt _ _ _) label hL

end QG.Scalar.Fields
