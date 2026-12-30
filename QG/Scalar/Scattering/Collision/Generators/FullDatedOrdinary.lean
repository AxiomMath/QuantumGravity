import QG.Scalar.Scattering.Collision.Generators.FullSignedTaylor
import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
import QG.Scalar.Fields.Occupation.LocalizerSum

/-! Exact physical-energy covariance of the conserving collision and its
ordinary band components, with bounds uniform at independent signed dates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.LogMass

open private chargeCutCore collisionCoreElement_chargeCut
  from QG.Scalar.Scattering.Collision.Generators.LiftCoreClosure
open private homogeneous_graph_of_boundedEnergy from QG.Scalar.Scattering.Collision.Generators.FullSignedTaylor

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {M : BlockLaw}

private theorem commute_of_core_band (B : Op x.H) (D : ℝ)
    (hB : ∀ u v : collisionCoreSubmodule x,
      ⟪(v : x.H.E), B u⟫_ℂ = collisionCoreElement p M (energyCutCore D u) v)
    {E : Set ℝ} (hE : MeasurableSet E) : Commute B (x.F.energy.P E) := by
  let P := x.F.energy.P E
  let F : Set Four := Prod.fst ⁻¹' E
  let hF : MeasurableSet F := measurable_fst hE
  let cut := chargeCutCore (x := x) F hF
  have hcut (u : collisionCoreSubmodule x) : (cut u : x.H.E) = P u := by
    exact DFunLike.congr_fun (x.F.totalEnergy E hE).symm (u : x.H.E)
  have hcutComm (u : collisionCoreSubmodule x) :
      energyCutCore D (cut u) = cut (energyCutCore D u) := by
    apply Subtype.ext
    rw [energyCutCore_coe, hcut, hcut, energyCutCore_coe]
    exact DFunLike.congr_fun (projectionsCommute x.F.energy measurableSet_Iic hE).eq (u : x.H.E)
  show B * P = P * B
  apply ContinuousLinearMap.ext
  have he : (fun u => B (P u)) = fun u => P (B u) := by
    apply Continuous.ext_on (dense_collisionCore x) (B.continuous.comp P.continuous)
      (P.continuous.comp B.continuous)
    intro u hu
    let w : collisionCoreSubmodule x := ⟨u, hu⟩
    change B (P w) = P (B w)
    apply (dense_collisionCore x).denseRange_val.eq_of_inner_right ℂ
    intro v
    let z : collisionCoreSubmodule x := ⟨v, v.property⟩
    change ⟪(z : x.H.E), B (P w)⟫_ℂ = ⟪(z : x.H.E), P (B w)⟫_ℂ
    rw [← hcut w, hB (cut w) z, hcutComm, collisionCoreElement_chargeCut p M F hF,
      ← hB w (cut z), hcut z]
    change ⟪P z, B w⟫_ℂ = ⟪(z : x.H.E), P (B w)⟫_ℂ
    rw [← P.adjoint_inner_right, (x.F.energy.symm E hE).adjoint_eq]
  exact congrFun he

private theorem energy_graph_of_energy_commute (B : Op x.H)
    (hB : ∀ E, MeasurableSet E → Commute B (x.F.energy.P E))
    {f : ℝ → ℂ} (hf : Measurable f) {u v : x.H.E}
    (hu : Graph (x.F.energy.mult f) u v) : Graph (x.F.energy.mult f) (B u) (B v) := by
  rw [graphCuts x.F.energy hf] at hu ⊢
  apply ((B.continuous.tendsto v).comp hu).congr
  intro n
  exact DFunLike.congr_fun
    (QG.Scalar.Fields.bounded_commutes_of_events x.F.energy B hB (cutBB hf n)).eq u

private theorem free_conjugate_of_energy_commute (B : Op x.H) (t : ℝ)
    (hB : ∀ E, MeasurableSet E → Commute B (x.F.energy.P E)) :
    delayFreeConjugate x B t = B := by
  have hc := QG.Scalar.Fields.bounded_commutes_of_events x.F.energy B hB (forwardBB c.hbar t)
  change Commute B (x.F.free t) at hc
  apply ContinuousLinearMap.ext
  intro v
  rw [delayFreeConjugate_apply,
    show B (x.F.free t v) = x.F.free t (B v) from DFunLike.congr_fun hc.eq v]
  simpa only [neg_neg] using delay_free_cancel x (-t) (B v)

namespace FullCollisionCoreBounds

variable (h : FullCollisionCoreBounds p A) (hreserve : OrdinaryBandReserve p A)

/-- Every measurable physical-energy projection reduces the ordinary band lift. -/
theorem ordinaryBandOperator_energy_commute (D : ℝ) {E : Set ℝ} (hE : MeasurableSet E) :
    Commute (h.ordinaryBandOperator D) (x.F.energy.P E) :=
  commute_of_core_band (p := p) (M := higherOrdinaryBlock A c univ) _ D
    (fun u v => (congrArg (fun w : x.H.E => ⟪(v : x.H.E), w⟫_ℂ)
      (h.ordinaryBandOperator_core D u)).trans (collisionLiftCoreOperator_inner _ _ _ _ _)) hE

/-- The degree selection retains conservation of physical energy. -/
theorem selectedOrdinaryBandOperator_energy_commute (J : Set ℕ) (D : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    Commute (h.selectedOrdinaryBandOperator hreserve J D) (x.F.energy.P E) :=
  commute_of_core_band _ D (h.selectedOrdinaryBandOperator_core_inner hreserve J D) hE

/-- The ordinary band lift acts on the actual maximal energy graph by the
same bounded operator in both coordinates. -/
theorem ordinaryBandOperator_energy_graph (D : ℝ) {f : ℝ → ℂ} (hf : Measurable f)
    {u v : x.H.E} (hu : Graph (x.F.energy.mult f) u v) :
    Graph (x.F.energy.mult f) (h.ordinaryBandOperator D u) (h.ordinaryBandOperator D v) :=
  energy_graph_of_energy_commute _ (fun _ hE => h.ordinaryBandOperator_energy_commute D hE) hf hu

/-- The full ordinary band lift is unchanged by conjugation at any free date. -/
theorem ordinaryBandOperator_free_conjugate (D t : ℝ) :
    delayFreeConjugate x (h.ordinaryBandOperator D) t = h.ordinaryBandOperator D :=
  free_conjugate_of_energy_commute _ t (fun _ hE => h.ordinaryBandOperator_energy_commute D hE)

/-- The selected ordinary lift is unchanged by conjugation at any free date. -/
theorem selectedOrdinaryBandOperator_free_conjugate (J : Set ℕ) (D t : ℝ) :
    delayFreeConjugate x (h.selectedOrdinaryBandOperator hreserve J D) t =
      h.selectedOrdinaryBandOperator hreserve J D :=
  free_conjugate_of_energy_commute _ t
    (fun _ hE => h.selectedOrdinaryBandOperator_energy_commute hreserve J D hE)

/-- On the actual full signed realization every collision phase is unchanged
by free conjugation, including independent signs and dates. -/
theorem fullCollision_free_conjugate (t date : ℝ) (v : x.H.E) :
    x.F.free (-date) (collision h.fullSignedRealization t (x.F.free date v)) =
      collision h.fullSignedRealization t v := by
  have hc := QG.Spectral.transportBounded (collision_energy h.fullSignedRealization_generator t)
    (forwardBB c.hbar date) v
  let C (u : x.H.E) : x.H.E := collision h.fullSignedRealization t u
  change x.F.free (-date) (C (x.F.free date v)) = C v
  have he : C (x.F.free date v) = x.F.free date (C v) := hc
  rw [he]
  simpa only [neg_neg] using delay_free_cancel x (-date) (C v)

/-- Truncation of the conserving ordinary lift has its same energy-graph
error at every free date. -/
theorem ordinaryBandOperator_dated_tail (q : ℝ) (hq : 0 ≤ q) (d : ℕ)
    (D t : ℝ) (hD : 0 ≤ D) (hU : c.vertex * D ≤ 1) (v : x.H.E) :
    let R := delayFreeConjugate x (h.ordinaryBandOperator D -
      h.selectedOrdinaryBandOperator hreserve (Iic (d+2)) D) t v
    ∃ w, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) R w ∧
      ‖w‖ ≤ D^q * ((c.vertex * D)^((d : ℝ)+3/4) *
        (∑' j, ordinaryDegreeBudget 1 0 (Ioi (d+2)) j)) * ‖v‖ := by
  intro R
  let B := h.selectedOrdinaryBandOperator hreserve (Ioi (d+2)) D
  have hdiff : h.ordinaryBandOperator D - h.selectedOrdinaryBandOperator hreserve (Iic (d+2)) D = B := by
    rw [h.ordinaryBandOperator_eq_selected_add hreserve (Iic (d+2)) D, add_sub_cancel_left, compl_Iic]
  have hR : R = B v := by
    change delayFreeConjugate x (_ - _) t v = _
    rw [hdiff, h.selectedOrdinaryBandOperator_free_conjugate]
  have hband : boundedEnergy x D (B v) := by
    have he : (fun w => x.F.energy.P (Iic D) (B w)) = fun w => B w := by
      apply Continuous.ext_on (dense_collisionCore x)
        ((x.F.energy.P (Iic D)).continuous.comp B.continuous) B.continuous
      intro w hw
      let u : collisionCoreSubmodule x := ⟨w, hw⟩
      change boundedEnergy x D (B u)
      have hOp (u v : collisionCoreSubmodule x) : ⟪(v : x.H.E), B u⟫_ℂ =
          collisionCoreElement p (higherOrdinaryBlock A c (Ioi (d+2))) (energyCutCore D u) v :=
        h.selectedOrdinaryBandOperator_core_inner hreserve (Ioi (d+2)) D u v
      apply (dense_collisionCore x).denseRange_val.eq_of_inner_right ℂ
      intro z
      let y : collisionCoreSubmodule x := ⟨z, z.property⟩
      change ⟪(y : x.H.E), x.F.energy.P (Iic D) (B u)⟫_ℂ = ⟪(y : x.H.E), B u⟫_ℂ
      rw [← (x.F.energy.P (Iic D)).adjoint_inner_left,
        (x.F.energy.symm _ measurableSet_Iic).adjoint_eq, ← energyCutCore_coe D y,
        hOp u (energyCutCore D y), hOp u y, ← collisionCoreElement_energyCut]
      congr 1
      exact Subtype.ext ((energyCutCore_coe D _).trans (energyCutCore_mem D u))
    exact congrFun he v
  obtain ⟨w, hw, hb⟩ := homogeneous_graph_of_boundedEnergy hD hq hband
  refine ⟨w, by simpa only [hR] using hw, hb.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hD q)
  exact (B.le_opNorm v).trans (mul_le_mul_of_nonneg_right
    (hdiff ▸ h.ordinaryBandOperator_truncation_error hreserve d hD hU) (norm_nonneg _))

end FullCollisionCoreBounds
end QG.Scalar.Scattering
