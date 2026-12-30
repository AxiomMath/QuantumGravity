import QG.Scalar.Scattering.LowerClock.LowerAngularClip
import QG.Scalar.Scattering.LowerClock.LowerClipGraph
import QG.Scalar.Scattering.LowerClock.LowerClockInsertionGraph
import QG.Scalar.Scattering.Radial.RadialCorePower

/-! The clipped generator estimate for the canonical lower splice and its graph consequences. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass QG.Spectral
open Canonical.LowerClock (gate gateCore gate_isSelfAdjoint gate_mul_self totalAction)

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {full : Bool} {ϑ : Cutoff} {width : ℕ → Option ℝ} {d : ActiveBands.Data} {B : ℝ}

open private lowerClock_spliceGroup_graphCore from QG.Scalar.Scattering.LowerClock.LowerClockSpliceFlow

/-- The clipped estimate for the total action also controls its compressed
part on the physical gate. -/
theorem lowerSpliceClip (g : GeneratorLaw p A full) (T : Carrier x ϑ width)
    (G : LowerClockGatedOperator p A ϑ d B) (hr : A.ratio = ratio) (hs : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A)
    (htotal : ∀ r : ℕ, ∃ C ≥ (0 : ℝ), ∀ L : ℕ, ∀ u : collisionCoreSubmodule x,
      let W := radialClip (radialNumber x) 0 L r
      |(⟪W u, W (totalAction g T B u)⟫_ℂ).re| ≤ C * ‖W u‖^2)
    (r : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ L : ℕ, ∀ u : collisionCoreSubmodule x,
      let W := radialClip (radialNumber x) 0 L r
      |(⟪W u, W (lowerClock_spliceAction g T G u)⟫_ℂ).re| ≤ C * ‖W u‖^2 := by
  obtain ⟨K, hK, hTot⟩ := htotal r
  obtain ⟨J, hJ, hAng⟩ := lowerAngularClip G hr hs hrows r
  refine ⟨2*K+J, by positivity, ?_⟩
  intro L u W
  let P := gate x B
  let z := gateCore B u
  have hAdj : P.adjoint = P := (gate_isSelfAdjoint x B).adjoint_eq
  have hP : ‖P‖ ≤ 1 := IsStarProjection.norm_le P ⟨gate_mul_self x B, gate_isSelfAdjoint x B⟩
  have hComm (v : x.H.E) : W (P v) = P (W v) :=
    DFunLike.congr_fun (lowerClip_gate_commute x B L r).eq v
  have hWeighted : ‖W z‖ ≤ ‖W u‖ := by
    change ‖W (P u)‖ ≤ _
    rw [hComm]
    calc
      _ ≤ ‖P‖ * ‖W u‖ := P.le_opNorm _
      _ ≤ 1 * ‖W u‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
      _ = _ := one_mul _
  have hCompressed :
      ⟪W u, W (lowerClock_insideTotal g T B u)⟫_ℂ = ⟪W z, W (totalAction g T B z)⟫_ℂ := by
    change ⟪W u, W (P (totalAction g T B z))⟫_ℂ = _
    rw [hComm, ← P.adjoint_inner_left, hAdj, ← hComm]
    rfl
  have hInside : |(⟪W u, W (lowerClock_insideTotal g T B u)⟫_ℂ).re| ≤ K * ‖W u‖^2 := by
    rw [hCompressed]
    exact (hTot L z).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hWeighted 2) hK)
  have hA : |(⟪W u, W (G.op u)⟫_ℂ).re| ≤ J * ‖W u‖^2 := hAng L u u.property
  have hT : |(⟪W u, W (totalAction g T B u)⟫_ℂ).re| ≤ K * ‖W u‖^2 := hTot L u
  change |(⟪W u, W (totalAction g T B u + (G.op u - lowerClock_insideTotal g T B u))⟫_ℂ).re|
    ≤ (2*K+J) * ‖W u‖^2
  rw [map_add, map_sub, inner_add_right, inner_sub_right, Complex.add_re, Complex.sub_re]
  have hSub : |(⟪W u, W (G.op u)⟫_ℂ).re -
      (⟪W u, W (lowerClock_insideTotal g T B u)⟫_ℂ).re| ≤ J * ‖W u‖^2 + K * ‖W u‖^2 := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add hA hInside)
  exact ((abs_add_le _ _).trans (add_le_add hT hSub)).trans_eq (by ring)

namespace FullCollisionCoreBounds

variable (h : FullCollisionCoreBounds p A)

/-- The realized lower insertion preserves all energy and joint powers
once the total part has the uniform clipped generator bound. -/
theorem lowerClockInsertion_graphs_of_totalClip
    (T : Carrier h.fullSignedRealization ϑ width) (hT : star T.op = -T.op)
    {d : ActiveBands.Data} {B : ℝ}
    (G : LowerClockGatedOperator h.fullSignedPackets A ϑ d B)
    (hrows : LowerOrdinaryRows h.fullSignedPackets A) (hB : 0 ≤ B)
    (V : Op h.fullSignedRealization.H) (hV : V.adjoint = -V)
    (hgate : gate h.fullSignedRealization B * V * gate h.fullSignedRealization B = V)
    (hrel : ∀ u : collisionCoreSubmodule h.fullSignedRealization,
      lowerClock_spliceAction h.fullSignedRealization_generator T G u =
        totalAction h.fullSignedRealization_generator T B u + V u)
    (htotal : ∀ r : ℕ, ∃ C ≥ (0 : ℝ), ∀ L : ℕ, ∀ u : collisionCoreSubmodule h.fullSignedRealization,
      let W := radialClip (radialNumber h.fullSignedRealization) 0 L r
      |(⟪W u, W (totalAction h.fullSignedRealization_generator T B u)⟫_ℂ).re| ≤ C * ‖W u‖^2)
    (s : ℝ) :
    GraphControl h.fullSignedRealization.F.energy ((h.lowerClockInsertion T hT B V hV).run s) ∧
      DS.jointPowers h.fullSignedRealization.F ((h.lowerClockInsertion T hT B V hV).run s) := by
  let x := h.fullSignedRealization
  let F := h.lowerClockSpliceGroup T hT B V hV
  obtain ⟨S, hS, hCore⟩ := lowerClock_spliceGroup_graphCore h T hT B V hV
  refine lower_graphs_of_clip hB _ (h.lowerClockInsertion_difference_in_low T hT B V hV hgate s) ?_
  intro r
  obtain ⟨C, hC, hclip⟩ := lowerSpliceClip h.fullSignedRealization_generator T G
    h.ratio_eq h.mark_radius hrows htotal r
  refine ⟨Real.exp (C * |s|), Real.exp_nonneg _, fun L v => ?_⟩
  let W := radialClip (radialNumber x) 0 L r
  change ‖W (F.U s v)‖ ≤ Real.exp (C * |s|) * ‖W v‖
  refine radialCore_norm_le F hS hCore W hC (fun u hu y hy => ?_) s v
  let u' : collisionCoreSubmodule x := ⟨u, hu⟩
  have he := hy.unique (h.lowerClockSpliceGroup_derivative T hT B V hV u')
  rw [he, ← hrel u']
  exact hclip L u'

end FullCollisionCoreBounds

end QG.Scalar.Scattering
