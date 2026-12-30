import QG.Scalar.Scattering.LowerClock.FieldCompression
import QG.Scalar.Scattering.LowerClock.FieldBaseSlots
import QG.Scalar.Scattering.Collision.Generators.OrdinaryPairTail

/-! Valence truncation for the ordinary lift on positive split families.
For fixed valence the output count cut is exact on the full time family.
The remaining limit is in operator norm at any finite laboratory ceiling. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private OrdinaryBandReserve.countBound higherOrdinaryBlock_liftIntegrable_of_univ
  from QG.Scalar.Scattering.Collision.Generators.OrdinaryDegreeTail

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

theorem fieldFamilies_count {u : ℝ → x.H.E} (hu : u ∈ fieldFamilies x) :
    ∃ N, ∀ t, finiteCount x N (u t) := by
  obtain ⟨N,h⟩ := (fieldFamilies_wave hu).1
  exact ⟨N,fun t => (finiteCount_iff _ _).mpr fun n hn => h n hn t⟩

namespace FullCollisionCoreBounds
variable (h : FullCollisionCoreBounds p A) (hr : OrdinaryBandReserve p A)

private theorem fieldSelected_core (S : Set ℕ) (D : ℝ) (u : collisionCoreSubmodule x) :
    h.selectedOrdinaryBandOperator hr S D u =
      collisionLiftCoreOperator (symmetric_higherOrdinaryBlock A c S)
        (higherOrdinaryBlock_liftIntegrable_of_univ h.integrable_ordinary S)
        (OrdinaryBandReserve.countBound hr S) (energyCutCore D u) :=
  collisionBandOperator_apply_core _ _ _
    (tsum_nonneg (ordinaryDegreeBudget_nonneg (mul_nonneg (vertex_pos c).le
      (le_max_right D 0)) _ _)) (hr.bandBound S D) u

private theorem fieldSelected_cut (S : Set ℕ) (D : ℝ) :
    h.selectedOrdinaryBandOperator hr S D * x.F.energy.P (Iic D) =
      h.selectedOrdinaryBandOperator hr S D := by
  let T := h.selectedOrdinaryBandOperator hr S D
  let P := x.F.energy.P (Iic D)
  apply DFunLike.coe_injective
  change (fun w : x.H.E => T (P w)) = fun w => T w
  apply Continuous.ext_on (dense_collisionCore x) (T.continuous.comp P.continuous) T.continuous
  intro u hu
  let v : collisionCoreSubmodule x := ⟨u,hu⟩
  change T (x.F.energy.P (Iic D) v) = T v
  rw [← energyCutCore_coe D v, h.fieldSelected_core, h.fieldSelected_core]
  rw [show energyCutCore D (energyCutCore D v) = energyCutCore D v from
    Subtype.ext ((energyCutCore_coe D _).trans (energyCutCore_mem D v))]

private theorem fieldSelected_exact (d n : ℕ) (D : ℝ) (u : x.H.E) (hu : finiteCount x n u) :
    let T := h.selectedOrdinaryBandOperator hr (Iic d) D
    let C := collisionCompressionCut x D (n+d)
    (C * T * C) u = T u := by
  intro T C
  let w := compressionInput x D (n+d) u
  have hw : (w : x.H.E) = x.F.energy.P (Iic D) u := by
    have hc : finiteCount x (n+d) u := (finiteCount_iff _ _).mpr fun k hk =>
      (finiteCount_iff _ _).mp hu k (by omega)
    exact congrArg (x.F.energy.P (Iic D)) hc
  have hn : finiteCount x n w := by
    rw [hw, ← show (compressionInput x D n u : x.H.E) = x.F.energy.P (Iic D) u from
      congrArg (x.F.energy.P (Iic D)) hu]
    exact compressionInput_count D n u
  have he := compressionInput_energy (x := x) D (n+d) u
  have hfix : energyCutCore D w = w := Subtype.ext ((energyCutCore_coe D w).trans he)
  have hT : T w = T u := by
    rw [hw, ← mul_apply_eq_comp, h.fieldSelected_cut]
  change C (T w) = T u
  rw [← hT, h.fieldSelected_core, hfix]
  apply collisionCompressionCut_fixed (collisionLiftCoreOperator_energy _ _ _ D w he)
  apply collisionLiftCoreOperator_count_of_upper_jump _ d _ _ _ w hn
  intro r s hs
  simp [higherOrdinaryBlock, show ¬ r+s ≤ d by omega]

theorem fieldSelected (hrows : LowerOrdinaryRows p A) (ϑ : LogMass.Cutoff) (d : ℕ)
    {D : ℝ} (hD : 0 ≤ D) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (h.selectedOrdinaryBandOperator hr (Iic d) D) := by
  intro u hu
  obtain ⟨n,hn⟩ := fieldFamilies_count hu
  let T := h.selectedOrdinaryBandOperator hr (Iic d) D
  let C := collisionCompressionCut x D (n+d)
  have hC : FieldAction out (fieldFamilies x) (fieldFamilies x) (C*T*C) := by
    apply ((fieldOrdinarySlots hrows (Iic d) hD).core ϑ (n+d) out).action
    intro v w
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← C.adjoint_inner_left,
      show C.adjoint = C from (collisionCompressionCut_selfAdjoint x D (n+d)).adjoint_eq]
    let z := compressionInput x D (n+d) v
    have hfix : energyCutCore D z = z :=
      Subtype.ext ((energyCutCore_coe D z).trans (compressionInput_energy D (n+d) v))
    exact (h.selectedOrdinaryBandOperator_core_inner hr (Iic d) D z
      (compressionInput x D (n+d) w)).trans (by rw [hfix])
  have eq : (fun t => (C*T*C) (u t)) = fun t => T (u t) :=
    funext fun t => h.fieldSelected_exact hr d n D (u t) (hn t)
  exact eq ▸ hC u hu

include hr in
theorem fieldOrdinary (hrows : LowerOrdinaryRows p A) (ϑ : LogMass.Cutoff)
    {D : ℝ} (hD : 0 ≤ D) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (h.ordinaryBandOperator D) := by
  have ht : Tendsto (fun d : ℕ => h.selectedOrdinaryBandOperator hr (Iic d) D)
      atTop (𝓝 (h.ordinaryBandOperator D)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) ?_
      (ordinaryDegreeBudget_tail_tendsto (mul_nonneg (vertex_pos c).le hD))
    intro d
    rw [dist_comm, dist_eq_norm, h.ordinaryBandOperator_eq_selected_add hr (Iic d) D,
      add_sub_cancel_left, compl_Iic]
    exact h.selectedOrdinaryBandOperator_norm_le hr (Ioi d) hD
  exact fieldFamilies_limit ht fun d => h.fieldSelected hr hrows ϑ d hD out

theorem fieldBase (ϑ : LogMass.Cutoff) {D : ℝ} (hD : 0 ≤ D) (N : ℕ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (h.baseOneStepLift.compression D N) := by
  have hs : FieldSlotBounds p (adjustedPairAndMarksBlock A c) D :=
    fieldBaseSlots p A h.ratio_eq h.mark_radius D hD
  apply (hs.core ϑ N out).action
  intro u v
  let C := collisionCompressionCut x D N
  change ⟪v,C (h.baseCoreOperator (compressionInput x D N u))⟫_ℂ = _
  rw [← C.adjoint_inner_left,
    show C.adjoint = C from (collisionCompressionCut_selfAdjoint x D N).adjoint_eq]
  exact collisionLiftCoreOperator_inner _ _ _ (compressionInput x D N u) (compressionInput x D N v)

include hr in
theorem fieldFull (hrows : LowerOrdinaryRows p A) (ϑ : LogMass.Cutoff)
    {D : ℝ} (hD : 0 ≤ D) (N : ℕ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (h.fullBandCompression D N) :=
  (h.fieldBase ϑ hD N out).add (((fieldFamilies_number x N out).mul
    (h.fieldOrdinary hr hrows ϑ hD out)).mul (fieldFamilies_number x N out))

end FullCollisionCoreBounds

end QG.Scalar.Scattering
