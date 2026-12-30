import QG.Scalar.Scattering.Products.FieldClockLift
import QG.Scalar.Scattering.LowerClock.LowerClockFullEnds

/-! The installed angular operator preserves the positive split terms at
either end. Both cutoffs are removed in operator norm. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands
open Canonical.LowerClock (cut)

open private lowerClock_cutKernel from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private lowerClock_bandSlotBounds from QG.Scalar.Scattering.LowerClock.LowerClockBandSlots
open private lowerClock_cut_adjoint from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry
open private lowerClock_cut_count lowerClock_cut_idempotent
  from QG.Scalar.Scattering.LowerClock.LowerClockBandCompression

variable {c : Constants} {x : Realized c}

theorem fieldForm_band (p : Packets x) (A : CollisionData) (d : Data)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A) (ϑ : Cutoff) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ (b N : ℕ) (out : Bool),
      FieldForm x out (fun u v => LowerClock.band p A ϑ d b N (cut x B N u) (cut x B N v)) := by
  obtain ⟨E,hE,h⟩ := lowerClock_bandSlotBounds p A d hA hS hrows
  refine ⟨E,hE,fun B hB b N out => ?_⟩
  dsimp only [LowerClock.band]
  apply FieldForm.sum
  intro r _
  apply FieldForm.sum
  intro s _
  apply FieldForm.sum
  intro n hn
  have hn' := Finset.mem_range.mp hn
  rw [show r-n = 2+(r-n-2) by omega, show s-n = 2+(s-n-2) by omega]
  obtain ⟨C,_,_,hC⟩ := h (gateActiveCap c B n)
    ⟨gateActiveCap_pos hB.1 n,(gateActiveCap_le n).trans hB.2⟩ (r-n-2) (s-n-2) n
  exact fieldForm_active p ϑ (width_bounds d b) _ B n N (fun _ _ => C b) (hC b) out

/-- The operator is the same one selected by the canonical entry test. -/
theorem fieldFamilies_gated (p : Packets x) (A : CollisionData) (d : Data)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A) (ϑ : Cutoff) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ (G : LowerClockGatedOperator p A ϑ d B) (out : Bool),
      FieldAction out (fieldFamilies x) (fieldFamilies x) G.op := by
  obtain ⟨E₁,h₁,hf⟩ := fieldForm_band p A d hA hS hrows ϑ
  obtain ⟨E₂,h₂,hs⟩ := lowerClock_bandOperators p A ϑ d hA hS hrows
  obtain ⟨E₃,h₃,hn⟩ := lowerClock_gatedCompression_tendsto p A d ϑ hA hS hrows
  refine ⟨min E₁ (min E₂ E₃), lt_min h₁ (lt_min h₂ h₃), fun B hB G out => ?_⟩
  obtain ⟨hB₁,hB₂,hB₃⟩ := (show B ≤ E₁ ∧ B ≤ E₂ ∧ B ≤ E₃ by
    simpa only [le_min_iff] using hB.2)
  obtain ⟨R,_,hsum,hentry⟩ := hs B ⟨hB.1,hB₂⟩ G
  apply fieldFamilies_limit (hn B ⟨hB.1,hB₃⟩ G)
  intro N
  let P := cut x B N
  let C := ContinuousLinearMap.mulLeftRight ℂ (Op x.H) P P
  refine fieldFamilies_hasSum (C.hasSum hsum) fun b => ?_
  apply (hf B ⟨hB.1,hB₁⟩ b N out).action
  intro u v
  have hP : P.adjoint = P := lowerClock_cut_adjoint B N
  rw [ContinuousLinearMap.mulLeftRight_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    ← P.adjoint_inner_left, hP]
  let q (w : x.H.E) : collisionCoreSubmodule x :=
    ⟨P w,N,B,LowerClock.cut_boundedEnergy x B N w,lowerClock_cut_count B N w⟩
  have h := hentry b N (q u) (q v) (lowerClock_cut_count B N u) (lowerClock_cut_count B N v)
  change ⟪P v,R b (P u)⟫_ℂ = LowerClock.band p A ϑ d b N (P (P u)) (P (P v)) at h
  rwa [lowerClock_cut_idempotent, lowerClock_cut_idempotent] at h

end QG.Scalar.Scattering
