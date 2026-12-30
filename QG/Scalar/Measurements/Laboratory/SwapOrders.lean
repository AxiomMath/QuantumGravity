import QG.Scalar.Measurements.Laboratory.SwapWindows
import QG.Scalar.Measurements.Laboratory.SwapExcess
import QG.Scalar.Integration.Propagation.RegisteredFamilyPowers

/-! The laboratory swap has no energy order loss on either sign.
On the joint graphs, use the old count on the unmodified complement. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory.ElementaryPlan.Swap

open ScalarModel Boson QG.Scalar.Integration
open Scattering.RadialRegistration (base)
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility
open private powerOrder_trans from QG.Scalar.Integration.Placement.RelativeOrders

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {c : Constants} {P Q : ℕ → JointPrice} {Y : ElementaryPlan c P Q}
    {U : Unitary completedHilbert completedHilbert} (h : Y.Swap U)

include h

/-- Orthogonality against the two exchanged subspaces suffices. -/
theorem fixes_of_orthogonal (v : completedHilbert.E)
    (source : ∀ j, Y.start ≤ j → ∀ w, ⟪Y.cut j w, v⟫_ℂ = 0)
    (target : ∀ j w, ⟪U (Y.cut j w), v⟫_ℂ = 0) :
    U v = v := by
  refine h.fixes v (fun j => ?_) (fun j => ?_)
  · by_cases hj : Y.start ≤ j
    · exact apply_eq_zero_of_inner (x := base c) (Y.project j).1 (source j hj)
    · rw [show Y.cut j = 0 from dite_eq_right hj, zero_apply]
  · apply apply_eq_zero_of_inner (x := base c) (Y.project j).1
    intro w
    exact (U.inner_map_map (Y.cut j w) (U v)).symm.trans
      ((congrArg (fun z => ⟪U (Y.cut j w), z⟫_ℂ) (h.involutive v)).trans (target j w))

theorem excess :
    ∃ K ≥ (0 : ℝ), ∀ v, ExcessCount (base c) 1000 K v → U v = v := by
  obtain ⟨K, hK, hCut⟩ := swap_excess c
  refine ⟨K,hK,fun v hv => h.fixes_of_orthogonal v (fun j hj w => ?_) (fun j w => ?_)⟩
  · exact hCut v hv j _ (.inl ⟨(Y.ready j hj).1.1, projection_supported (Y.tests hj).1 w⟩)
  · exact hCut v hv j _ (.inr (h.image j w))

/-- The same swap pays the polynomial price on the full sums at every
order and the two separate power bounds on energy and number. -/
theorem growth :
    let S := completedSectors.jointEnergy c.hbar 1
    CutGrowth S (unitaryOp U) 1000 ∧ CutGrowth S (unitaryOp U.symm) 1000 ∧
      JointOrders (base c).F U := by
  obtain ⟨K,hK,hFix⟩ := h.excess
  have hInv (v : completedHilbert.E) (hv : ExcessCount (base c) 1000 K v) :
      U.symm v = v := U.symm_apply_eq.mpr (hFix v hv).symm
  obtain ⟨hf, hi⟩ := h.energy
  have hm : 1 ≤ (1000 : ℕ) := by decide
  have hg := CutGrowth.joint (x := base c) hf le_rfl hm hK hFix
  have hr := CutGrowth.joint (x := base c) hi le_rfl hm hK hInv
  rw [one_mul, Nat.cast_ofNat] at hg hr
  exact ⟨hg, hr, CutGrowth.number (x := base c) hf (by norm_num) hm hK hFix,
    CutGrowth.number (x := base c) hi (by norm_num) hm hK hInv⟩

local notation "E" => baseEnergy c

theorem powers (t : ℝ) (ht : 0 ≤ t) :
    PowerOrderOn E U univ t t ∧ PowerOrderOn E U.symm univ t t := by
  have hE : (base c).F.energy.nonnegative := (elementaryBoundary c).free.positive
  obtain ⟨hf, hi⟩ := h.energy
  have hF := hf.power hE zero_lt_one ht
  have hI := hi.power hE zero_lt_one ht
  rw [one_mul] at hF hI
  exact ⟨hF,hI⟩

/-- Inserting the laboratory into the placement preserves the full
forward estimates and every positive inverse slack used at registration. -/
theorem placementOrders {V : Unitary completedHilbert completedHilbert}
    (hV : JointOrders (base c).F V)
    (place : ∀ t, 0 < t → PowerOrderOn E V univ t t)
    (reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E V.symm univ (t+η) t) :
    JointOrders (base c).F (V.trans U) ∧
      (∀ t, 0 < t → PowerOrderOn E (V.trans U) univ t t) ∧
      (∀ t η, 0 < t → 0 < η → PowerOrderOn E (V.trans U).symm univ (t+η) t) := by
  refine ⟨hV.compose h.growth.2.2, fun t ht => ?_, fun t η ht hη => ?_⟩
  · exact powerOrder_trans (place t ht) (h.powers t ht.le).1
  · exact powerOrder_trans (h.powers (t+η) (add_pos ht hη).le).2 (reverse t η ht hη)

end QG.Scalar.Measurements.Laboratory.ElementaryPlan.Swap
