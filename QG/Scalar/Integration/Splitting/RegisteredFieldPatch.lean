import QG.Scalar.Scattering.Transport.FieldCellPartition
import QG.Scalar.Scattering.UpperClock.Operators.FieldOperatorLimits
import QG.Scalar.Scattering.Delay.DelayFockTransfer
import QG.Scalar.Scattering.Gram
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

/-! Passing field action and free decay through a disjoint energy partition. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Recognition Scattering Canonical.CellFrame
open private fieldEnergy_family_norm_le from QG.Scalar.Scattering.LowerClock.FieldFamilyCut
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false

private theorem patch_approx {c : Constants} (x : Realized c) (J : ℕ → Set ℝ)
    (hJ : ∀ j, MeasurableSet (J j)) (hApart : Pairwise fun i j => Disjoint (J i) (J j))
    (v : x.H.E) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℕ, ‖v - (x.F.energy.P (⋃ j, J j)ᶜ v + ∑ j ∈ s, x.F.energy.P (J j) v)‖ < ε := by
  let E := x.F.energy
  let D := ⋃ j, J j
  have hsum : Tendsto (fun s : Finset ℕ => ∑ j ∈ s, E.P (J j) v) atTop (𝓝 (E.P D v)) :=
    E.add J hJ hApart v
  have hlim := (tendsto_const_nhds (x := E.P Dᶜ v)).add hsum
  rw [add_comm (E.P Dᶜ v), outer_projection_compl E (MeasurableSet.iUnion hJ) v] at hlim
  obtain ⟨s, hs⟩ := ((Metric.tendsto_nhds.mp hlim) ε hε).exists
  exact ⟨s, by simpa only [Pi.add_apply, dist_eq_norm, norm_sub_rev] using hs⟩

/-- A unitary with field action on each energy window has the same action
on the full family space when it fixes the remaining energy sector. -/
theorem fieldAction_patch {c : Constants} (x : Realized c) (J : ℕ → Set ℝ)
    (hJ : ∀ j, MeasurableSet (J j)) (hApart : Pairwise fun i j => Disjoint (J i) (J j))
    (Q : Unitary x.H x.H) (A : ℕ → Unitary x.H x.H)
    (hOn : ∀ j v, Q (x.F.energy.P (J j) v) = A j (x.F.energy.P (J j) v))
    (hOff : ∀ v, Q (x.F.energy.P (⋃ j, J j)ᶜ v) = x.F.energy.P (⋃ j, J j)ᶜ v)
    (out : Bool)
    (hLocal : ∀ j, FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (A j))) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp Q) := by
  let R := (⋃ j, J j)ᶜ
  let E := x.F.energy
  have hR : MeasurableSet R := (MeasurableSet.iUnion hJ).compl
  apply FieldAction.families
  intro k e v
  change (fun t => Q (e.family x v t)) ∈ fieldClose out (fieldFamilies x)
  apply fieldClose_approx
  intro ε hε
  obtain ⟨s, hs⟩ := patch_approx x J hJ hApart v hε
  let w := E.P R v + ∑ j ∈ s, E.P (J j) v
  have hComp (t : ℝ) : Q (e.family x (E.P R v) t) = e.family x (E.P R v) t := by
    rw [e.energy x hR, hOff]
  have hCell (j : ℕ) (t : ℝ) :
      Q (e.family x (E.P (J j) v) t) = A j (e.family x (E.P (J j) v) t) := by
    rw [e.energy x (hJ j), hOn]
  have hRead : (fun t => Q (e.family x w t)) =
      e.family x (E.P R v) + ∑ j ∈ s, fun t => A j (e.family x (E.P (J j) v) t) := by
    funext t
    have he : e.family x w t =
        e.family x (E.P R v) t + ∑ j ∈ s, e.family x (E.P (J j) v) t := by
      simp only [w, FieldEnergy.family, map_add, map_sum]
    rw [he, map_add, map_sum, hComp, Pi.add_apply, Finset.sum_apply]
    exact congrArg (e.family x (E.P R v) t + ·) (Finset.sum_congr rfl fun j _ => hCell j t)
  have hw : (fun t => Q (e.family x w t)) ∈ fieldClose out (fieldFamilies x) := by
    rw [hRead]
    exact (fieldClose out (fieldFamilies x)).add_mem
      (fieldClose_base out (e.mem x (E.P R v)))
      (Submodule.sum_mem _ fun j _ => hLocal j _ (e.mem x (E.P (J j) v)))
  refine ⟨_, hw, Eventually.of_forall fun t => ?_⟩
  rw [← map_sub, Q.norm_map,
    show e.family x v t - e.family x w t = e.family x (v - w) t from
      (map_sub (fieldSectorPhase x e.measurable t) v w).symm]
  exact (fieldEnergy_family_norm_le x e (v - w) t).trans hs.le

/-- The patched unitary's difference from the identity tends to zero on
each signed free orbit if the local differences do. -/
theorem decaysOnFree_patch {c : Constants} (x : Realized c) (J : ℕ → Set ℝ)
    (hJ : ∀ j, MeasurableSet (J j)) (hApart : Pairwise fun i j => Disjoint (J i) (J j))
    (Q : Unitary x.H x.H) (A : ℕ → Unitary x.H x.H)
    (hOn : ∀ j v, Q (x.F.energy.P (J j) v) = A j (x.F.energy.P (J j) v))
    (hOff : ∀ v, Q (x.F.energy.P (⋃ j, J j)ᶜ v) = x.F.energy.P (⋃ j, J j)ᶜ v)
    (hLocal : ∀ j, decaysOnFree x (unitaryOp (A j) - 1)) :
    decaysOnFree x (unitaryOp Q - 1) := by
  let E := x.F.energy
  let R := (⋃ j, J j)ᶜ
  let D : Op x.H := unitaryOp Q - 1
  have hR : MeasurableSet R := (MeasurableSet.iUnion hJ).compl
  have hNorm (v : x.H.E) : ‖D v‖ ≤ 2 * ‖v‖ := by
    change ‖Q v - v‖ ≤ 2 * ‖v‖
    calc
      _ ≤ ‖Q v‖ + ‖v‖ := norm_sub_le _ _
      _ = _ := by rw [Q.norm_map, two_mul]
  intro out v
  change Tendsto (fun t => D (x.F.free t v)) (times out) (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨s, hs⟩ := patch_approx x J hJ hApart v (show 0 < ε / 4 by positivity)
  let w := E.P R v + ∑ j ∈ s, E.P (J j) v
  have hComp (t : ℝ) : D (x.F.free t (E.P R v)) = 0 := by
    change Q (x.F.free t (E.P R v)) - x.F.free t (E.P R v) = 0
    rw [← delayFreeCommutation_of_energyProjection x hR, hOff, sub_self]
  have hCell (j : ℕ) (t : ℝ) :
      D (x.F.free t (E.P (J j) v)) = (unitaryOp (A j) - 1) (x.F.free t (E.P (J j) v)) := by
    change Q (x.F.free t (E.P (J j) v)) - x.F.free t (E.P (J j) v) =
      A j (x.F.free t (E.P (J j) v)) - x.F.free t (E.P (J j) v)
    rw [← delayFreeCommutation_of_energyProjection x (hJ j), hOn]
  have hRead (t : ℝ) :
      D (x.F.free t w) = ∑ j ∈ s, (unitaryOp (A j) - 1) (x.F.free t (E.P (J j) v)) := by
    simp only [w, map_add, map_sum, hComp, zero_add, hCell]
  have hFinite : Tendsto (fun t => D (x.F.free t w)) (times out) (𝓝 0) := by
    simp_rw [hRead]
    simpa only [Finset.sum_const_zero, times] using
      tendsto_finsetSum s (fun j _ => hLocal j out (E.P (J j) v))
  have hTail (t : ℝ) : ‖D (x.F.free t v) - D (x.F.free t w)‖ ≤ 2 * ‖v - w‖ := by
    rw [← map_sub, ← map_sub]
    exact (hNorm _).trans_eq (congrArg (2 * ·) (free_norm (x := x) t (v - w)))
  filter_upwards [Metric.tendsto_nhds.mp hFinite (ε / 2) (half_pos hε)] with t ht
  rw [dist_zero_right] at ht ⊢
  calc
    _ ≤ ‖D (x.F.free t v) - D (x.F.free t w)‖ + ‖D (x.F.free t w)‖ := by
      simpa only [sub_zero] using norm_sub_le_norm_sub_add_norm_sub
        (D (x.F.free t v)) (D (x.F.free t w)) 0
    _ < ε := by
      have hs' : ‖v - w‖ < ε / 4 := hs
      linarith only [hTail t, hs', ht]

end QG.Scalar.Integration.RegisteredSplitting
