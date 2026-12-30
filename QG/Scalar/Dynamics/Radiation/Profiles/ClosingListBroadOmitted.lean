import QG.Scalar.Dynamics.Radiation.Profiles.BroadFarLimit

/-! The exact finite correction from the change in the lower raw shell edge. -/

noncomputable section

open Set
open scoped BigOperators Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open private broad_dyads from QG.Scalar.Dynamics.Radiation.Profiles.BroadFarLimit

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a)

/-- Raising the lower shell edge omits a fixed finite set, simultaneously
for every energy window and count cutoff. -/
theorem broad_omitted_window (b : Bool) (j : ℕ) :
    ∃ I : Finset ℕ, (∀ i ∈ I, r (Z.window.d + i) < (r j)^(2/3 : ℝ)) ∧
      ∀ {D : ℝ}, 0 ≤ D → ∀ k : ℕ,
        let Q : Op completedHilbert := (base c).F.energy.P (Iic D)
        let M : Op completedHilbert := (base c).F.number.P (Iic (k : ℝ))
        Q * Y.A false b k 0 * Q - Q * Y.A false b k j * Q =
          broadNewtonSum Y D j false I * M := by
  obtain ⟨I, hI⟩ := broad_dyads Z.window.d 0 b ((r j)^(2/3 : ℝ))
  refine ⟨I, fun i hi => ((hI i).mp hi).2, ?_⟩
  intro D hD k Q M
  let S := Z.window.datedShell completedSectors (Y.U D)
  let f (t i : ℕ) : Op completedHilbert :=
    if newtonRawKeep Z.window.d b t i then S i * M else 0
  let g (i : ℕ) : Op completedHilbert := if i ∈ I then S i * M else 0
  have hZero : (r 0)^(2/3 : ℝ) = 1 := by simp [r]
  have hKeepZero (i : ℕ) :
      newtonRawKeep Z.window.d b 0 i ↔ Nat.sqrt (Z.window.d + i) % 2 = b.toNat := by
    have hR : 1 ≤ r (Z.window.d + i) := one_le_pow₀ (by norm_num)
    simp only [newtonRawKeep, hZero, hR, and_true]
  have hDiff : HasSum (fun i => f 0 i - f j i)
      (Q * Y.A false b k 0 * Q - Q * Y.A false b k j * Q) :=
    ((Y.unmasked b 0).identity_sum hD k).sub ((Y.unmasked b j).identity_sum hD k)
  have hSum : HasSum g (Q * Y.A false b k 0 * Q - Q * Y.A false b k j * Q) := by
    refine hDiff.congr_fun fun i => ?_
    by_cases h₀ : newtonRawKeep Z.window.d b 0 i
    · by_cases hEdge : r (Z.window.d + i) < (r j)^(2/3 : ℝ)
      · have hIn : i ∈ I := (hI i).mpr ⟨h₀, hEdge⟩
        have hj : ¬ newtonRawKeep Z.window.d b j i := fun hi => hEdge.not_ge hi.2
        simp only [f, g, ite_eq_left h₀, ite_eq_right hj, ite_eq_left hIn, sub_zero]
      · have hOut : i ∉ I := fun hi => hEdge ((hI i).mp hi).2
        have hj : newtonRawKeep Z.window.d b j i :=
          ⟨(hKeepZero i).mp h₀, le_of_not_gt hEdge⟩
        simp only [f, g, ite_eq_left h₀, ite_eq_left hj, ite_eq_right hOut, sub_self]
    · have hOut : i ∉ I := fun hi => h₀ ((hI i).mp hi).1
      have hj : ¬ newtonRawKeep Z.window.d b j i :=
        fun hi => h₀ ((hKeepZero i).mpr hi.1)
      simp only [f, g, ite_eq_right h₀, ite_eq_right hj, ite_eq_right hOut, sub_zero]
  have hFinite : HasSum g (∑ i ∈ I, g i) :=
    hasSum_sum_of_ne_finset_zero fun i hi => ite_eq_right hi
  calc
    _ = ∑ i ∈ I, g i := hSum.unique hFinite
    _ = ∑ i ∈ I, S i * M := Finset.sum_congr rfl fun i hi => ite_eq_left hi
    _ = broadNewtonSum Y D j false I * M := by
      simp only [broadNewtonSum, Bool.false_eq_true, ite_false, one_mul, mul_one, Finset.sum_mul, S]

end QG.Scalar.Dynamics.Radiation
