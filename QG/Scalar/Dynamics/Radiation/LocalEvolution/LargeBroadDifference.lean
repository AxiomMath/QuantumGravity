import QG.Scalar.Integration.Experiments.RegisteredNewtonRows
import QG.Scalar.Fields.Newton.Profiles.NewtonColourLocalMiddle
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! The finite Newton correction on a fixed input column. -/

noncomputable section

open Set MeasureTheory
open scoped Classical
open QG.ScalarModel QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 4096

/-- If all retained rows outside a finite set agree on the input column,
the two installed series differ on it by precisely that finite sum. -/
theorem broad_newton_difference
    {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a) {D : ℝ} (hD : 0 ≤ D) (j : ℕ) (b : Bool)
    (P : Op completedHilbert) (hP : NewtonColourMask c P)
    (I : Finset ℕ) (hI : ∀ i ∈ I, newtonRawKeep Z.window.d b j i)
    (n : ℕ) (v : completedHilbert.E) (hv : finiteCount (base c) n v) :
    let S := Z.window.datedShell completedSectors (Y.U D)
    let Q : Op completedHilbert := (base c).F.energy.P (Iic D)
    (∀ i, newtonRawKeep Z.window.d b j i → i ∉ I →
      (Y.mask j i * S i * Y.mask j i) v = (P * S i * P) v) →
    (Q * Y.A true b n j * Q) v = (P * (Q * Y.A false b n j * Q) * P) v +
      (∑ i ∈ I, Y.mask j i * S i * Y.mask j i) v - P ((∑ i ∈ I, S i) (P v)) := by
  intro S Q hAgree
  let keep := newtonRawKeep Z.window.d b j
  let J : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  let T (i : ℕ) := Y.mask j i * S i * Y.mask j i
  have hVector {X : ℕ → Op completedHilbert} {A : Op completedHilbert}
      (hSum : HasSum (fun i => if keep i then X i * J else 0) A)
      {u : completedHilbert.E} (hu : J u = u) :
      HasSum (fun i => if keep i then X i u else 0) (A u) := by
    have hEval := (ContinuousLinearMap.apply ℂ completedHilbert.E u).hasSum hSum
    refine hEval.congr_fun fun i => ?_
    by_cases hi : keep i
    · simp only [ite_eq_left hi, ContinuousLinearMap.apply_apply, mul_apply_eq_comp, hu]
    · simp only [ite_eq_right hi, ContinuousLinearMap.apply_apply, zero_apply]
  have hMasked : HasSum (fun i => if keep i then T i v else 0) ((Q * Y.A true b n j * Q) v) :=
    hVector ((Y.masked b j).window D hD n) hv
  have hUnmasked := hVector (X := S) ((Y.unmasked b j).identity_sum hD n) (hP.count hv)
  have hCarrier : HasSum (fun i => if keep i then (P * S i * P) v else 0)
      ((P * (Q * Y.A false b n j * Q) * P) v) := by
    refine (P.hasSum hUnmasked).congr_fun fun i => ?_
    by_cases hi : keep i
    · simp only [ite_eq_left hi, mul_apply_eq_comp]
    · simp only [ite_eq_right hi, map_zero]
  let diff (i : ℕ) := if keep i then T i v - (P * S i * P) v else 0
  have hDiff : HasSum diff
      ((Q * Y.A true b n j * Q) v - (P * (Q * Y.A false b n j * Q) * P) v) := by
    refine (hMasked.sub hCarrier).congr_fun fun i => ?_
    by_cases hi : keep i
    · simp only [diff, ite_eq_left hi]
    · simp only [diff, ite_eq_right hi, sub_zero]
  have hFinite : HasSum diff (∑ i ∈ I, diff i) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    by_cases hk : keep i
    · simp only [diff, ite_eq_left hk, T, hAgree i hk hi, sub_self]
    · exact ite_eq_right hk
  have hSum : (∑ i ∈ I, diff i) = (∑ i ∈ I, T i) v - P ((∑ i ∈ I, S i) (P v)) := calc
    _ = ∑ i ∈ I, (T i v - (P * S i * P) v) :=
      Finset.sum_congr rfl fun i hi => ite_eq_left (hI i hi)
    _ = _ := by
      simp only [Finset.sum_sub_distrib, sum_apply,
        mul_apply_eq_comp, map_sum]
  calc
    _ = ((∑ i ∈ I, T i) v - P ((∑ i ∈ I, S i) (P v))) +
        (P * (Q * Y.A false b n j * Q) * P) v :=
      sub_eq_iff_eq_add.mp ((hDiff.unique hFinite).trans hSum)
    _ = _ := by change _ = _ + (∑ i ∈ I, T i) v - _; abel

end QG.Scalar.Dynamics.Radiation
