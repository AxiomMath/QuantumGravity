import QG.Scalar.Integration.Splitting.RegisteredGroupPatch
import QG.Scalar.Integration.Splitting.RegisteredGroupCount
import QG.Scalar.Integration.Splitting.RegisteredGroupGuards
import QG.Scalar.Integration.Splitting.RegisteredGroupExtension
import QG.Scalar.Integration.LocalTests.RegisteredRawColours

/-! On the two installed colour evolutions, keep all singleton partitions until after the
common hidden motion has cancelled. `sp:I:qu:matching` and `sp:I:qu:outer`. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open RegisteredConversionWindow (narrow_borel wide_borel)
open RegisteredSubtraction (middle)
open private visibleProjection_star from QG.Scalar.Integration.LocalTests.RegisteredColourVisible

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
    {A : Set ℝ} {C B : ℝ} {out : Bool} {V : Unitary completedHilbert completedHilbert}

local notation "act" => FieldAction out (groupFamilies (base c)) (groupFamilies (base c))

/-- Only group inputs with at least five legs reach the hidden or raw
row. In particular a bare one-particle orbit is never split there. -/
def groupInput (c : Constants) : Op completedHilbert :=
  let P : Op completedHilbert := (base c).F.number.P (Iic 4)
  1 - P

private theorem input_visible (c : Constants) (visible j : ℕ) (stage : ℕ → ℕ) :
    groupInput c * outerVisibleCarrierProjection completedSectors c visible j stage =
      outerVisibleCarrierProjection completedSectors c visible j stage := by
  let P : Op completedHilbert := (base c).F.number.P (Iic 4)
  let D := outerVisibleCarrierProjection completedSectors c visible j stage
  have hP : P * P = P := by
    change (base c).F.number.P (Iic 4) * (base c).F.number.P (Iic 4) = (base c).F.number.P (Iic 4)
    rw [← (base c).F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hZero : D * P = 0 := by
    refine ContinuousLinearMap.ext fun v => outerVisibleCarrierProjection_low_count
      (x := base c) completedSectors rfl visible j stage (v := P v) ?_
    change (base c).F.number.P (Iic ((4 : ℕ) : ℝ)) (P v) = P v
    rw [Nat.cast_ofNat]
    exact DFunLike.congr_fun hP v
  have hD : star D = D := (visibleProjection_star c visible j stage).isSelfAdjoint.star_eq
  have hS : star P = P := ((base c).F.number.symm _ measurableSet_Iic).star_eq
  have hLeft : P * D = 0 := by
    simpa only [star_mul, hS, hD, star_zero] using congrArg star hZero
  change (1 - P) * D = D
  rw [sub_mul, one_mul, hLeft, sub_zero]

private theorem input_mul {R P : Op completedHilbert}
    (hp : groupInput c * P = P) (h : act (R * groupInput c)) (hP : act P) :
    act (R * P) := by
  rw [← hp, ← mul_assoc]
  exact h.mul hP

private theorem visibleSum_group (I : Finset ℕ) (hI : ∀ j ∈ I, visible ≤ j)
    (hK : ∀ j ≥ visible, ∀ n, act (K n j * groupInput c)) (stage : ℕ → ℕ) (n : ℕ) :
    act (visibleSum c visible stage K I n) := by
  unfold visibleSum
  refine FieldAction.sum _ _ fun j hj => ?_
  have hD := visible_group c visible j stage out
  rw [mul_assoc]
  exact hD.mul (input_mul (input_visible c visible j stage) (hK j (hI j hj) n) hD)

private theorem interval_group (g : Interval c s visible first stage K near T C A)
    (hA : MeasurableSet A) (hK : ∀ j ≥ visible, ∀ n, act (K n j * groupInput c))
    (hNear : ∀ j ≥ first, act (near j))
    (hD : ∀ j ≥ first, act (difference c visible stage T j)) (t : ℝ) :
    GroupPair (base c) out (g.flow t) := by
  obtain ⟨d, _, hd⟩ := g.cutoffs
  have hM (n : ℕ) : act (matrix c s visible first stage K near T A d n) := by
    have hP := groupFamilies_energy (base c) hA out
    have hV := visibleSum_group (commonIndices c visible d)
      (fun _ hj => (Finset.mem_Ico.mp hj).1) hK stage n
    have hS : act (∑ j ∈ subtractedIndices c first d,
        polarized c s j (interior c visible stage near T j)) := by
      refine FieldAction.sum _ _ fun j hj => ?_
      have hFirst := (Finset.mem_Ico.mp hj).1
      have hG := subtraction_group c visible (r j) ((stage j : ℝ)^(-(3 / 4) : ℝ)) out
      have hL := hNear j hFirst
      have hInt := (((hG.mul hL).mul (hD j hFirst)).mul hL).mul hG
      have hN := energy_bounded_group c (bbMul (narrow_borel c s j) (narrow_borel c s j)) out
      have hW := energy_bounded_group c (wide_borel c j) out
      exact (((hN.mul hInt).mul hW).add ((hW.mul hInt).mul hN)).smul (1 / 2)
    exact (hP.mul (hV.add hS)).mul hP
  refine ⟨hd.group_action hM t, ?_⟩
  have hInv := hd.group_action hM (-t)
  rw [← g.inverse] at hInv
  exact hInv

private theorem installed_group (h : Installed c s visible first stage K near T C B V)
    (hB : 0 < B) (hK : ∀ j ≥ visible, ∀ n, act (K n j * groupInput c))
    (hNear : ∀ j ≥ first, act (near j))
    (hD : ∀ j ≥ first, act (difference c visible stage T j)) :
    GroupPair (base c) out V := by
  obtain ⟨D, G, U, X, hU, rfl, hGraph, hOff, hOn⟩ := h
  let t := -1 / c.hbar
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  refine outerDyadic_group (base c) hB (U t) X (fun j => (D.slab j).flow t)
    (fun j => D.boundary j t) (D.slab_apply hB hU hGraph t) hOff hOn
    (fun j => ((D.slab j).support (hI j)).2 t) (fun j => D.boundary_reduce hB j t) out
    (fun j => interval_group (D.slab j) (hI j) hK hNear hD t) ?_
  intro j
  exact (interval_group (D.full j) (hJ j) hK hNear hD t).trans
    ((interval_group (D.left j) ((hJ j).inter (hI j)) hK hNear hD (-t)).trans
      (interval_group (D.right j) ((hJ j).inter (hI (j+1))) hK hNear hD (-t)))

/-- The series readback identifies the installed middle
operator on every count. Both signs use the same two colours. -/
theorem FromRows.groupPair {K₀ A₀ : Bool → ℕ → ℕ → Op completedHilbert}
    {T₀ : Bool → ℕ → Op completedHilbert}
    (h : FromRows c s visible first stage K₀ A₀ near T₀ C B V)
    (hB : 0 < B) (hFirst : visible + 7 ≤ first)
    (hSelect : ∀ j ≥ first, ∀ v : completedHilbert.E, let w := middle c visible stage j v
      ∑ i ∈ Finset.Icc (j - 7) (j + 4),
        outerVisibleCarrierProjection completedSectors c visible i stage w = w)
    (hK : ∀ b j, visible ≤ j → ∀ n, act (K₀ b n j * groupInput c))
    (hNear : ∀ j ≥ first, act (near j))
    (hA : ∀ b j, first ≤ j → ∀ n, act (A₀ b n j * groupInput c)) :
    GroupPair (base c) out V := by
  have hDiff (b : Bool) (j : ℕ) (hj : first ≤ j) :
      act (difference c visible stage (T₀ b) j) := by
    have hRow (n : ℕ) (v : completedHilbert.E) (hv : finiteCount (base c) n v) :
        difference c visible stage (T₀ b) j v = middleRow c visible stage (K₀ b) (A₀ b) j n v :=
      (h.read b j hj n v hv).trans
        (middleRow_series c visible stage (K₀ b) (A₀ b) j (hSelect j hj) (hFirst.trans hj) n v).symm
    refine count_extension_group (c := c) hRow out fun n => ?_
    have hM := middle_group c visible stage j out
    have hKeep : groupInput c * middle c visible stage j = middle c visible stage j := by
      refine ContinuousLinearMap.ext fun v => ?_
      change groupInput c (middle c visible stage j v) = middle c visible stage j v
      have hs := hSelect j hj v
      dsimp only at hs
      rw [← hs, map_sum]
      exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (input_visible c visible i stage) _
    have hR := input_mul hKeep (hA b j hj n) hM
    have hV := visibleSum_group (Finset.Icc (j - 7) (j + 4))
      (fun _ hi => by
        have := (Finset.mem_Icc.mp hi).1
        omega) (hK b) stage n
    unfold middleRow
    rw [mul_assoc, sub_mul]
    exact hM.mul (hR.sub (hV.mul hM))
  obtain ⟨_, _, e, h₀, h₁⟩ := h.ordered
  rw [e]
  exact (installed_group h₀ hB (hK false) hNear (hDiff false)).trans
    (installed_group h₁ hB (hK true) hNear (hDiff true))

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
