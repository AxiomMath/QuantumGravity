import QG.Scalar.Integration.ClockLines.RegisteredCarrierLegs
import QG.Scalar.Integration.Placement.RegisteredClockShell
import QG.Scalar.Integration.Emission.RegisteredHardLegProjection
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonMate

/-! Support of the literal two-sided late block from the carrier patch
bounds on original and positive-added split products. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.Witness QG.Boson
open QG.Approximation (WeightedAxes)
open QG.Recognition (onTotal)
open QG.Canonical.BodyPlacement (Supported)
open QG.Canonical.ClockEntry (Contract Reversal originalJoined blockMate)
open QG.Scalar.Binding.OccupiedHard (HardFraction)
open QG.Scalar.Binding.HardLarge (frequency_nonneg)
open QG.Scalar.Binding (vacancyFock_wave_mate)
open QG.Scalar.Integration.RegisteredEmission (legEvent legProjection legProjection_wave legProjection_fixed)
open QG.Scalar.Integration.RegisteredClockBlocks (ofClock ofClock_inversePlaced)
open QG.Scalar.Integration (finalCut registeredFactors)
open QG.Scalar.Microscopic.OpeningSourceBands (inversePlaced)
open private shellNeg_preserving from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonMate
open private lateLeg from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open private zero_supported from QG.Scalar.Integration.Placement.RegisteredClockShell
open private hard_share from QG.Scalar.Integration.ClockLines.RegisteredCarrierLegs

namespace QG.Scalar.Microscopic.PhysicalRegisteredNativeHardFraction

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}

private theorem hard_of_fixed {a : ℝ} {u : x.H.E} (h : legProjection x a u = u) :
    HardFraction x a u := by
  intro n
  filter_upwards [legProjection_wave x a n u] with k hk σ hσ
  by_contra hn
  have hn' : k ∉ legEvent c a n := hn
  rw [h, ite_eq_right hn'] at hk
  exact hσ (congrFun hk σ)

private theorem hard_add {a : ℝ} {u v : x.H.E}
    (hu : HardFraction x a u) (hv : HardFraction x a v) : HardFraction x a (u + v) := by
  apply hard_of_fixed
  rw [map_add, legProjection_fixed hu, legProjection_fixed hv]

private theorem hard_mate {a : ℝ} {u : x.H.E} (h : HardFraction x a u) :
    HardFraction x a (x.θ.boundary.symmetry.mate u) := by
  intro n
  filter_upwards [(shellNeg_preserving n).quasiMeasurePreserving.ae (h n),
    vacancyFock_wave_mate x.F x.θ.boundary.symmetry u n] with k hk hm σ hσ
  have hu : x.F.wave n u (-k) σ ≠ 0 := by
    intro hzero
    apply hσ
    rw [hm]
    simp [mateSector, hzero]
  simpa [Body.energy, frequency] using hk σ hu

private theorem hard_of_principal_energies {j n : ℕ} {k : ScalarModel.Shell n}
    (H : Finset (Fin n)) (hCount : H.card ≤ 9)
    (hHard : r j / 4 ≤ ∑ i ∈ H, frequency c (k i))
    (hRest : ∑ i ∈ Hᶜ, frequency c (k i) ≤ 21 * r j / 100) :
    ∃ i, 1 / 20 * Body.energy c k ≤ frequency c (k i) := by
  classical
  have hTotal : Body.energy c k = (∑ i ∈ H, frequency c (k i)) +
      ∑ i ∈ Hᶜ, frequency c (k i) := (Finset.sum_add_sum_compl H _).symm
  have hNonneg : 0 ≤ Body.energy c k := Finset.sum_nonneg fun i _ => frequency_nonneg c (k i)
  have hRadius : 0 < r j := by unfold r; positivity
  apply hard_share H
  calc
    _ ≤ 9 * (1 / 20 * Body.energy c k) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hCount) (by positivity)
    _ < _ := by linarith only [hTotal, hHard, hRest, hRadius]

private theorem hard_of_degree {n : ℕ} {k : ScalarModel.Shell n} (hPos : 0 < n) (hCap : n ≤ 20) :
    ∃ i, 1 / 20 * Body.energy c k ≤ frequency c (k i) := by
  classical
  by_contra! h
  have hNonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hPos⟩, Finset.mem_univ _⟩
  have hStrict := Finset.sum_lt_sum_of_nonempty hNonempty
    (fun (i : Fin n) _ => h i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hStrict
  have hNonneg : 0 ≤ Body.energy c k := Finset.sum_nonneg fun i _ => frequency_nonneg c (k i)
  have hLe : (n : ℝ) * (1 / 20 * Body.energy c k) ≤ Body.energy c k := by
    calc
      _ ≤ 20 * (1 / 20 * Body.energy c k) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hCap) (by positivity)
      _ = _ := by ring
  exact hLe.not_gt hStrict

variable (d : QG.Canonical.BH.HighClock x f J) {j : ℕ}

/-- The retained carrier patches obey the hard and remaining energy
budgets. The defect patches have ten or eleven particles. -/
def CarrierPatch (c : Constants) (j : ℕ) {n : ℕ} (k : Shell n) : Prop :=
  (∃ H : Finset (Fin n), H.card ≤ 9 ∧ r j / 4 ≤ (∑ i ∈ H, frequency c (k i)) ∧
    (∑ i ∈ Hᶜ, frequency c (k i)) ≤ 21 * r j / 100) ∨ n = 10 ∨ n = 11

/-- Test the split products after the two-sided cut and inverse placement.
Each input piece may use both retained and defect patches. -/
def PairCarrier (j : ℕ) (A : Op x.H) : Prop :=
  ∀ v y, Supported x (inversePlaced d j ((d.join j).pair (A v) y))
    (fun _ k _ => CarrierPatch c j k)

private def inversePlacedMap (j : ℕ) : Between (d.H j) x.H :=
  f.placement.symm.toLinearIsometry.toContinuousLinearMap ∘L
    (d.put j).toContinuousLinearMap ∘L lateLeg d j

private theorem hard_of_pairs (A : Op x.H)
    (h : PairCarrier d j A)
    (u : (d.H j).E) : HardFraction x (1 / 20) (inversePlaced d j ((d.join j).left.pull A u)) := by
  let T := inversePlacedMap d j ∘L (d.join j).left.pull A
  have hT : legProjection x (1 / 20) ∘L T = T := by
    apply onTotal (pairTotal (d.join j))
    rintro ⟨v, y⟩
    change legProjection x (1 / 20) (inversePlaced d j ((d.join j).left.pull A ((d.join j).pair v y))) =
      inversePlaced d j ((d.join j).left.pull A ((d.join j).pair v y))
    rw [(d.join j).first]
    apply legProjection_fixed
    intro n
    filter_upwards [h v y n] with k hk σ hσ
    rcases hk σ hσ with ⟨H, hCount, hHard, hRest⟩ | h | h
    · exact hard_of_principal_energies H hCount hHard hRest
    · subst n
      exact hard_of_degree (by decide) (by decide)
    · subst n
      exact hard_of_degree (by decide) (by decide)
  exact hard_of_fixed (DFunLike.congr_fun hT u)

private theorem inversePlaced_mate (K : Reversal d j)
    (hPlacement : ∀ v, f.placement.symm (x.θ.boundary.symmetry.mate v) =
      x.θ.boundary.symmetry.mate (f.placement.symm v)) (u : (d.H j).E) :
    inversePlaced d j (blockMate d j u) = x.θ.boundary.symmetry.mate (inversePlaced d j u) := by
  let S : Set ℝ := {z | 3 * Δ d.s j < |z|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hEven : (fun z : ℝ => -z) ⁻¹' S = S := by ext z; simp [S, abs_neg]
  have hCut := K.position S hS u
  rw [hEven] at hCut
  change f.placement.symm (d.put j ((d.join j).right.pull (d.line.X.P S) (blockMate d j u))) =
    x.θ.boundary.symmetry.mate (f.placement.symm (d.put j ((d.join j).right.pull (d.line.X.P S) u)))
  rw [← hCut, K.place, hPlacement]

/-- The full original two-sided input follows from tests on the original
and positive-added tensor products. Reflection supplies the other copy. -/
theorem inversePlaced_hard (K : Reversal d j)
    (hPlacement : ∀ v, f.placement.symm (x.θ.boundary.symmetry.mate v) =
      x.θ.boundary.symmetry.mate (f.placement.symm v))
    (hOriginal : PairCarrier d j (QG.Canonical.BH.bandProject d.data j))
    (hAdded : PairCarrier d j K.positive)
    (u : (d.H j).E) : HardFraction x (1 / 20) (inversePlaced d j u) := by
  have hFirst := hard_of_pairs d _ hOriginal u
  have hPositive := hard_of_pairs d _ hAdded
  have hNegative : HardFraction x (1 / 20) (inversePlaced d j (K.negativeJoined u)) := by
    have hExchange := K.exchange (blockMate d j u)
    rw [K.involutive] at hExchange
    have h := hard_mate (hPositive (blockMate d j u))
    rw [← inversePlaced_mate d K hPlacement] at h
    change HardFraction x (1 / 20)
      (inversePlaced d j (blockMate d j ((d.join j).left.pull K.positive (blockMate d j u)))) at h
    rw [hExchange] at h
    exact h
  have hSum : originalJoined d j u + K.positiveJoined u + K.negativeJoined u = u := by
    simpa only [add_apply, one_apply_eq_self] using DFunLike.congr_fun K.joinedSum u
  have h := hard_add (hard_add hFirst (hPositive u)) hNegative
  change HardFraction x (1 / 20) (inversePlacedMap d j u)
  rw [← hSum, map_add, map_add]
  exact h

section Registered

variable {axes : WeightedAxes} {m : ℕ → ℕ}
  (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws axes m)
  (o : OperatingData completedHilbert)
  (D : QG.Canonical.BH.HighClock (finalCut F p o) (registeredFactors F p o) J)
  (K : Contract D)
  (hOriginal : ∀ j ≥ D.s.floor, PairCarrier D j (QG.Canonical.BH.bandProject D.data j))
  (hAdded : ∀ j (hj : D.s.floor ≤ j), PairCarrier D j (K.reversal j hj).positive)

include K hOriginal hAdded in
/-- The hard field of `RegisteredClockBlocks.Shell` on the registered
clock, tested on the full inverse-placed range. -/
theorem registered_inversePlaced_hard (j : ℕ) (hj : D.s.floor ≤ j) (u : (D.H j).E) :
    HardFraction (elementaryInputs c).witness (1 / 20)
      ((ofClock F p o D).inversePlaced F.placement.map j u) :=
  (ofClock_inversePlaced F p o D j u).symm ▸
    inversePlaced_hard D (K.reversal j hj) F.placement.inverse.symmetry.2.2.1
      (hOriginal j hj) (hAdded j hj) u

include K hOriginal hAdded in
/-- The registered projection on the exact original late block has the
required hard fraction, including at the inactive indices. -/
theorem registered_Q_hard (j : ℕ) (v : completedHilbert.E) :
    HardFraction (elementaryInputs c).witness (1 / 20) ((ofClock F p o D).Q F.placement.map j v) := by
  let Z := ofClock F p o D
  exact Z.on_Q F.placement.map (p := HardFraction (elementaryInputs c).witness (1 / 20))
    (zero_supported _) (registered_inversePlaced_hard F p o D K hOriginal hAdded j) v

include K hOriginal hAdded in
/-- Binding fixation identifies the registered range with the original
late projection that undoes both placement and binding. -/
theorem lateProjection_hard
    (hBinding : ∀ j v, F.binding.map ((ofClock F p o D).Q F.placement.map j v) =
      (ofClock F p o D).Q F.placement.map j v) (j : ℕ) (v : completedHilbert.E) :
    HardFraction (elementaryInputs c).witness (1 / 20) (lateProjection D j v) := by
  have hLate := (ofClock F p o D).fullLate F p o D hBinding rfl
  exact hLate ▸ registered_Q_hard F p o D K hOriginal hAdded j v

end Registered

end QG.Scalar.Microscopic.PhysicalRegisteredNativeHardFraction
