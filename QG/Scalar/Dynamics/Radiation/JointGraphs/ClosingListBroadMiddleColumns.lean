import QG.Scalar.Integration.Experiments.RegisteredNewtonRows
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellColumns
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadMiddleMask
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadMiddleFinite

/-! The finite middle difference acts on band-count occupation columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open Scattering.RadialRegistration (base)
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

/-- The finite middle row is given by a single bounded operator on all
finite total counts. On reducing near-band columns it spends one selected leg. -/
theorem broad_middle_columns {N : ℕ} (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a) (stage : ℕ → ℕ),
    ∀ᶠ j in atTop,
      (∀ v : completedHilbert.E, let z := middle c visible stage j v;
        ∑ t ∈ Finset.Icc (j-7) (j+4),
          outerVisibleCarrierProjection completedSectors c visible t stage z = z) →
      ∀ {n : ℕ}, broadBandQ (nearBand_measurable c j) n * broadEnergyCut c (c.mass*(16*r j)) =
        broadEnergyCut c (c.mass*(16*r j)) →
      ∀ b : Bool, ∃ T : Op completedHilbert,
        (∀ m v, finiteCount (base c) m v →
          middleRow c visible stage (Y.K b) (Y.A false b) j m v = T v) ∧
        ∀ {U : Set Space3}, U ⊆ nearBand c j → BroadReducing Z.window b U →
          ∀ {ι : Type} {k : ℕ} {X : ι → Op completedHilbert},
            BroadColumns U (nearBand_measurable c j) n (k+1) X →
            BroadColumns U (nearBand_measurable c j) n k (fun t => T * X t) := by
  filter_upwards [broad_shell_columns c C] with j₀ hShell
  intro W η Z visible Ec δ a Y stage
  have hFinite (b : Bool) := broad_middle_finite Y.windows visible stage b
    (Y.K b) (Y.A false b) (fun t _ => Y.common b t)
  filter_upwards [eventually_all.mpr hFinite, eventually_ge_atTop (max (visible+7) 28)]
    with j hFiniteJ hj
  intro hSelect n hCut b
  let D := c.mass * (16*r j)
  let M := middle c visible stage j
  let I := Finset.Icc (j-7) (j+4)
  let P (t : ℕ) := outerVisibleCarrierProjection completedSectors c visible t stage
  let S := Z.window.datedShell completedSectors (Y.U D)
  let F := Finset.range (21*j)
  let raw := ∑ i ∈ F, if newtonRawKeep Z.window.d b j i then S i else 0
  let hidden (t : ℕ) := ∑ i ∈ F, if newtonHiddenKeep Z.window.d b t i then S i else 0
  let T := M * (raw - ∑ t ∈ I, P t * hidden t * P t) * M
  refine ⟨T, hFiniteJ b (le_trans (le_max_left _ _) hj) hSelect (Y.unmasked b j), ?_⟩
  intro U hU hReducing ι k X hX
  have hI (t : ℕ) (ht : t ∈ I) : (r j)^3 ≤ (r t)^4 := by
    have hLower := (Finset.mem_Icc.mp ht).1
    have hj' : 28 ≤ j := (le_max_right _ _).trans hj
    unfold r
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hFreq (t : ℕ) (ht : t ∈ I) (p : Space3) (hp : p ∈ U) :
      (r t ^ 4)⁻¹ ≤ frequency c p := by
    have hInv := (inv_le_inv₀ (pow_pos (radialDyad_pos t) 4)
      (pow_pos (radialDyad_pos j) 3)).mpr (hI t ht)
    exact hInv.trans (hU hp).1
  have hD : 0 ≤ D := mul_nonneg (mass_pos c).le (mul_nonneg (by norm_num) (radialDyad_pos j).le)
  have hOne := hShell Z.scheduled Z.start Y.windows hD hCut hU hReducing
  have hSum (keep : ℕ → Prop) [DecidablePred keep]
      (hKeep : ∀ i, keep i → Nat.sqrt (Z.window.d+i) % 2 = b.toNat)
      {V : ι → Op completedHilbert}
      (hV : BroadColumns U (nearBand_measurable c j) n (k+1) V) :
      BroadColumns U (nearBand_measurable c j) n k
        (fun u => (∑ i ∈ F, if keep i then S i else 0) * V u) := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_mul]
    apply BroadColumns.sum
    intro i hi
    exact hOne i (hKeep i (Finset.mem_filter.mp hi).2) hV
  have hIn : BroadColumns U (nearBand_measurable c j) n (k+1) (fun u => M * X u) :=
    hX.middle hU visible stage hI hSelect
  have hRaw : BroadColumns U (nearBand_measurable c j) n k (fun u => raw * (M * X u)) :=
    hSum (newtonRawKeep Z.window.d b j) (fun _ hi => hi.1) hIn
  have hHidden : BroadColumns U (nearBand_measurable c j) n k
      (fun u => (∑ t ∈ I, P t * hidden t * P t) * (M * X u)) := by
    simp only [Finset.sum_mul]
    apply BroadColumns.sum
    intro t ht
    have hPre := hIn.visible hU c visible t stage (hFreq t ht)
    have hRow := hSum (newtonHiddenKeep Z.window.d b t) (fun _ hi => hi.1) hPre
    have hPost := hRow.visible hU c visible t stage (hFreq t ht)
    simpa only [mul_assoc, P, hidden] using hPost
  have hOut := (hRaw.sub hHidden).middle hU visible stage hI hSelect
  simpa only [T, mul_assoc, sub_mul, M] using hOut

end QG.Scalar.Dynamics.Radiation
