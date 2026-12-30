import QG.Scalar.Integration.ClockLines.RegisteredLineFullCut
import QG.Scalar.Integration.ClockLines.RegisteredLineSplit

/-! Two shell tests give the full pure-pair put test. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness

namespace QG.Scalar.Integration.RegisteredClockBlocks

open Canonical.BodyPlacement (Supported)
open QG.Scalar.Binding (vacancyFock_wave_mate)
open private shell_neg_measurePreserving from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate
open private supported_add from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalPair

set_option autoImplicit false

variable {c : Constants} (Z : RegisteredClockBlocks) (j : ℕ)

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
set_option quotPrecheck false in
local notation "M" => (elementaryInputs c).witness.θ.boundary.symmetry.mate
set_option quotPrecheck false in
local notation "putPair" => (fun (u : completedHilbert.E) (a : Z.line.H.E) =>
  Z.put j ((Z.join j).pair u a))

private theorem shellEnergy_mate {u : completedHilbert.E}
    (h : Supported X u (fun _ k _ =>
      (1 / 4 : ℝ) * r j ≤ Body.energy c k ∧ Body.energy c k ≤ 4 * r j)) :
    Supported X (M u) (fun _ k _ =>
      (1 / 4 : ℝ) * r j ≤ Body.energy c k ∧ Body.energy c k ≤ 4 * r j) := by
  intro n
  filter_upwards [(shell_neg_measurePreserving n).quasiMeasurePreserving.ae (h n),
    vacancyFock_wave_mate (X).F (X).θ.boundary.symmetry u n] with k hk hm σ hσ
  have hu : (X).F.wave n u (-k) σ ≠ 0 := by
    intro hzero
    apply hσ
    rw [hm]
    simp [mateSector, hzero]
  simpa only [Body.energy, frequency, Pi.neg_apply, norm_neg] using hk σ hu

variable {P : Op completedHilbert} (K : LineSplit c P)

/-- Reflection preserves the exact kinetic shell on the negative
summand. The three split puts then have the same shell support. -/
theorem LineSplit.shellEnergy
    (hReversal : ∀ u a, M (putPair u a) = putPair (M u) (lineReflection Z.line a))
    (hOriginal : ∀ u a, Supported X (putPair (P u) a) (fun _ k _ =>
      (1 / 4 : ℝ) * r j ≤ Body.energy c k ∧ Body.energy c k ≤ 4 * r j))
    (hAdded : ∀ u a, Supported X (putPair (K.positive u) a) (fun _ k _ =>
      (1 / 4 : ℝ) * r j ≤ Body.energy c k ∧ Body.energy c k ≤ 4 * r j)) :
    ∀ u a, Supported X (putPair u a) (fun _ k _ =>
      (1 / 4 : ℝ) * r j ≤ Body.energy c k ∧ Body.energy c k ≤ 4 * r j) := by
  have hm : Function.Involutive M := (X).θ.boundary.symmetry.involutive
  have hBack (u : completedHilbert.E) : M (K.negative u) = K.positive (M u) := by
    simpa only [hm u, hm (K.positive (M u))] using (congrArg M (K.exchange (M u))).symm
  have hNegative (u : completedHilbert.E) (a : Z.line.H.E) :
      Supported X (putPair (K.negative u) a) (fun _ k _ =>
        (1 / 4 : ℝ) * r j ≤ Body.energy c k ∧ Body.energy c k ≤ 4 * r j) := by
    have h := hAdded (M u) (lineReflection Z.line a)
    rw [← hBack u, ← hReversal (K.negative u) a] at h
    simpa only [hm (putPair (K.negative u) a)] using shellEnergy_mate j h
  have hAdd (u v : completedHilbert.E) (a : Z.line.H.E) :
      putPair (u + v) a = putPair u a + putPair v a := by
    change Z.put j (pairWith (Z.join j) a (u + v)) =
      Z.put j (pairWith (Z.join j) a u) + Z.put j (pairWith (Z.join j) a v)
    rw [map_add, map_add]
  intro u a
  have hParts : P u + K.positive u + K.negative u = u := DFunLike.congr_fun K.complete u
  rw [← hParts, hAdd, hAdd]
  exact supported_add X (supported_add X (hOriginal u a) (hAdded u a)) (hNegative u a)

/-- With the full pair span and recoil cut, the two kinetic shell tests
supply the put field of the original placement at this dyad. -/
theorem LineSplit.shellPuts (aux : Set completedHilbert.E)
    (hCut : ∀ u a, QG.Scalar.Binding.RowMomentum.cut X (Metric.closedBall 0 (r j / 50)) (putPair u a) =
      putPair u a)
    (hSpan : ∀ u a, putPair u a ∈ closure (Submodule.span ℂ aux : Set completedHilbert.E))
    (hReversal : ∀ u a, M (putPair u a) = putPair (M u) (lineReflection Z.line a))
    (hOriginal : ∀ u a, Supported X (putPair (P u) a) (fun _ k _ =>
      (1 / 4 : ℝ) * r j ≤ Body.energy c k ∧ Body.energy c k ≤ 4 * r j))
    (hAdded : ∀ u a, Supported X (putPair (K.positive u) a) (fun _ k _ =>
      (1 / 4 : ℝ) * r j ≤ Body.energy c k ∧ Body.energy c k ≤ 4 * r j)) :
    ∀ u a, let v := putPair u a
      v ∈ closure (Submodule.span ℂ aux : Set completedHilbert.E) ∧
        Supported X v (fun _ k _ =>
          ((1 / 4 : ℝ) * r j ≤ Body.energy c k ∧ Body.energy c k ≤ 4 * r j) ∧
            ‖Body.momentum c k‖ ≤ r j / 50) :=
  lineFull_puts Z c j aux hCut hSpan (K.shellEnergy Z j hReversal hOriginal hAdded)

end QG.Scalar.Integration.RegisteredClockBlocks
