import QG.Scalar.Integration.ClockCoordinates.RegisteredLinePairCut
import QG.Scalar.Integration.ClockLines.RegisteredLineReversal
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate

/-! Reflection transfers the physical momentum cut to the negative summand,
and the cut reads as a shellwise constraint on all pure puts. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness

namespace QG.Scalar.Integration.RegisteredClockBlocks

open Canonical.BodyPlacement (Supported)

set_option autoImplicit false

variable (Z : RegisteredClockBlocks) (c : Constants) (j : ℕ)

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
set_option quotPrecheck false in
local notation "M" => (elementaryInputs c).witness.θ.boundary.symmetry.mate
set_option quotPrecheck false in
local notation "putPair" => (fun (u : completedHilbert.E) (a : Z.line.H.E) =>
  Z.put j ((Z.join j).pair u a))
local notation "U" => Metric.closedBall (0 : Space3) (r j / 50)

/-- The momentum cut on the original and positive added puts extends to
the reflected puts and then to each pure pair. -/
theorem lineFull_cut {P A N : Op completedHilbert} (hsum : P + A + N = 1)
    (hExchange : ∀ u, M (A u) = N (M u))
    (hReversal : ∀ u a, M (putPair u a) = putPair (M u) (lineReflection Z.line a))
    (hOriginal : ∀ u a, QG.Scalar.Binding.RowMomentum.cut X U (putPair (P u) a) = putPair (P u) a)
    (hAdded : ∀ u a, QG.Scalar.Binding.RowMomentum.cut X U (putPair (A u) a) = putPair (A u) a) :
    ∀ u a, QG.Scalar.Binding.RowMomentum.cut X U (putPair u a) = putPair u a := by
  let Q : Op completedHilbert := QG.Scalar.Binding.RowMomentum.cut X U
  let m : completedHilbert.E → completedHilbert.E := M
  change (∀ u, m (A u) = N (m u)) at hExchange
  change (∀ u a, m (putPair u a) = putPair (m u) (lineReflection Z.line a)) at hReversal
  change (∀ u a, Q (putPair (P u) a) = putPair (P u) a) at hOriginal
  change (∀ u a, Q (putPair (A u) a) = putPair (A u) a) at hAdded
  have hm : Function.Involutive m := (elementaryInputs c).witness.θ.boundary.symmetry.involutive
  have hBack (u : completedHilbert.E) : m (N u) = A (m u) := by
    calc
      m (N u) = m (N (m (m u))) := congrArg (fun w => m (N w)) (hm u).symm
      _ = m (m (A (m u))) := congrArg m (hExchange (m u)).symm
      _ = A (m u) := hm _
  have hNeg : (fun p : Space3 => -p) ⁻¹' U = U := by
    ext p
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_neg]
  have hComm : Function.Commute m Q := by
    have h := QG.Scalar.Binding.BindingSourceMate.momentumCut X (S := U) measurableSet_closedBall
    rw [hNeg] at h
    exact h
  have hNegative (u : completedHilbert.E) (a : Z.line.H.E) :
      Q (putPair (N u) a) = putPair (N u) a := by
    apply hm.injective
    rw [hComm, hReversal, hBack, hAdded]
  have hadd (u w : completedHilbert.E) (a : Z.line.H.E) :
      putPair (u + w) a = putPair u a + putPair w a := by
    change Z.put j (pairWith (Z.join j) a (u + w)) =
      Z.put j (pairWith (Z.join j) a u) + Z.put j (pairWith (Z.join j) a w)
    rw [map_add, map_add]
  intro u a
  change Q (putPair u a) = putPair u a
  have hparts : P u + A u + N u = u := DFunLike.congr_fun hsum u
  calc
    _ = Q (putPair (P u + A u + N u) a) := congrArg (fun w => Q (putPair w a)) hparts.symm
    _ = putPair (P u + A u + N u) a := by
      simp only [hadd, map_add, hOriginal, hAdded, hNegative]
    _ = _ := congrArg (fun w => putPair w a) hparts

/-- A fixed momentum cut adds the recoil condition to any shellwise support
condition already known for that pure put. -/
theorem lineFull_supported (u : completedHilbert.E) (a : Z.line.H.E)
    (hCut : QG.Scalar.Binding.RowMomentum.cut X U (putPair u a) = putPair u a)
    {E : ∀ n, Shell n → Spins n → Prop}
    (hEnergy : Supported X (putPair u a) E) :
    Supported X (putPair u a) (fun n k σ => E n k σ ∧ ‖Body.momentum c k‖ ≤ r j / 50) := by
  intro n
  have hWave := QG.Scalar.Binding.RowMomentum.cut_wave X (S := U) measurableSet_closedBall n (putPair u a)
  rw [hCut] at hWave
  filter_upwards [hEnergy n, hWave] with k hk hWave σ hNonzero
  refine ⟨hk σ hNonzero, ?_⟩
  have hMem : Body.momentum c k ∈ U := by
    by_contra hOutside
    rw [ite_eq_right hOutside] at hWave
    exact hNonzero (congrFun hWave σ)
  simpa only [Metric.mem_closedBall, dist_zero_right] using hMem

/-- The full cut supplies the recoil clause of the original placement's
put test once the span and exact energy interval are given. -/
theorem lineFull_puts (aux : Set completedHilbert.E)
    (hCut : ∀ u a, QG.Scalar.Binding.RowMomentum.cut X U (putPair u a) = putPair u a)
    (hSpan : ∀ u a, putPair u a ∈ closure (Submodule.span ℂ aux : Set completedHilbert.E))
    (hEnergy : ∀ u a, Supported X (putPair u a) (fun _ k _ =>
      (1 / 4 : ℝ) * r j ≤ Body.energy c k ∧ Body.energy c k ≤ 4 * r j)) :
    ∀ u a, putPair u a ∈ closure (Submodule.span ℂ aux : Set completedHilbert.E) ∧
      Supported X (putPair u a) (fun _ k _ =>
        ((1 / 4 : ℝ) * r j ≤ Body.energy c k ∧ Body.energy c k ≤ 4 * r j) ∧
          ‖Body.momentum c k‖ ≤ r j / 50) :=
  fun u a => ⟨hSpan u a, lineFull_supported Z c j u a (hCut u a) (hEnergy u a)⟩

end QG.Scalar.Integration.RegisteredClockBlocks
