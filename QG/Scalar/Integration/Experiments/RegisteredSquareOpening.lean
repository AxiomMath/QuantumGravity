import QG.Scalar.Integration.Experiments.RegisteredSquareCap
import QG.Scalar.Integration.ClockLines.RegisteredCarrierShell
import QG.Scalar.Integration.Emission.RegisteredEmissionTarget
import QG.Scalar.Integration.Experiments.RegisteredMarkedGrowth

/-! `sp:II:ends`. The quantitative cap can be arbitrarily large. Below the chosen floor the
source and target *spaces* vanish. Above it the physical vacancies and inverse-placed clock
have a hard leg. -/

noncomputable section
open ContinuousLinearMap Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.BindingRanges (emissionPrice)
open RegisteredEmission (PhysicalTuples admitted_level_zero)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources physicalLevels physicalLevel_reads physicalChain
  factorUnitary factorUnitary_fixes_complement)
open QG.Scalar.Microscopic.PhysicalSecondColumns (dyad dyadLevel reserve reserve_norm reserve_head)
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility
open private level_zero_of_head_zero from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C₀ τ R : ℝ}
local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

theorem RegisteredClockBlocks.OnCarrier.square {Z : RegisteredClockBlocks}
    {V : FactorMap (elementaryBoundary c)} (h : Z.OnCarrier V)
    {Q : ℕ → Op completedHilbert} (head : Q = Z.Q V.map)
    (floor : N ≤ Z.s.floor) (hR : 0 ≤ R) (hN : 80 * R ≤ r N) :
    (∀ j < N, Q j = 0) ∧
    ∀ {v : completedHilbert.E}, SquareCap X R v → ∀ j, Q j v = 0 := by
  subst Q
  constructor
  · intro j hj
    exact ite_eq_right (not_le.mpr (hj.trans_le floor))
  intro v hv j
  apply apply_eq_zero_of_inner (x := X) (Z.project V.map j).1
  intro u
  refine Z.on_Q V.map (j := j) (p := fun w => ⟪w,v⟫_ℂ = 0)
    (inner_zero_left v) ?_ u
  intro hj w
  have hprice := hN.trans (show r N ≤ r j from
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (floor.trans hj))
  apply hv.inner_leg hR
  intro n
  filter_upwards [h j hj w n] with k hk σ hn
  have bounds := (hk σ hn).bounds
  obtain ⟨i, hi⟩ := bounds.2.2.2
  exact ⟨i, by linarith only [hprice, bounds.1.1, hi]⟩

namespace Marked.Opening

variable {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S N} {O : RegisteredReserveInputs (.marked T)}
    (L : Opening O)

/-- An empty 8r source and an empty admitted span force an empty 16r
target through the actual emission unitary. This argument uses the
whole target projection, including its complement to the clock image. -/
theorem inactive_radial (tuples : PhysicalTuples X C₀ N L.generators.generators)
    (off : ∀ j < N, O.Q j = 0) {j : ℕ} (hj : j < N) (side : Bool) (d : ℕ) :
    (physicalLevels L.sources side).level d j = 0 := by
  have hz : reserve (S := L.sources) (O.Q j) j (L.ranges j) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    apply norm_eq_zero.mp
    refine (reserve_norm (S := L.sources) (O.Q j) j (L.ranges j) v).trans ?_
    exact norm_eq_zero.mpr (DFunLike.congr_fun (off j hj) v)
  have h8 : (physicalLevels L.sources false).level 0 j = 0 := by
    rw [reserve_head (S := L.sources) (O.Q j) (O.project j) j (L.ranges j), hz, zero_mul]
  apply level_zero_of_head_zero (physicalChain L.sources side) j _ d
  cases side
  · exact h8
  have ha : L.bank.source.level 0 (j,true) = 0 :=
    ContinuousLinearMap.ext fun v => admitted_level_zero L.generators (T := 1) 0 j
      (fun u hu => (hj.not_ge (tuples 0 j u hu).1).elim) v
  have he : dyad L.bank j = 0 := by
    rw [dyad, dyadLevel, ha, L.bank.defectLevel, h8, add_zero]
  change (physicalLevels L.sources true).level 0 j = 0
  rw [registeredEmissionTarget L.bank j (L.onDyad j), he, pullOp, mul_zero, zero_mul]

theorem square_radial (tuples : PhysicalTuples X C₀ N L.generators.generators)
    (off : ∀ j < N, O.Q j = 0) (hR : 0 ≤ R) (hN : 80 * R ≤ r N)
    {v : (X).H.E} (hv : SquareCap X R v) (side : Bool) (d j : ℕ) :
    (physicalLevels L.sources side).level d j v = 0 := by
  rcases lt_or_ge j N with hj | hj
  · rw [L.inactive_radial tuples off hj, zero_apply]
  have hprice := hN.trans (show r N ≤ r j from
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj)
  apply apply_eq_zero_of_inner (x := X) ((physicalLevels L.sources side).projection d j).1
  intro w
  refine hv.vacancy hR ?_ (physicalLevel_reads L.sources side d j w)
  intro e he
  have h : emissionPrice side j ≤ e := he.1
  cases side <;> simp only [emissionPrice, Bool.false_eq_true, ite_false, ite_true] at h <;>
    linarith only [hprice, h, hR]

theorem square_opening (P : PrincipalFactors c)
    (tuples : PhysicalTuples X C₀ N L.generators.generators) (off : ∀ j < N, O.Q j = 0)
    (hR : 0 ≤ R) (hN : 80 * R ≤ r N)
    {v : (X).H.E} (hv : SquareCap X R v) (hQ : ∀ j, O.Q j v = 0)
    (hadmit : ∀ d j, L.bank.source.level d (j,true) v = 0) :
    factorUnitary L.bank v = v ∧ (QG.Scalar.Microscopic.PhysicalClockFactor.unitary (L.clock P)).symm v = v := by
  have hr := L.square_radial tuples off hR hN hv
  constructor
  · refine (factorUnitary_fixes_complement L.bank v ?_ (hr true)).1
    rintro d ⟨j, side⟩
    cases side
    · rw [L.bank.defectLevel]
      exact hr false d j
    · exact hadmit d j
  · refine (QG.Scalar.Microscopic.PhysicalClockFactor.fixes_complement (L.clock P) v ?_).2
    intro j
    refine ⟨hQ j, ?_⟩
    apply ext_inner_left ℂ
    intro w
    rw [adjoint_inner_right, inner_zero_right, QG.Scalar.Microscopic.PhysicalClockFactor.image_apply,
      ← (L.clock P).targetHead j w, ← adjoint_inner_right,
      ((physicalLevels L.sources true).projection 0 j).1.adjoint_eq, hr true, inner_zero_right]

end Marked.Opening
end QG.Scalar.Integration
