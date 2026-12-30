import QG.Scalar.Integration.ClockCoordinates.RegisteredLineKeyPut
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineKeyRange
import QG.Scalar.Integration.ClockLines.RegisteredLineSliceMomentum
import QG.Scalar.Integration.ClockLines.RegisteredLineSlotSupport

/-! Feed polygon slots before registration, on the original key, age and
centre coefficient. The occupied and opening reads have the same source. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace SchwartzMap

namespace QG.Scalar.Integration.RegisteredEmission.RawCopies

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.ReleasedColumn (ReleaseIndex)
open Canonical.SpatialInput (translate)
open QG.Scalar.Binding.MovingAttachmentRotation (restLift)
open RegisteredClockBlocks

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option quotPrecheck false

variable {c : Constants} {IZ : Iso completedHilbert completedHilbert} {C : ℝ} {N : ℕ}
    (D : RawCopies (elementaryInputs c).witness IZ C N)

local notation "X" => (elementaryInputs c).witness
local notation "sgn" => (X).θ.boundary.symmetry.sign
local notation "release[" μ "]" => Measure.prod μ (volume : Measure (ℝ × Space3))

/-- The tests for the slot placement on each forward coefficient.
The tests use only the live delay, momentum and setting, before the
choice of the two cuts or even of the clock placement. -/
structure LineSlots (s : Schedule) (μ : Measure Front.Fine) where
  put : ∀ q : D.Key, s.floor ≤ (D.s q).1 →
    Lp completedHilbert.E 2 release[μ] →L[ℂ] completedHilbert.E
  contract : ∀ q hj z, lineKeyInput c s μ (D.s q) z → ‖put q hj z‖ ≤ ‖z‖
  range : ∀ q hj z, lineKeyInput c s μ (D.s q) z →
    put q hj z ∈ closure (Submodule.span ℂ ((D.copies q).generators 0) : Set (X).H.E)
  reflected : ∀ q hj z w, lineKeyInput c s μ (D.s q) z → lineKeyInput c s μ (D.s q) w →
    ⟪put q hj z, (X).θ.boundary.symmetry.mate (put q hj w)⟫_ℂ = 0
  shift : ∀ q hj (Y : Space3) (z w : Lp completedHilbert.E 2 release[μ]), lineKeyInput c s μ (D.s q) z →
    (∀ᵐ p : ReleaseIndex ∂release[μ], w p = z (p.1,p.2.1,p.2.2 - Y)) →
    put q hj w = translate X Y (put q hj z)
  scalar : ∀ q hj (z w : Lp completedHilbert.E 2 release[μ]), lineKeyInput c s μ (D.s q) z →
    (∀ᵐ p : ReleaseIndex ∂release[μ], w p = sgn (z (Front.reverse p.1,p.2))) →
    put q hj w = sgn (put q hj z)
  rotation : ∀ q hj (R : Lorentz) (hR : R.L (1,0) = (1,0))
    (z w : Lp completedHilbert.E 2 release[μ]),
    lineKeyInput c s μ (D.s q) z →
    (∀ᵐ p : ReleaseIndex ∂release[μ], w p =
      (X).F.boost R (z (p.1,p.2.1,(restLift R hR).momentum.symm p.2.2))) →
    put q hj w = (X).F.boost R (put q hj z)

variable {D} {Z : RegisteredClockBlocks} {μ : Measure Front.Fine} [IsFiniteMeasure μ]
    {P : LineFlights (elementaryInputs c).witness Z.s}
    {A : ∀ j, Z.s.floor ≤ j → Z.LineSource P μ j}
    {g : 𝓢(ℝ, ℝ)} {hg : (∫ z : ℝ, (g z)^2) = 1} {b : ℝ}
    {V : FactorMap (elementaryBoundary c)}
    (L : D.LineSlots Z.s μ) (Y : LineResolution A g hg b V)

local notation "read[" q "," h "]" => (A (Prod.fst (D.s q)) h).positiveRead g hg b V
local notation "cut[" q "]" => D.keyCut Y.σ (Z.half V.map true) (Prod.fst (D.s q)) q

/-- Place the released coefficient of the very same spectrum used
for the marked bank. Every copy key lies above the chosen floor. -/
def LineSlots.slices (floor : Z.s.floor ≤ N) : D.PositiveSlices Y.σ (Z.half V.map true) := by
  let h (q : D.Key) := floor.trans (D.floor q)
  let put (q : D.Key) : Op completedHilbert := (L.put q (h q)).comp read[q,h q]
  have support (q : D.Key) (v : completedHilbert.E) (hv : cut[q] v = v) :=
    D.lineSlotSupport q _ (L.range q (h q) _ (lineKeyCut_input D Y q (h q) v hv))
  have acts (q : D.Key) := (A _ (h q)).positiveRead_actions g hg b V Y.reversal (Y.shift _ (h q))
  refine D.linePositiveSlices Y put ?_
    (fun q v hv => (support q v hv).1) (fun q v hv => (support q v hv).2) ?_ ?_ ?_ ?_
  · intro q v hv
    exact (L.contract q (h q) _ (lineKeyCut_input D Y q (h q) v hv)).trans_eq
      (lineKeyCut_read D Y q (h q) v hv).2.1
  · intro q u v hu hv
    exact L.reflected q (h q) _ _ (lineKeyCut_input D Y q (h q) u hu)
      (lineKeyCut_input D Y q (h q) v hv)
  · intro q
    obtain ⟨proj, comm⟩ := D.lineKeyCut_laws Y q
    refine lineSliceMomentum X _ _ proj comm ?_
    intro y v hv
    exact L.shift q (h q) y _ _ (lineKeyCut_input D Y q (h q) v hv) ((acts q).1 y v)
  · intro q v hv
    exact L.scalar q (h q) _ _ (lineKeyCut_input D Y q (h q) v hv) ((acts q).2.1 v)
  · intro q R hR v hv
    exact L.rotation q (h q) R hR _ _ (lineKeyCut_input D Y q (h q) v hv) ((acts q).2.2 R hR v)

/-- Every allowed released input is tested, including the added multiplicity.
The inverse vector has precisely the given norm on the original Hilbert space. -/
theorem LineSlots.on_key (floor : Z.s.floor ≤ N) (q : D.Key)
    (z : Lp completedHilbert.E 2 release[μ]) (hz : lineKeyInput c Z.s μ (D.s q) z) :
    let h := floor.trans (D.floor q)
    let v := (read[q,h]).adjoint z
    cut[q] v = v ∧ ‖v‖ = ‖z‖ ∧
      (L.slices Y floor).output (D.s q).1 q v = L.put q h z := by
  intro h
  obtain ⟨fixed, inverse, norm⟩ := lineKeyCut_inverse D Y q h z hz
  refine ⟨fixed, norm, ?_⟩
  change (L.slices Y floor).put q (cut[q] ((read[q,h]).adjoint z)) = _
  rw [fixed]
  exact congrArg (L.put q h) inverse

/-- On the adjoint lift of a single key, every other term of the
physical column vanishes. This identifies the entire column there. -/
theorem LineSlots.column_on_key (floor : Z.s.floor ≤ N) (one : Function.Injective D.s)
    {column : ℕ → Op completedHilbert}
    (sum : ∀ j v, Z.half V.map true j v = v →
      HasSum (fun q => (L.slices Y floor).output j q v) (column j v))
    (q : D.Key) (z : Lp completedHilbert.E 2 release[μ])
    (hz : lineKeyInput c Z.s μ (D.s q) z) :
    let h := floor.trans (D.floor q)
    column (D.s q).1 ((read[q,h]).adjoint z) = L.put q h z := by
  intro h
  let j := (D.s q).1
  let v := (read[q,h]).adjoint z
  let E (k : D.Key) := {D.s k} ×ˢ (univ : Set ℝ)
  have hE (k : D.Key) : MeasurableSet (E k) :=
    (measurableSet_singleton _).prod MeasurableSet.univ
  have hv : Z.half V.map true j v = v := (A j h).positiveRead_supported g hg b V h _
  obtain ⟨fixed, _, output⟩ := L.on_key Y floor q z hz
  have hq : (Y.σ j).P (E q) v = v := by
    change (Y.σ j).P (E q) (Z.half V.map true j v) = v at fixed
    rwa [hv] at fixed
  refine Eq.trans ((sum j v hv).unique ?_) output
  apply hasSum_single q
  intro k hk
  have disjoint : Disjoint (E k) (E q) := by
    apply Set.disjoint_left.mpr
    rintro a ⟨ha, _⟩ ⟨hb, _⟩
    exact hk (one ((mem_singleton_iff.mp ha).symm.trans (mem_singleton_iff.mp hb)))
  have zero : (Y.σ j).P (E k) v = 0 := by
    calc
      _ = ((Y.σ j).P (E k) * (Y.σ j).P (E q)) v := congrArg ((Y.σ j).P (E k)) hq.symm
      _ = 0 := by
        rw [← (Y.σ j).inter _ _ (hE k) (hE q), Set.disjoint_iff_inter_eq_empty.mp disjoint]
        exact (Recognition.lawZero _ MeasurableSet.empty _).mp measure_empty
  change (L.slices Y floor).put k ((Y.σ j).P (E k) (Z.half V.map true j v)) = 0
  rw [hv, zero]
  exact map_zero ((L.slices Y floor).put k)

end QG.Scalar.Integration.RegisteredEmission.RawCopies
