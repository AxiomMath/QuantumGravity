import QG.Scalar.Laboratory.Communication.Offers.PilotCommutation
import QG.Scalar.Laboratory.Communication.Offers.ClockSpectator

/-! The dated uncompressed clock sum commutes with the physical gate path
and with ordinary occupation writers. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Means Ordinary Step)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {m r : ℕ}
  {w' : Field x} {ι' : Type} [Fintype ι'] {A' : OscFrame w' ι'} {O : Ordinary A'}
  {S ε : ℝ} {y : Means ι'} {g : List (Step ι')} {slots : List (ℝ × ℝ)}
  (C : Circle O S ε y g slots) (T : Columns x.H (Clock r → ℕ))
  (a : Shear c) (K : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary K b)
  (B : DialBank x r)
  (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
    (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)
  (F : Canonical.Spares.Frame D m) (hB : Canonical.Spares.disjointClock F B)

include hx hL hB in
private theorem uncompressedClockSum_working_spectator (s : Preset) (u : ℝ) :
    ∃ R : Op D.rem, ∀ d v, uncompressedClockSum C T s u (D.V d v) = D.V d (R v) := by
  let Q := uncompressedClockSum C T s u
  let Z := (D.V 0).toContinuousLinearMap
  refine ⟨Z.adjoint.comp (Q.comp Z), fun d v => ?_⟩
  have h := DFunLike.congr_fun
    (uncompressedClockSum_commute_matrixUnit C T a K b hx B hL F hB d 0 s u).eq (D.V 0 v)
  change D.V d (Z.adjoint (Q (D.V 0 v))) = Q (D.V d (Z.adjoint (D.V 0 v))) at h
  change D.V d (Z.adjoint (Q (D.V 0 v))) = Q (D.V d ((D.V 0).toContinuousLinearMap.adjoint (D.V 0 v))) at h
  rw [adjointIso] at h
  exact h.symm

include hx hL hB in
/-- Any ordinary writer on the working occupations commutes with the
uncompressed clock sum. Its action on clock occupations is trivial. -/
theorem ordinaryWriter_commute_clockSum (s : Preset) (u : ℝ) (R : Op x.H)
    (p : (ι → ℕ) → ι → ℕ) (hWrite : ∀ d v, R (D.V d v) = D.V (p d) v) :
    Commute R (uncompressedClockSum C T s u) := by
  obtain ⟨R₀, hR₀⟩ := uncompressedClockSum_working_spectator C T a K b hx B hL F hB s u
  apply onTotal (QG.Scalar.Laboratory.labColumnTotal D.toColumns)
  rintro ⟨d, v⟩
  change R (uncompressedClockSum C T s u (D.V d v)) = uncompressedClockSum C T s u (R (D.V d v))
  rw [hR₀, hWrite, hWrite, hR₀]

variable {S₀ ε₀ : ℝ} {y₀ : Means ι} {g₀ : List (Step ι)} {slots₀ : List (ℝ × ℝ)}

include hx hL hB in
/-- The uncompressed clock sum at any date commutes with the same
working gate evolution at all dates, for any normalization date. -/
theorem gateDerivative_commute_clockSum
    {C₀ : Circle D S₀ ε₀ y₀ g₀ slots₀} (hUse : uses C₀ (StageParity.drive D S₀))
    (hSep : ∀ k : Fin g₀.length, QG.Scalar.Laboratory.labStepSeparated (g₀.get k))
    (s : Preset) (u : ℝ) {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C₀ G)
    {l : ℝ} (hInit : ∀ v, G l v = v) (t : ℝ) :
    Commute (uncompressedClockSum C T s u) (unitaryOp (G t)) := by
  obtain ⟨R, hR⟩ := uncompressedClockSum_working_spectator C T a K b hx B hL F hB s u
  exact gateDerivative_commute_of_does C₀ hUse hSep
    (fun _ _ hU => QG.Scalar.Laboratory.labOrdinary_does_commute D _ R hR hU) hG hInit t

end QG.Scalar.Measurements.Laboratory
