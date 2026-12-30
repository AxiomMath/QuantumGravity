import QG.Scalar.Laboratory.Controls.LabOrdinarySpectator
import QG.Scalar.Laboratory.Controls.LabGateInvolution
import QG.Scalar.Laboratory.Dials.LabCircle

/-! A laboratory circle with gates and clips preserving the installed
ordinary zero-clock column. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.InstalledSupply

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {r : ℕ}

omit [Fintype ι] in
/-- The installed spare frame supplies complex orthogonality to both copies
for the original working quadratures. -/
theorem dialWorking_pair_eq_zero {D : Ordinary A} {m : ℕ} (F : Canonical.Spares.Frame D m)
    (B : Canonical.Timing.DialBank x r) (hB : Canonical.Spares.disjointClock F B) :
    ∀ j i, pairAmp (clockAmp B j) (A.q i) = 0 ∧ pairAmp (clockAmp B j) (A.p i) = 0 := by
  rintro ⟨⟨s, k⟩, reflected⟩ i
  rw [← (F.first i).1, ← (F.first i).2]
  have h := hB s k (.inl i)
  cases reflected
  · exact ⟨h.1, h.2.1⟩
  · exact h.2.2

/-- The same ordinary preset ladder and the same zero-clock projection
admit commuting logarithms and clipped momenta for the frozen schedule. -/
theorem dialWorking_schedule_commutes (D : Ordinary A)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (B : Canonical.Timing.DialBank x r) (T : Columns x.H (Clock r → ℕ))
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)
    (hOrth : ∀ j i, pairAmp (clockAmp B j) (A.q i) = 0 ∧ pairAmp (clockAmp B j) (A.p i) = 0)
    (g : List (Step ι)) (hg : ∀ i : Fin g.length, labStepSeparated (g.get i)) {M : ℝ} (hM : 0 < M) :
    (∀ i : Fin g.length, ∃ K : Op x.H, Canonical.Timing.logGate D (g.get i) K ∧
      Commute (projector (T.V 0)) K) ∧
    (∀ i, Commute (projector (T.V 0))
      ((w.freeΦ (A.p i)).bounded (fun u => (labMomentumClip M u : ℂ)))) := by
  let Q := projector (T.V 0)
  have hLines := dialWorking_lines_commute a S b hx B T hL hOrth
  have hq (i : ι) := Fields.field_ordinary x a S b hx w (A.skew.1 i).1
  have hp (i : ι) := Fields.field_ordinary x a S b hx w (A.skew.1 i).2
  obtain ⟨R, hR⟩ := labOrdinary_spectator_of_lines D Q hq hp hLines
  refine ⟨?_, dialWorking_clips_commute a S b hx B T hL (fun j i => (hOrth j i).2) hM⟩
  intro i
  obtain ⟨U, hInv, hAct⟩ := labStep_involution D (g.get i) (hg i)
  exact labOrdinary_logGate_of_involution D Q R hR hInv hAct

/-- The actual smooth drive of the supplied schedule preserves the same
ordinary zero-clock range when built with the separated gate addresses. -/
theorem exists_labDialCircle {D : Ordinary A} {m : ℕ} (F : Canonical.Spares.Frame D m)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (B : Canonical.Timing.DialBank x r) (hB : Canonical.Spares.disjointClock F B)
    (T : Columns x.H (Clock r → ℕ))
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)
    {L ε M : ℝ} (hTime : 0 < L) (hε : 0 < ε) (hM : 0 < M)
    (y : Means ι) (hy : ∀ i (k : ℕ), ContDiff ℝ k (y i))
    (g : List (Step ι)) (hg : ∀ i : Fin g.length, labStepSeparated (g.get i))
    (times : List (ℝ × ℝ)) (hm : times.length = g.length)
    (hSlots : ∀ i : Fin times.length, InteriorSlot L (times.get i)) :
    ∃ C : Canonical.Timing.Circle D L ε y g times,
      C.cutoff = labMomentumClip M ∧ ∀ z, Commute (projector (T.V 0)) (C.B z) := by
  obtain ⟨hGates, hClips⟩ :=
    dialWorking_schedule_commutes D a S b hx B T hL (dialWorking_pair_eq_zero F B hB) g hg hM
  exact exists_labCircle_preserving D hTime hε hM y hy g times hm hSlots _ hGates hClips

end QG.Scalar.Laboratory
