import QG.Scalar.Laboratory.Dials.LabDialCircle

/-! The physical laboratory circle fixed before the choice of Fourier cutoff. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.InstalledSupply

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {m : ℕ}

/-- The address data choose one logarithm per scheduled step. The same
logarithms and clips commute with every later ordinary dial bank. -/
theorem dialWorking_schedule_commutes_for_banks (F : Canonical.Spares.Frame D m)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (g : List (Step ι)) (hg : ∀ i : Fin g.length, labStepSeparated (g.get i))
    {M : ℝ} (hM : 0 < M) :
    ∃ K : Fin g.length → Op x.H,
      (∀ i, Canonical.Timing.logGate D (g.get i) (K i)) ∧
      ∀ (r : ℕ) (B : Canonical.Timing.DialBank x r) (_ : Canonical.Spares.disjointClock F B)
        (T : Columns x.H (Clock r → ℕ))
        (_ : ∀ j, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
          (w.freeΦ (modeQ (clockAmp B j))) (w.freeΦ (modeP (clockAmp B j))) j),
        (∀ i, Commute (projector (T.V 0)) (K i)) ∧
        (∀ j, Commute (projector (T.V 0))
          ((w.freeΦ (A.p j)).bounded (fun u => (labMomentumClip M u : ℂ)))) := by
  choose U hInv hAct using fun i : Fin g.length => labStep_involution D (g.get i) (hg i)
  let K (i : Fin g.length) : Op x.H := (Real.pi / 2) • (1 - unitaryOp (U i))
  refine ⟨K, fun i => labLog_of_involution D _ _ (hInv i) (hAct i), ?_⟩
  intro r B hB T hL
  let Q := projector (T.V 0)
  have hOrth := dialWorking_pair_eq_zero F B hB
  have hLines := dialWorking_lines_commute a S b hx B T hL hOrth
  have hq (j : ι) := Fields.field_ordinary x a S b hx w (A.skew.1 j).1
  have hp (j : ι) := Fields.field_ordinary x a S b hx w (A.skew.1 j).2
  obtain ⟨R, hR⟩ := labOrdinary_spectator_of_lines D Q hq hp hLines
  refine ⟨?_, dialWorking_clips_commute a S b hx B T hL (fun j i => (hOrth j i).2) hM⟩
  intro i
  have h := labOrdinary_does_commute D Q R hR (hAct i)
  exact ((Commute.one_right Q).sub_right h).smul_right (Real.pi / 2)

/-- One smooth circle fixed by the working frame and schedule preserves the
zero-clock columns of every admissible later choice of dial bank. -/
theorem exists_labDialCircle_for_banks (F : Canonical.Spares.Frame D m)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    {L ε M : ℝ} (hTime : 0 < L) (hε : 0 < ε) (hM : 0 < M)
    (y : Means ι) (hy : ∀ i (k : ℕ), ContDiff ℝ k (y i))
    (g : List (Step ι)) (hg : ∀ i : Fin g.length, labStepSeparated (g.get i))
    (times : List (ℝ × ℝ)) (hm : times.length = g.length)
    (hSlots : ∀ i : Fin times.length, InteriorSlot L (times.get i)) :
    ∃ C : Canonical.Timing.Circle D L ε y g times, C.cutoff = labMomentumClip M ∧
      ∀ (r : ℕ) (B : Canonical.Timing.DialBank x r) (_ : Canonical.Spares.disjointClock F B)
        (T : Columns x.H (Clock r → ℕ))
        (_ : ∀ j, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
          (w.freeΦ (modeQ (clockAmp B j))) (w.freeΦ (modeP (clockAmp B j))) j) z,
        Commute (projector (T.V 0)) (C.B z) := by
  obtain ⟨K, hK, hBank⟩ := dialWorking_schedule_commutes_for_banks F a S b hx g hg hM
  let κ := Σ (r : ℕ) (B : Canonical.Timing.DialBank x r),
    {T : Columns x.H (Clock r → ℕ) // Canonical.Spares.disjointClock F B ∧
      ∀ j, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
        (w.freeΦ (modeQ (clockAmp B j))) (w.freeΦ (modeP (clockAmp B j))) j}
  let Q (k : κ) := projector (k.2.2.val.V 0)
  have hGate (i : Fin g.length) : ∃ K : Op x.H, Canonical.Timing.logGate D (g.get i) K ∧
      ∀ k, Commute (Q k) K := by
    refine ⟨K i, hK i, ?_⟩
    rintro ⟨r, B, T, hB, hL⟩
    exact (hBank r B hB T hL).1 i
  have hClip (i : ι) (k : κ) : Commute (Q k)
      ((w.freeΦ (A.p i)).bounded (fun u => (labMomentumClip M u : ℂ))) :=
    (hBank k.1 k.2.1 k.2.2.property.1 k.2.2.val k.2.2.property.2).2 i
  obtain ⟨C, hCut, hC⟩ :=
    exists_labCircle_preserving_family D hTime hε hM y hy g times hm hSlots (κ := κ) Q hGate hClip
  exact ⟨C, hCut, fun r B hB T hL z => hC ⟨r, B, T, hB, hL⟩ z⟩

end QG.Scalar.Laboratory
