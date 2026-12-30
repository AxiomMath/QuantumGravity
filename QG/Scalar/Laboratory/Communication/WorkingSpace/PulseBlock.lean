import QG.Scalar.Laboratory.Communication.WorkingSpace.OrdinaryBlock
import QG.Scalar.Laboratory.Communication.Offers.AlignedSupply
import QG.Scalar.Laboratory.Communication.Offers.DialRows

/-! On the common occupation index the ordinary pulse is the finite
clock sum of the exact combined matrix units followed by the pilot shift. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Ordinary Means Step Frequency pilotShift)
open OccupationSeries (matrixUnit)
open AlignedSupply AlignedReset
open QG.Scalar.Laboratory (occupiedClock ordinaryClockPulse zeroClockCoordinate)
open private QG.Scalar.Laboratory.labDisplacements_commute from QG.Scalar.Laboratory.Controls.LabComparedDial
open private QG.Scalar.Laboratory.amplitude_finset_sum QG.Scalar.Laboratory.pair_finset_sum from QG.Scalar.Laboratory.Controls.WorkingCorrection

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {O : Ordinary A} {m r : ℕ}

private theorem pilotShift_clockMatrixUnit (F : Canonical.Spares.Frame O m)
    (σ : Shear c) (S : Sectors x.H) (β : WhiteBasis) (hx : x.θ.boundary = σ.boundary S β)
    (B : DialBank x r) (hB : Canonical.Spares.disjointClock F B)
    (T : Columns x.H (Clock r → ℕ))
    (hT : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)
    (y : Means ι) (a b : Clock r → ℕ) (v : x.H.E) :
    matrixUnit T b a (pilotShift A y v) = pilotShift A y (matrixUnit T b a v) := by
  let f (i : ι) := ((-y i (-1) : ℝ) : ℂ) • A.p i
  have hf (i : ι) : Amplitude (f i) := amplitude_smul _ (A.skew.1 i).2
  have hF : x.F.D = S.displacement := congrArg (fun Z : BoundaryData c x.H => Z.fock.D) hx
  have hShift : pilotShift A y = S.displacement (∑ i, f i) := by
    rw [pilotShift, hF]
    simp only [f, Complex.coe_smul]
  have hLine (g : Amp) (hg : Amplitude g) (hOrth : ∀ i, pairAmp g (A.q i) = 0 ∧ pairAmp g (A.p i) = 0) :
      Commute (unitaryOp (S.displacement g)) (unitaryOp (pilotShift A y)) := by
    rw [hShift]
    apply QG.Scalar.Laboratory.labDisplacements_commute S hg (QG.Scalar.Laboratory.amplitude_finset_sum f Finset.univ (fun i _ => hf i))
    rw [QG.Scalar.Laboratory.pair_finset_sum f Finset.univ hg (fun i _ => hf i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [f, pair_smul_right, (hOrth i).2, mul_zero]
  obtain ⟨R, hR⟩ := DialRows.clock_spectator_of_displacements σ S β hx F B hB T hT hLine
  exact (DFunLike.congr_fun (QG.Scalar.Laboratory.labColumns_intertwiner_commutes T (R₀ := R) hR a b).eq v).symm

set_option maxHeartbeats 800000 in
/-- The ordinary pulse agrees on every index with the prescribed
clock-weighted matrix units. A nonzero high input has zero column. -/
theorem ordinaryPulseState_matrixUnits (F : Canonical.Spares.Frame O m)
    (σ : Shear c) (S : Sectors x.H) (β : WhiteBasis) (hx : x.θ.boundary = σ.boundary S β)
    (B : DialBank x r) (hB : Canonical.Spares.disjointClock F B)
    (D : Columns x.H (Low ι m r → ℕ))
    (hD : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (Sum.elim F.q (modeQ ∘ clockAmp B) i))
      (w.freeΦ (Sum.elim F.p (modeP ∘ clockAmp B) i)) i)
    (T : Columns x.H (Clock r → ℕ))
    (hT : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)
    (e : ℕ ≃ Occupations ι m r) {s₀ ε : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}
    (C : Circle O s₀ ε y g t) (hw : 0 < C.weight r) (s : Preset)
    (hZero : ∀ i, pilotShift A y ((ordinaryReset F e).vec i) ∈ range (T.V 0)) (i : ℕ) :
    (ordinaryPulseState F e T C hw s hZero).vec i =
      if e i ∘ Sum.inr = 0 then
        ∑ k : Frequency r, (C.initial k / C.weight r) •
          pilotShift A y (matrixUnit D (Sum.elim 0 (occupiedClock (s, k) false)) (e i ∘ Sum.inl) x.o)
      else 0 := by
  let a := e i ∘ Sum.inl
  have hUnits := ordinaryBlock_matrixUnits_vacuum F σ S β hx B D hD T hT a
  have hHigh : (e i ∘ Sum.inr = 0) ↔ ∀ k : Fin 40, e i (.inr k) = 0 := by
    constructor
    · exact fun h k => congrFun h k
    · exact fun h => funext h
  have hClock : (a ∘ Sum.inr = 0) ↔ ∀ k : Clock r, e i (.inl (.inr k)) = 0 := by
    constructor
    · exact fun h k => congrFun h k
    · exact fun h => funext h
  have hReset : (ordinaryReset F e).vec i =
      if e i ∘ Sum.inr = 0 then matrixUnit D 0 a x.o else 0 := by
    simp only [ordinaryReset_vec, hUnits.1, hHigh, hClock]
    by_cases hh : ∀ k : Fin 40, e i (.inr k) = 0
    · rw [ite_eq_left hh]
      by_cases hc : ∀ k : Clock r, e i (.inl (.inr k)) = 0
      · rw [ite_eq_left ⟨hc, hh⟩, ite_eq_left hc]; rfl
      · rw [ite_eq_right (fun h => hc h.1), ite_eq_right hc]
    · rw [ite_eq_right (fun h => hh h.2), ite_eq_right hh]
  have hSum (v : x.H.E) : ordinaryClockPulse T C s (zeroClockCoordinate T v) =
      ∑ k : Frequency r, (C.initial k / C.weight r) • matrixUnit T (occupiedClock (s, k) false) 0 v := by
    simp only [ordinaryClockPulse, sum_apply, smul_apply,
      zeroClockCoordinate, matrixUnit, ContinuousLinearMap.comp_apply]
  rw [ordinaryPulseState_vec, hSum, hReset]
  split_ifs with hh
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [pilotShift_clockMatrixUnit F σ S β hx B hB T hT, ← hUnits.2]
  · simp only [map_zero, smul_zero, Finset.sum_const_zero]

end QG.Scalar.Measurements.Laboratory
