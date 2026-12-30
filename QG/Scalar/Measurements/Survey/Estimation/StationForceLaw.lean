import QG.Scalar.Measurements.Survey.Estimation.StationForceCompare
import QG.Scalar.Measurements.Survey.Estimation.StationForceContinuous
import QG.Scalar.Measurements.Stations.Writing.StationPilotPaths
import QG.Scalar.Measurements.Survey.Estimation.PilotOrdinaryDistance

/-! The two physical force tests on the six-level observation tree. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition QG.Approximation
open scoped Classical Interval

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations Canonical.StationSources Canonical.StationFlags
open ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.NativePilotTree (histories)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {b : ℝ} {χ : Test} {P : Prior e χ b Barriers.modes} {N : ℕ} {L C : ℝ}
    {S : History → Tangent} {Φ : Geometry.EinsteinFlow c}

def stationForceDisplacement (S : History → Tangent) (P : Prior e χ b Barriers.modes)
    (β : P.box) (a : Arm w L) (t : ℝ) : Amp :=
  frameRep (stationForcePrefix (returnedAxis S P a β.val) a.h a.start t)

/-- Only unmodulated displaced vacuum is needed in the graph test.
The factor for the signed envelope is paid after the estimate. -/
def StationForceTest (S : History → Tangent) (T : PilotPlan w P N L C)
    (β : P.box) (F : Sectors x.H) (i : Fin 6) (r : Record) (ε : ℝ) : Prop :=
  let a := T.arms i r
  let g := returnedAxis S P a β.val
  let test := fun (B : ℝ → Op x.H) => ∀ j : Fin a.P, ∀ t ∈ tsupport a.h,
    let v := F.displacement (Real.sqrt j.val • stationForceDisplacement S P β a t) F.vac
    ∀ z, Graph (w.freeΦ (g t)).operator v z → ‖z - B t v‖ ≤ ε
  match T.sites i r with
  | .rim _ _ _ => test (fun s => stationRimField T.design w (Real.sqrt a.P) (g s))
  | .grazing _ _ u date E =>
    ∀ V : Bool → ℝ → Unitary x.H x.H,
      (∀ side s j (t : ℝ) v, w.W (t • axis (E side).frame j) (V side s v) =
        V side s (x.F.D (t • pilotBandAxes (S [(P.z β.val,s)]) (E side) (T.K i) j) v)) →
      test (fun s => pullOp (V (decide (s ∉ bumpDates u (date false))) s)
        (a.cut s * a.generator s * a.cut s))

/-- Use the same displacement for the conditional moments and the
unhalved ordinary record comparison. A prefix with no graph test costs
its full ideal probability on each side. -/
theorem stationForceLaw (hΦ : QG.Scalar.Integration.PilotBounds Φ e S) (T : PilotPlan w P N L C)
    (β : P.box) (F : Sectors x.H) (hF : x.F = F.fock c.hbar)
    (he : ∀ i r, T.authorized i r) (hp : ∀ i r, pairedFlight S T i r)
    (U : ∀ i r, Fin (T.arms i r).P → ℝ → Unitary x.H x.H)
    (hU : ∀ i r, StationPilotPath S T β i r (U i r)) :
    let d := fun i r => stationForceDisplacement S P β (T.arms i r) (T.arms i r).stop
    let V := fun i r j => U i r j (T.arms i r).stop
    let Y := pilotIdealKernel T S β F d he
    (∀ i r, Amplitude (d i r) ∧ ∀ M, impulseBound (returnedAxis S P (T.arms i r) β.val)
        (T.arms i r).h M → normAmp (d i r) ≤ M) ∧
    ∀ δ : Fin 6 → Record → ℝ, (∀ i (r : ↥(histories T i.val)),
      let a := T.arms i r.val
      1 ≤ δ i r.val ∨ ∃ ε ≥ 0, StationForceTest S T β F i r.val ε ∧
        Real.sqrt a.P * ε * (∫ s in a.start..a.stop, |a.h s|) ≤ δ i r.val) →
      pilotRecordDistance T (pilotCyclicWeight Y)
        (pilotCyclicWeight (pilotOrdinaryKernel T V he)) ≤
        ∑ i : Fin 6, ∑ r : ↥(histories T i.val), 2 * pilotPrefixWeight Y i.val r.val * δ i r.val := by
  intro d V Y
  have hg (a : Arm w L) (s : ℝ) : Amplitude (returnedAxis S P a β.val s) :=
    Geometry.DifferenceProof.mapValid (S [(P.z β.val,s)]).continuous.2 (a.valid.2.2 s)
  have hc (i : Fin 6) (r : Record) := stationForceContinuous hΦ T β i r (hp i r)
  constructor
  · intro i r
    let a := T.arms i r
    let g := returnedAxis S P a β.val
    obtain ⟨hPath,hStop,_⟩ := stationForceIntegral g a.h a.forward.le (hg a) a.valid.2.1 (hc i r)
    have hd : Amplitude (d i r) := (hPath a.stop).1
    refine ⟨hd,fun M hM => ?_⟩
    rw [impulse_norm hd ((hPath a.stop).2.1.trans hStop)]
    exact impulseBound_norm hM
  intro δ hδ
  apply pilotOrdinaryDistance T V he S β F d δ
  intro i r
  rcases hδ i r with hBad | ⟨ε,hε,hB,hCost⟩
  · exact Or.inl hBad
  let a := T.arms i r.val
  let g := returnedAxis S P a β.val
  have hA (s : ℝ) : Stone (w.freeΦ (g s)) (fun t : ℝ => F.displacement (t • g s)) := by
    have ht := w.ordinary (g s) (hg a s)
    rw [hF] at ht
    exact ht
  have ho : x.o = F.vac := (show x.o = x.F.o from x.Q.vacuum).trans (by rw [hF]; rfl)
  have hphase : stationForcePhase g a.h a.start a.stop = Canonical.Stations.phase S P a β.val :=
    (stationForceIntegral g a.h a.forward.le (hg a) a.valid.2.1 (hc i r.val)).2.2
  refine Or.inr ⟨LinearIsometry.id,?_⟩
  intro j
  let scale := Real.sqrt j.val * ε * (∫ s in a.start..a.stop, |a.h s|)
  have hs : scale ≤ δ i r.val := by
    have ht : 0 ≤ ∫ s in a.start..a.stop, |a.h s| :=
      intervalIntegral.integral_nonneg a.forward.le fun _ _ => abs_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr j.isLt.le)) hε) ht) hCost
  rw [ho,LinearIsometry.id_apply,← hphase]
  apply le_trans _ hs
  have hSol := hU i r.val
  have ht : a.stop ∈ Set.Icc a.start a.stop := ⟨a.forward.le,le_rfl⟩
  unfold StationPilotPath at hSol
  unfold StationForceTest at hB
  cases hsite : T.sites i r.val with
  | rim f y p =>
    rw [hsite] at hSol hB
    exact stationForceCompare a F g (hg a) (hc i r.val) hA
      (fun s => stationRimField T.design w (Real.sqrt a.P) (g s)) j (U i r.val j)
      (hSol j) hε (hB j) a.stop ht
  | grazing y p u date E =>
    rw [hsite] at hSol hB
    obtain ⟨W,hW,hG⟩ := hSol
    exact stationForceCompare a F g (hg a) (hc i r.val) hA
      (fun s => pullOp (W (decide (s ∉ bumpDates u (date false))) s)
        (a.cut s * a.generator s * a.cut s)) j (U i r.val j)
      (hG j) hε (hB W hW j) a.stop ht

end QG.Scalar.Measurements.Stations
