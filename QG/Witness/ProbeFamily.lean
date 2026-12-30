import QG.Witness.Einstein
import QG.Approximation.Regulators.Bands
import QG.Approximation.Symbols.ReadPhase
import QG.Oscillator.SolvedFamily

/-! Measurability of the actual permanent trial and displaced
ground, in the Lebesgue coordinates of a fixed count pair. The
parameters need not be in a box covered by a gap estimate. -/

noncomputable section
open MeasureTheory
namespace QG.Witness
open ScalarModel QG.Approximation QG.Oscillator

variable {a b : ℕ} (P : WeightedAxes) (A : Counts)

theorem continuousFrame (i : Fin (A.g+A.s)) :
    Continuous fun θ : Box a b => (P.frameAt A.g A.s θ).frame i := by
  have h := (P.continuous_lift (g := A.g) (s := A.s) (a := a) (b := b)
    (Geometry.phaseBasis (.inl i))).fst
  exact h.congr fun θ => congrArg Prod.fst (lift_phase_q (P.frameAt A.g A.s θ) i)

theorem continuousSlot (z : Slice) :
    Continuous fun θ : Box a b => (P.frameAt A.g A.s θ).project z :=
  (PiLp.continuous_toLp 2 (fun _ : Fin (A.g+A.s) => ℝ)).comp
    (continuous_pi fun i => continuous_flat.comp
      ((continuousFrame P A i).prodMk continuous_const))

variable (c : Constants) (L : Bands) (β : Series)

theorem continuousTrial :
    Continuous (Y := (oscillatorSpace (A.g+A.s)).E) fun θ : Box a b =>
      refVector (p := einsteinPlan c P β) (L.permanent c).ref (A.box θ) :=
  (L.permanent c).vector A a b

variable {d : ℕ} (hd : Even d) (w : Wall)

def bandOscillator (s : Site) : ScalarModel.Oscillator (oscillatorSpace (s.g+s.s)) c.hbar s.g s.s :=
  atDegree (einsteinPlan c P β) (refVector (L.permanent c).ref) s d hd w

set_option maxHeartbeats 800000 in
theorem bandFamily :
    let T : Box a b × Wall → ScalarModel.Oscillator (oscillatorSpace (A.g+A.s)) c.hbar A.g A.s :=
      fun p => bandOscillator P c L β hd p.2 (A.box p.1)
    Continuous (fun p => ScalarModel.resolvent (T p)) ∧
      Measurable (fun p => (T p).bottom) ∧
      StronglyMeasurable (fun p => (T p).dyn.S.vacuum) := by
  let p := einsteinPlan c P β
  let r := refVector (p := p) (L.permanent c).ref
  intro T
  let B (x : Box a b × Wall) := P.frameAt A.g A.s x.1
  have hq := jet_family (B := B) p.chart β d
    (fun i => (continuousFrame P A i).comp continuous_fst)
  have hw : Continuous (fun x : Box a b × Wall => x.2.val * β.wall d) :=
    (continuous_subtype_val.comp continuous_snd).mul continuous_const
  have hl (x : Box a b × Wall) :
      WallLaw c.quantum (coordinates (A.g+A.s)) β d x.2
        (Geometry.jetList p.chart β (B x) d) (T x).raw :=
    (atDegree_model p r (A.box x.1) d hd x.2).wall
  exact ⟨continuous_wall_resolvent (A := T) hl hq hw,
    measurable_wall_ground (A := T) hl hq hw
    ((continuousTrial P A c L β).comp continuous_fst).stronglyMeasurable
    (fun x => atDegree_chosen p r (A.box x.1) d hd x.2)⟩

theorem bandProbes (z : Label) :
    StronglyMeasurable (β := (oscillatorSpace (A.g+A.s)).E) fun θ : Box a b =>
      (bandOscillator P c L β hd w (A.box θ)).dyn.displaced z := by
  have hv := (bandFamily (a := a) (b := b) P A c L β hd).2.2.comp_measurable
    (measurable_id.prodMk (measurable_const (a := w)))
  have h := (continuous_weylCoord (n := A.g+A.s) c.hbar).comp_stronglyMeasurable
    (((continuousSlot P A z.1).prodMk (continuousSlot P A z.2)).stronglyMeasurable.prodMk hv)
  have he (θ : Box a b) :=
    (atDegree_model (einsteinPlan c P β) (refVector (L.permanent c).ref)
      (A.box θ) d hd w).displacement z
  change StronglyMeasurable (β := (oscillatorSpace (A.g+A.s)).E) fun θ : Box a b =>
    let D := (bandOscillator P c L β hd w (A.box θ)).dyn
    D.S.act (.disp z) D.S.vacuum
  simp only [bandOscillator,he]
  exact h

end QG.Witness
