import QG.Canonical.BlackHoles.Driven
import QG.Spectral.Forms
import QG.Witness.Global
import QG.Recognition.TimeAverage

/-! Powered trials for Theorem 16(vi). The full outgoing engine, apparatus costs and trial
quantifiers, including the instrument and guide pullbacks. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace QG.Canonical.BH.Driven
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.Driven

section Engine

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}
variable (Y : Engine E)

/-- The free generator uses the physical field wait and every installed equipment factor. -/
theorem poweredBaseAction (t : ℝ) (v : x.H.E) (u : E.internal.E)
    (r : E.frame.body.E) (a : Y.dial.H.E) :
    Y.base.bounded (forward 1 t) (Y.parts.pair (E.kit.split.pair v (E.extras.pair u r)) a) =
      Y.parts.pair (E.kit.split.pair (x.wait (c.length * t) v)
        (E.extras.pair (E.charges.bounded (forward 1 t) u)
          (E.frame.price.bounded (forward 1 t) r))) a := by
  rw [Y.sum, E.kit.action, E.all]

/-- Autonomous evolution preserves the full unconditional total-energy law. -/
theorem poweredLaw (t : ℝ) (z : Y.H.E) :
    Y.total.law (Y.evolution t z) = Y.total.law z := by
  rw [Y.wait, Recognition.boundedLaw Y.total (Recognition.forwardBB 1 t)]
  have h : (fun e => ENNReal.ofReal (‖forward 1 t e‖ ^ 2)) = 1 := by
    funext e
    simp [Recognition.forwardNorm]
  rw [Recognition.weight, h, withDensity_one]

theorem poweredAtTimeLaw (v : x.H.E) (t s : ℝ) :
    Y.total.law (Y.atTime t v) = Y.total.law (Y.atTime s v) := by
  change Y.total.law (Y.evolution t (Y.start v)) = Y.total.law (Y.evolution s (Y.start v))
  rw [poweredLaw, poweredLaw]

theorem poweredMean (v : x.H.E) (t : ℝ) :
    rawMean Y.total (Y.atTime t v) = rawMean Y.total (Y.atTime 0 v) := by
  unfold rawMean
  rw [poweredAtTimeLaw Y v t 0]

/-- The whole base is measured through its own spectrum. The clock control is read
on the evolved engine, alongside the bounded dial tick in `Engine.energyRead`. -/
def poweredBaseControl (v : x.H.E) (t : ℝ) : ℝ :=
  rawMean Y.base (Y.atTime t v) + (ev (Y.atTime t v) Y.control).re

def poweredWork (v : x.H.E) (t : ℝ) : ℝ :=
  Y.energyRead v 0 - Y.energyRead v t

def poweredVariation (v : x.H.E) : ℝ :=
  ∫ t in (0:ℝ)..Y.stop, |deriv (Y.energyRead v) t|

theorem poweredGraph (t : ℝ) {z w : Y.H.E} (h : Graph Y.total.operator z w) :
    Graph Y.total.operator (Y.evolution t z) (Y.evolution t w) := by
  rw [Y.wait t z, Y.wait t w]
  exact Spectral.boundedPreserves Recognition.freqMeas (Recognition.forwardBB 1 t) h

theorem poweredStart (v : x.H.E) : Y.atTime 0 v = Y.start v := by
  change Y.evolution 0 (Y.start v) = Y.start v
  rw [Y.wait]
  exact (Recognition.boundedCongr Y.total (Recognition.forwardBB 1 0) Recognition.bbOne
    (Filter.Eventually.of_forall fun e => by simp [forward])).trans (Recognition.boundedOne _ _)

theorem poweredAtTimeGraph (v : x.H.E) (t : ℝ) {w : Y.H.E}
    (h : Graph Y.total.operator (Y.atTime 0 v) w) :
    Graph Y.total.operator (Y.atTime t v) (Y.evolution t w) := by
  rw [poweredStart] at h
  exact poweredGraph Y t h

/-- All terms in the charge identity are actual expectations. The first moments
of both unbounded spectra are finite under the given total operator graph. -/
theorem poweredBalance (v : x.H.E) (t : ℝ) {w : Y.H.E}
    (h : Graph Y.total.operator (Y.atTime 0 v) w) :
    Integrable (fun e : ℝ => e) (Y.total.law (Y.atTime t v)) ∧
    Integrable (fun e : ℝ => e) (Y.base.law (Y.atTime t v)) ∧
    rawMean Y.total (Y.atTime t v) = poweredBaseControl Y v t + Y.energyRead v t := by
  let ψ := Y.atTime t v
  have ht := poweredAtTimeGraph Y v t h
  have hb := (Y.aut ψ (Y.evolution t w)).mp ht
  refine ⟨Spectral.firstMoment ht, Spectral.firstMoment hb, ?_⟩
  have htotal := Spectral.operatorPair ht
  have hbase := Spectral.operatorPair hb
  change _ = rawMean Y.total ψ at htotal
  change _ = rawMean Y.base ψ at hbase
  simp only [inner_sub_right, Complex.sub_re] at hbase
  unfold poweredBaseControl Engine.energyRead ev
  change rawMean Y.total ψ = rawMean Y.base ψ + (⟪ψ, Y.control ψ⟫_ℂ).re +
    (⟪ψ, Y.parts.right.pull (tick Y.dial) ψ⟫_ℂ).re
  linarith only [htotal, hbase]

/-- Signed dial loss is the gain of the whole base and actual control. -/
theorem poweredWorkBalance (v : x.H.E) (t : ℝ) {w : Y.H.E}
    (h : Graph Y.total.operator (Y.atTime 0 v) w) :
    poweredWork Y v t = poweredBaseControl Y v t - poweredBaseControl Y v 0 := by
  unfold poweredWork
  linarith only [(poweredBalance Y v 0 h).2.2, (poweredBalance Y v t h).2.2, poweredMean Y v t]

end Engine

variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {F : Barrier} {f : Factors x}
variable {B : System w f J F} {i : Bool} {R : ℝ}
variable {d : Mesh} {b : Radius} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Occupation B} {h : R ≥ A.first}
variable {ε C δ : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}
variable (V : Run Q r)

/-- First-moment suppliers for every loaded vector and the separate armed blank.
The condition can be used on each draw, including when the run's success tests fail. -/
def PoweredMeanDomain : Prop :=
  (∀ u : Letters.E, ‖u‖ = 1 →
    Integrable (fun e : ℝ => e) (V.engine.total.law (V.state u 0))) ∧
  Integrable (fun e : ℝ => e) (V.engine.total.law (V.engine.atTime 0 x.o))

theorem poweredLoadedGraph (hc : V.charge ε) (u : Letters.E) (hu : ‖u‖ = 1) :
    ∃ w, Graph V.engine.total.operator (V.state u 0) w :=
  let ⟨w, hw, _⟩ := (hc.1.2.2.2.2 u hu).2.1
  ⟨w, hw⟩

theorem poweredMeanDomain_of_charge (hc : V.charge ε)
    (hb : Integrable (fun e : ℝ => e) (V.engine.total.law (V.engine.atTime 0 x.o))) :
    PoweredMeanDomain V := by
  refine ⟨fun u hu => ?_, hb⟩
  obtain ⟨_, hw⟩ := poweredLoadedGraph V hc u hu
  exact Spectral.firstMoment hw

theorem poweredLoadedWork (hc : V.charge ε) (u : Letters.E) (hu : ‖u‖ = 1) :
    |poweredWork V.engine (Q.incoming u) V.engine.stop| ≤ ε ∧
    IntervalIntegrable (deriv (V.engine.energyRead (Q.incoming u))) volume 0 V.engine.stop ∧
    poweredVariation V.engine (Q.incoming u) ≤ R ^ (1 + ε) := by
  have h := (hc.1.2.2.2.2 u hu).2.2
  exact ⟨by simpa only [poweredWork, abs_sub_comm] using h.1, h.2.1, h.2.2⟩

/-- Full engine output. The port contains the field and all apparatus branches,
including the parts complementary to the guide. -/
def poweredInstrument : Instrument x.H V.engine.H (ℕ × (ℕ → ℝ)) Unit :=
  Witness.channelFamily
    (fun _ => Recognition.inclusionChannel (V.engine.atTime V.engine.stop))
    (fun _ _ => measurable_const)

theorem poweredInstrumentPull (history : ℕ × (ℕ → ℝ)) (T : Op V.engine.H) :
    ((poweredInstrument V).event history Set.univ).pull T =
      isometry (V.engine.atTime V.engine.stop) T := by
  unfold poweredInstrument
  rw [Witness.channelPull]
  let W := (V.engine.atTime V.engine.stop).toContinuousLinearMap
  change (Recognition.sandwich W + Recognition.sandwich (0 : Between x.H V.engine.H)) T = _
  rw [add_apply, Recognition.sandwichZero, add_zero]
  rfl

variable (background : Label) (history : ℕ × (ℕ → ℝ))

/-- The request's input-carrier control field holds the constant compression of
the autonomous control to the installed input. The actual control on the engine
and its kit schedule are `V.engine.control` and `V.engine.schedule`.
Use `PoweredMeanDomain` to certify first-moment prices for a whole run. -/
def poweredRequest (v : x.H.E) (hv : ‖v‖ = 1) : Request x.H where
  port := V.engine.H
  outcome := Unit
  background := background
  stock := Density.pure v hv
  history := history
  clock := V.engine.total
  controls := [fun _ => isometry V.engine.start V.engine.control]
  peak := rawMean V.engine.total (V.engine.atTime 0 v)
  work := poweredWork V.engine v V.engine.stop
  proposed := poweredInstrument V

def poweredLoadedRequest (u : Letters.E) (hu : ‖u‖ = 1) : Request x.H :=
  poweredRequest V background history (Q.incoming u) (by simpa only [LinearIsometry.norm_map])

def poweredBlankRequest : Request x.H :=
  poweredRequest V background history x.o (Cutoffs.vacuumNorm x.D)

variable {v : x.H.E} {hv : ‖v‖ = 1}

theorem poweredRequestPull (T : Op V.engine.H) :
    ((poweredRequest V background history v hv).proposed.event history Set.univ).pull T =
      isometry (V.engine.atTime V.engine.stop) T :=
  poweredInstrumentPull V history T

theorem poweredRequestRead (T : Op V.engine.H) :
    let req := poweredRequest V background history v hv
    req.stock.read ((req.proposed.event history Set.univ).pull T) =
      ev (V.engine.atTime V.engine.stop v) T := by
  dsimp only
  rw [poweredRequestPull]
  change (Density.pure v hv).read
    (Recognition.sandwich (V.engine.atTime V.engine.stop).toContinuousLinearMap T) = _
  rw [Witness.pureRead, Recognition.sandwichEntry]
  rfl

theorem poweredRequestPeak (hm : Integrable (fun e : ℝ => e)
    (V.engine.total.law (V.engine.atTime 0 v))) (t : ℝ) :
    Integrable (fun e : ℝ => e) (V.engine.total.law (V.engine.atTime t v)) ∧
    (poweredRequest V background history v hv).peak = rawMean V.engine.total (V.engine.atTime t v) := by
  exact ⟨by rwa [poweredAtTimeLaw V.engine v t 0], (poweredMean V.engine v t).symm⟩

theorem poweredRequestTerminal (X : Op Q.tape.H) :
    isometry Q.incoming
      (((poweredRequest V background history v hv).proposed.event history Set.univ).pull
        (V.line.deliver V.engine.stop X)) = V.read.record.pull X := by
  rw [poweredRequestPull, V.field]
  let S := Q.incoming.toContinuousLinearMap
  let W := (V.engine.atTime V.engine.stop).toContinuousLinearMap
  let T := V.line.deliver V.engine.stop X
  change S.adjoint.comp ((W.adjoint.comp (T.comp W)).comp S) =
    (W.comp S).adjoint.comp (T.comp (W.comp S))
  rw [ContinuousLinearMap.adjoint_comp]
  simp only [ContinuousLinearMap.comp_assoc]

theorem poweredRequestPrefix (y : ℝ) (X : Op (V.read.d.H (Q.tape.through y))) :
    isometry Q.incoming
      (((poweredRequest V background history v hv).proposed.event history Set.univ).pull
        (V.line.deliver V.engine.stop (V.read.d.past y X))) =
      (V.read.record.pull ∘ V.read.d.past y) X :=
  poweredRequestTerminal V background history (V.read.d.past y X)

theorem poweredRequestBlank (X : Op Q.tape.H) :
    let req := poweredBlankRequest V background history
    req.stock.read ((req.proposed.event history Set.univ).pull (V.line.deliver V.engine.stop X)) =
      V.read.blank.read X := by
  rw [V.armedBlank]
  exact poweredRequestRead V background history (V.line.deliver V.engine.stop X)

end QG.Canonical.BH.Driven
