import QG.ScalarModel.BlackHoles.ScalarSample
import QG.Canonical.BlackHoles.Exterior
import QG.Canonical.BlackHoles.OpticalFourier
import QG.Canonical.BlackHoles.Horizontal
import QG.Canonical.BlackHoles.SpatialInput
import QG.Canonical.BlackHoles.ClockEntry
import QG.Canonical.BlackHoles.TravelSplit

/-! Oscillator and Fourier rows of `sp:IV:eq:extract`, Volume IV (5.72) `sp:IV:eq:release-isometry`,
`sp:IV:eq:pre` and `sp:IV:eq:spec` for the response of the actual system. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Classical
namespace QG.Canonical.ReleasedColumn
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null

def synthesis (g : Wave) (v : ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi))⁻¹ • ∫ k, cis (-k*v) * g k

def analysis (g : Wave) : Wave := OpticalFourier.analysis g

def frequencyCut (I : Set ℝ) (g : Wave) : Wave := I.indicator g

variable {c : Constants} {x : Realized c} {F : Barrier} {E : Aperture.Family F} {l : Tag}

/-- The first two affine lines form the spliced current. The remaining two
are the independent vacuum inputs of the three-port orthogonal completion. -/
def incidentCurrent (L : QG.Canonical.BH.Labelled E l) (j : Multiplet)
    (a : Fin 4) (ω v : ℝ) : ℂ :=
  if a = 0 then
    (Real.sin (L.A.angle v) / QG.Canonical.BH.ρ L.h v) •
      QG.Canonical.BH.outCurrent L.h L.A.Ψ j ω (L.h.η (M l*v))
  else if a = 1 then Real.cos (L.A.angle v) • jin ω v
  else jin ω v

def inputColumn (a : Fin 4) : Fin 3 := if a.val < 2 then 0 else ⟨a.val-1, by omega⟩

/-- Pull back an output Weyl displacement to the four incident lines.
The difference of the two conjugate smears comes from `a* − a`. -/
def incidentDisplacement (L : QG.Canonical.BH.Labelled E l) (j : Multiplet)
    (r : Fin 3) (g : Wave) (a : Fin 4) (ω : ℝ) : ℂ :=
  let f := synthesis (fun k => Real.sqrt (2/k) * (L.A.ports j k r (inputColumn a) : ℝ) * g k)
  if 0 < ω then ∫ v, (f v - conj (f v)) * conj (incidentCurrent L j a ω v) else 0

def radialMode (H : Harmonics) (L : ℝ) (j : ModeIndex) (g : Wave) : Amp :=
  dilate (length c L) (mode H j g)

/-- Both norms are needed on the current multiplicity. In the oscillator
coordinate g the ordinary smear includes the factor k^(-1/2). -/
def currentTest (g : Wave) : Prop :=
  (∀ᵐ k ∂volume, k ≤ 0 → g k = 0) ∧ MemLp g 2 volume ∧
    MemLp (fun k => g k / Real.sqrt k) 2 volume

def currentLimit (f : ℕ → Wave) (g : Wave) : Prop :=
  Tendsto (fun n => eLpNorm (f n - g) 2 volume) atTop (𝓝 0) ∧
  Tendsto (fun n => eLpNorm (fun k => (f n k-g k) / Real.sqrt k) 2 volume) atTop (𝓝 0)

def spareIndex (a : Fin 2) : Fin 3 := ⟨a.val+1, by omega⟩

def antecedent (H : Harmonics) (L : QG.Canonical.BH.Labelled E l)
    {e : ℝ} (U : FourCurrents x e (centre l)) (j : ModeIndex) (r : Fin 3) (g : Wave) :=
  (List.ofFn fun a : Fin 4 => (U.output a).pull
    (unitaryOp (x.F.D (mode H j (incidentDisplacement L (spin j) r g a))))).prod

/-- Only the selected oscillator uses the ordinary Fock representation. The two unused
currents act on its common multiplicity in the two-norm smearing topology of
Volume IV §5.7.1, `sp:IV:sec:angular-aperture-currents`. -/
structure BandIdentification (H : Harmonics) (L : QG.Canonical.BH.Labelled E l)
    {e : ℝ} (U : FourCurrents x e (centre l)) where
  carrier : Hilbert
  enter : Unitary U.ports carrier
  other : Hilbert
  split : Split x.H other carrier
  unused : Channel other x.H
  spare : Fin 2 → ModeIndex → Wave → Unitary other other
  defined : ∀ j : ModeIndex, spin j ∈ (E.design (total l)).list →
    ∀ r g, positiveBand g → ∀ a,
      Amplitude (mode H j (incidentDisplacement L (spin j) r g a))
  current : ∀ j : ModeIndex, spin j ∈ (E.design (total l)).list →
    ∀ g, positiveBand g → ∀ v,
      split.left.pull (unitaryOp (x.F.D (mode H j g))) (enter v) =
        enter (antecedent H L U j 0 g v)
  complementary : ∀ j : ModeIndex, spin j ∈ (E.design (total l)).list →
    ∀ a g, positiveBand g → ∀ v,
      split.right.pull (unitaryOp (spare a j g)) (enter v) =
        enter (antecedent H L U j (spareIndex a) g v)
  extend : ∀ a j, spin j ∈ (E.design (total l)).list →
    ∀ g, currentTest g → (∃ f, (∀ n, positiveBand (f n)) ∧ currentLimit f g) ∧
      ∀ f, (∀ n, positiveBand (f n)) → currentLimit f g → ∀ v,
        Tendsto (fun n => spare a j (f n) v) atTop (𝓝 (spare a j g v))
  commute : ∀ A C, Commute (split.left.pull A) (split.right.pull C)
  distinct : ∀ a b, a ≠ b → ∀ j k, spin j ∈ (E.design (total l)).list →
    spin k ∈ (E.design (total l)).list → ∀ g h, currentTest g → currentTest h →
      Commute (unitaryOp (spare a j g)) (unitaryOp (spare b k h))
  retainsUnused : ∀ A v, split.right.pull (unused.pull A) (enter v) = enter (U.unused.pull A v)

def releaseWave (L : QG.Canonical.BH.Labelled E l) (u : ℝ) (g : Wave) : Wave :=
  analysis fun v => QG.Canonical.BH.released L (u/M l) v • OpticalFourier.synthesis g v

def storeWave (L : QG.Canonical.BH.Labelled E l) (u : ℝ) (g : Wave) : Wave :=
  fun v => Real.cos (QG.Canonical.BH.releaseAngle L.A L.law.p (u/M l) v) • OpticalFourier.synthesis g v

/-- Index zero is the physical travelling band. The other slots carry
the optical loss, the rejected optical band, the rejected release band,
and the stored time wave. -/
def flightWaves {s : Schedule} {b : Aperture.Travel E s} (L : QG.Canonical.BH.Labelled E l)
    (y : Aperture.Optics b l) (releaseBand travelBand : Set ℝ) (u : ℝ) (g : Wave) : Fin 5 → Wave :=
  let release := releaseWave L u g
  let k := frequencyCut releaseBand release
  let optical := Aperture.optics y (u/M l) (OpticalFourier.synthesis k)
  let transmitted := analysis fun v => (optical v).1
  ![frequencyCut travelBand transmitted, analysis (fun v => (optical v).2),
    frequencyCut travelBandᶜ transmitted, frequencyCut releaseBandᶜ release, storeWave L u g]

/-- The prompt is inserted into the travelling input of the same two-output
optics. It has no release-angle multiplier. -/
def promptWaves {s : Schedule} {b : Aperture.Travel E s} (y : Aperture.Optics b l) (travelBand : Set ℝ)
    (u : ℝ) (g : Wave) : Fin 5 → Wave :=
  let optical := Aperture.optics y (u/M l) (OpticalFourier.synthesis g)
  let transmitted := analysis fun v => (optical v).1
  ![frequencyCut travelBand transmitted, analysis (fun v => (optical v).2),
    frequencyCut travelBandᶜ transmitted, 0, 0]

/-- Both actual optical outputs must belong to the Fourier domain at the
sampled age. This also applies when the optical input has a sharp mask. -/
def opticalSquare {s : Schedule} {b : Aperture.Travel E s}
    (y : Aperture.Optics b l) (u : ℝ) : Prop :=
  ∀ f : Wave, MemLp f 2 volume →
    MemLp (fun v => (Aperture.optics y (u/M l) f v).1) 2 volume ∧
      MemLp (fun v => (Aperture.optics y (u/M l) f v).2) 2 volume

private theorem releaseAngle_continuous (L : QG.Canonical.BH.Labelled E l) (u : ℝ) :
    Continuous (QG.Canonical.BH.releaseAngle L.A L.law.p (u/M l)) := by
  have hp₀ := (L.law.prompt.2.1 0).continuous
  have hp : Continuous L.law.p := by
    convert (continuous_const : Continuous (fun _ : ℝ => (1:ℝ))).sub hp₀ using 1
    ext v
    simp
  have hθ := (L.A.turnOn.1.2.1 0).continuous
  unfold QG.Canonical.BH.releaseAngle
  fun_prop

theorem releaseWave_memLp (L : QG.Canonical.BH.Labelled E l) (u : ℝ)
    {g : Wave} (hg : MemLp g 2 volume) : MemLp (releaseWave L u g) 2 volume :=
  OpticalFourier.analysis_memLp <| OpticalFourier.window_memLp
    (Real.continuous_sin.comp (releaseAngle_continuous L u)) (fun _ => Real.abs_sin_le_one _)
    (OpticalFourier.synthesis_memLp hg)

theorem storeWave_memLp (L : QG.Canonical.BH.Labelled E l) (u : ℝ)
    {g : Wave} (hg : MemLp g 2 volume) : MemLp (storeWave L u g) 2 volume :=
  OpticalFourier.window_memLp (Real.continuous_cos.comp (releaseAngle_continuous L u))
    (fun _ => Real.abs_cos_le_one _) (OpticalFourier.synthesis_memLp hg)

theorem flightWaves_memLp {s : Schedule} {b : Aperture.Travel E s}
    (L : QG.Canonical.BH.Labelled E l) (y : Aperture.Optics b l)
    {releaseBand travelBand : Set ℝ} (hRelease : MeasurableSet releaseBand)
    (hTravel : MeasurableSet travelBand) {u : ℝ} (hOptical : opticalSquare y u)
    {g : Wave} (hg : MemLp g 2 volume) (a : Fin 5) :
    MemLp (flightWaves L y releaseBand travelBand u g a) 2 volume := by
  have hR := releaseWave_memLp L u hg
  have hK := hR.indicator hRelease.nullMeasurableSet
  obtain ⟨hT, hLoss⟩ := hOptical _ (OpticalFourier.synthesis_memLp hK)
  have hT := OpticalFourier.analysis_memLp hT
  fin_cases a
  · exact hT.indicator hTravel.nullMeasurableSet
  · exact OpticalFourier.analysis_memLp hLoss
  · exact hT.indicator hTravel.compl.nullMeasurableSet
  · exact hR.indicator hRelease.compl.nullMeasurableSet
  · exact storeWave_memLp L u hg

theorem promptWaves_memLp {s : Schedule} {b : Aperture.Travel E s} (y : Aperture.Optics b l)
    {travelBand : Set ℝ} (hTravel : MeasurableSet travelBand) {u : ℝ}
    (hOptical : opticalSquare y u) {g : Wave} (hg : MemLp g 2 volume) (a : Fin 5) :
    MemLp (promptWaves y travelBand u g a) 2 volume := by
  obtain ⟨hT, hLoss⟩ := hOptical _ (OpticalFourier.synthesis_memLp hg)
  have hT := OpticalFourier.analysis_memLp hT
  fin_cases a
  · exact hT.indicator hTravel.nullMeasurableSet
  · exact OpticalFourier.analysis_memLp hLoss
  · exact hT.indicator hTravel.compl.nullMeasurableSet
  · exact MemLp.zero
  · exact MemLp.zero

/-- A unitary coordinate change for representing a retained whole-line
wave in the positive radial coordinate of an auxiliary Fock port. -/
def auxiliaryWave (g : Wave) (k : ℝ) : ℂ :=
  if 0 < k then g (Real.log k) / Real.sqrt k else 0

def armMode (H : Harmonics) (j : ModeIndex) (l : Tag) (waves : Fin 5 → Wave)
    (a : Fin 5) : Amp :=
  if a = 0 then radialMode (c := c) H (M l) j (waves a)
  else mode H j (auxiliaryWave (waves a))

def workingAge (l : Tag) (u : ℝ) : Prop :=
  u/M l ∈ Set.Icc 0 (last l+2)

/-- The actual phase derivative stays separated from every rejected
optical frequency. The prompt and the released band use the same map. -/
def opticalPhaseGap {s : Schedule} {b : Aperture.Travel E s} (y : Aperture.Optics b l)
    (releaseBand travelBand : Set ℝ) (δ u : ℝ) : Prop :=
  ∀ k ∈ releaseBand ∪ Aperture.promptBand l, ∀ k' ∉ travelBand, ∀ v,
    δ ≤ |k*deriv (y.coordinate (u/M l)) v-k'|

def inputWeyl (H : Harmonics) {L : QG.Canonical.BH.Labelled E l}
    {e : ℝ} {U : FourCurrents x e (centre l)} (I : BandIdentification H L U)
    (a : ModeIndex × Wave) : Op I.carrier :=
  I.split.left.pull (unitaryOp (x.F.D (mode H a.1 a.2)))

def outputWeyl (H : Harmonics) (L : QG.Canonical.BH.Labelled E l)
    {s : Schedule} {b : Aperture.Travel E s} (y : Aperture.Optics b l)
    (releaseBand travelBand : Set ℝ) (arms : Fin 5 → Channel x.H x.H)
    (u : ℝ) (a : ModeIndex × Wave) : Op x.H :=
  (List.ofFn fun k : Fin 5 => (arms k).pull (unitaryOp (x.F.D
    (armMode (c := c) H a.1 l (flightWaves L y releaseBand travelBand u a.2) k)))).prod

def incidentPackets (l : Tag) (E : Aperture.Family F) (releaseBand : Set ℝ) :
    Set (ModeIndex × Wave) :=
  {a | spin a.1 ∈ (E.design (total l)).list ∧ positiveBand a.2 ∧ tsupport a.2 ⊆ releaseBand}

structure Flight (H : Harmonics) (L : QG.Canonical.BH.Labelled E l)
    {e : ℝ} {U : FourCurrents x e (centre l)} (I : BandIdentification H L U)
    {s : Schedule} {b : Aperture.Travel E s} (y : Aperture.Optics b l) (R : ℝ) where
  releaseBand : Set ℝ
  travelBand : Set ℝ
  chart : travelBand = {k | Aperture.chartBand l k}
  bands : releaseBand ⊆ travelBand ∧ travelBand ⊆ Set.Ioi 0
  bandMeasurable : MeasurableSet releaseBand ∧ MeasurableSet travelBand
  opticalThroughOpening : ∀ u ∈ Horizontal.ages l, opticalSquare y u
  releaseGap : ℝ
  opticalGap : ℝ
  positiveGaps : 0 < releaseGap ∧ 0 < opticalGap
  releaseMargin : ∀ i ∈ (E.design (total l)).list,
    ∀ k ∈ tsupport (amplitudeOpen (E.design (total l)) i) ∩ Set.Ioi (0 : ℝ),
    ∀ k' ∉ releaseBand, releaseGap ≤ |k-k'|
  opticalMargin : ∀ k ∈ releaseBand ∪ Aperture.promptBand l,
    ∀ k' ∉ travelBand, opticalGap ≤ |k-k'|
  opticalPhaseMargin : ∀ u, workingAge l u →
    opticalPhaseGap y releaseBand travelBand opticalGap u
  inputBand : ∀ i ∈ (E.design (total l)).list, Function.support (amplitudeOpen (E.design (total l)) i) ∩
    Set.Ioi (0 : ℝ) ⊆ releaseBand
  -- The Fourier comparison uses the whole line. Optical propagation is prescribed
  -- on the interval of the lossless optics.
  fly : ℝ → Iso I.carrier x.H
  promptAt : ℝ → Wave → Fin 5 → Wave
  promptThroughOpening : ∀ u ∈ Horizontal.ages l, ∀ g, promptAt u g = promptWaves y travelBand u g
  arms : Fin 5 → Channel x.H x.H
  multiplicity : Channel x.H I.other
  disjoint : ∀ a b, a ≠ b → commutes (Set.range (arms a).pull) (Set.range (arms b).pull)
  travels : ∀ j g, MemLp g 2 volume → Function.support g ⊆ travelBand →
    (arms 0).pull (unitaryOp (x.F.D (radialMode (c := c) H (M l) j g))) =
      unitaryOp (x.F.D (radialMode (c := c) H (M l) j g))
  horizontal : Horizontal.Lift (Horizontal.ages l) fly (inputWeyl H I)
    (outputWeyl H L y releaseBand travelBand arms) (incidentPackets l E releaseBand)
  inputVacuum : ∀ a ∈ incidentPackets l E releaseBand, ∀ z w,
    ⟪horizontal.seed z, inputWeyl H I a (horizontal.seed w)⟫_ℂ =
      (Real.exp (-(normAmp (mode H a.1 a.2))^2/2) : ℂ) * ⟪z,w⟫_ℂ
  includesVacuum : ∀ v, ∃ z, horizontal.seed z = I.split.pair x.F.o v
  outputVacuum : ∀ (A : Fin 5 → Op x.H) z w,
    ⟪horizontal.anchor z, (List.ofFn fun a => (arms a).pull (A a)).prod (horizontal.anchor w)⟫_ℂ =
      (∏ a, ev x.F.o (A a)) * ⟪z,w⟫_ℂ
  /-- An unoccupied direction in the five-arm passive extension is
  vacuum before inserting the coherent prompt. Test the joint characteristic
  function, also with a nonvacuum incident vector. -/
  passiveVacuum : ∀ u, workingAge l u → ∀ h : Fin 5 → Amp,
    (∀ a, Amplitude (h a)) →
    (∀ j g, spin j ∈ (E.design (total l)).list → positiveBand g → tsupport g ⊆ releaseBand →
      (∑ a, pairAmp (armMode (c := c) H j l
        (flightWaves L y releaseBand travelBand u g) a) (h a)) = 0) →
    ∀ v w, ⟪fly u v, (List.ofFn fun a : Fin 5 =>
      (arms a).pull (unitaryOp (x.F.D (h a)))).prod (fly u w)⟫_ℂ =
      (Real.exp (-(∑ a, normAmp (h a)^2)/2) : ℂ) * ⟪v,w⟫_ℂ
  retainsSpare : ∀ u C v,
    multiplicity.pull C (fly u v) = fly u (I.split.right.pull C v)
  separate : ∀ a A C, Commute ((arms a).pull A) (multiplicity.pull C)

theorem Flight.opticalDomain {H : Harmonics} {L : QG.Canonical.BH.Labelled E l}
    {e : ℝ} {U : FourCurrents x e (centre l)} {I : BandIdentification H L U}
    {s : Schedule} {b : Aperture.Travel E s} {y : Aperture.Optics b l} {R : ℝ}
    (G : Flight H L I y R) (u : ℝ) (hu : workingAge l u) : opticalSquare y u :=
  G.opticalThroughOpening u (Horizontal.working_mem hu)

theorem Flight.promptOn {H : Harmonics} {L : QG.Canonical.BH.Labelled E l}
    {e : ℝ} {U : FourCurrents x e (centre l)} {I : BandIdentification H L U}
    {s : Schedule} {b : Aperture.Travel E s} {y : Aperture.Optics b l} {R : ℝ}
    (G : Flight H L I y R) (u : ℝ) (hu : workingAge l u) (g : Wave) :
    G.promptAt u g = promptWaves y G.travelBand u g :=
  G.promptThroughOpening u (Horizontal.working_mem hu) g

theorem Flight.propagate {H : Harmonics} {L : QG.Canonical.BH.Labelled E l}
    {e : ℝ} {U : FourCurrents x e (centre l)} {I : BandIdentification H L U}
    {s : Schedule} {b : Aperture.Travel E s} {y : Aperture.Optics b l} {R : ℝ}
    (G : Flight H L I y R) (u : ℝ) (hu : workingAge l u) (j : ModeIndex) (g : Wave)
    (v : I.carrier.E) (hj : spin j ∈ (E.design (total l)).list) (hg : positiveBand g)
    (hs : tsupport g ⊆ G.releaseBand) :
    G.fly u (I.split.left.pull (unitaryOp (x.F.D (mode H j g))) v) =
      outputWeyl H L y G.releaseBand G.travelBand G.arms u (j,g) (G.fly u v) :=
  G.horizontal.transport u (Horizontal.working_mem hu) (j,g) ⟨hj,hg,hs⟩ v

/-- Use the same advancing oscillator map on the analysed input and on the
vacuum column, applying the prompt and both optical outputs in each case. -/
def Flight.applyConverted {H : Harmonics} {L : QG.Canonical.BH.Labelled E l}
    {e : ℝ} {U : FourCurrents x e (centre l)} {I : BandIdentification H L U}
    {s : Schedule} {b : Aperture.Travel E s} {y : Aperture.Optics b l} {R : ℝ}
    (G : Flight H L I y R) (g : Wave) (u : ℝ) (v : U.ports.E) : x.H.E :=
  let p := (Real.sqrt (M l*total l*prompt l)) • g
  (List.ofFn fun a : Fin 5 => (G.arms a).pull (unitaryOp (x.F.D
    (armMode (c := c) H monopole l (G.promptAt u p) a)))).prod
      (G.fly u (I.enter v))

def Flight.applyPrompt {H : Harmonics} {L : QG.Canonical.BH.Labelled E l}
    {e : ℝ} {U : FourCurrents x e (centre l)} {I : BandIdentification H L U}
    {s : Schedule} {b : Aperture.Travel E s} {y : Aperture.Optics b l} {R : ℝ}
    (G : Flight H L I y R) (g : Wave) (u : ℝ) (v : x.H.E) : x.H.E :=
  G.applyConverted g u (U.analyse v)

structure Row (H : Harmonics) (L : QG.Canonical.BH.Labelled E l)
    {e : ℝ} (U : FourCurrents x e (centre l)) {s : Schedule} {b : Aperture.Travel E s}
    (y : Aperture.Optics b l) {R : ℝ} (g : Wave) (r : Recoil x R l) where
  band : BandIdentification H L U
  flight : Flight H L band y R
  phase : ℝ → ℂ
  phaseUnit : ∀ u, ‖phase u‖ = 1
  vacuumColumn : ∀ u, r.Φ u = phase u • flight.applyPrompt g u x.o
  modulated : ℝ → Iso x.H x.H
  free : ∀ u v, freePhase x R u (centre l)
    (phase u • flight.applyPrompt g u v) (modulated u v)
  vacuumModulated : ∀ u, modulated u x.o = r.Y u

def Row.conditional {H : Harmonics} {L : QG.Canonical.BH.Labelled E l}
    {e : ℝ} {U : FourCurrents x e (centre l)} {s : Schedule} {b : Aperture.Travel E s}
    {y : Aperture.Optics b l} {R : ℝ} {g : Wave} {r : Recoil x R l}
    (A : Row H L U y g r) (u : ℝ) (v : x.H.E) : x.H.E :=
  A.phase u • A.flight.applyPrompt g u v

/-- The stopped input uses the same oscillator and the same unused
currents as the released row. The enlarged band includes the real prompt
input in the oscillator coordinates, before release and both optical outputs. -/
structure PromptFlight {H : Harmonics} {L : QG.Canonical.BH.Labelled E l}
    {e : ℝ} {U : FourCurrents x e (centre l)} {s : Schedule} {b : Aperture.Travel E s}
    {y : Aperture.Optics b l} {R : ℝ} {g : Wave} {r : Recoil x R l}
    (A : Row H L U y g r) (displacement : Amp) where
  number : SpatialInput.BandNumber x {k | Aperture.chartBand l ‖k‖}
  promptSupport : Amplitude displacement ∧
    ∀ᵐ k ∂volume, ¬ Aperture.chartBand l ‖k‖ → displacement k = 0
  propagate : ℝ → Iso A.band.carrier x.H
  onVacuum : ∀ u v, propagate u (A.band.split.pair x.o v) =
    A.flight.fly u (A.band.split.pair x.o v)
  optics : ∀ u (j : ModeIndex) f, MemLp f 2 volume →
    (∀ᵐ k ∂volume, ¬ Aperture.chartBand l k → f k = 0) → ∀ v,
    propagate u (inputWeyl H A.band (j,f) v) =
      outputWeyl H L y A.flight.releaseBand A.flight.travelBand A.flight.arms u (j,f) (propagate u v)
  retainsUnused : ∀ u C v,
    A.flight.multiplicity.pull C (propagate u v) = propagate u (A.band.split.right.pull C v)
  free : ℝ → Unitary x.H x.H
  physicalFree : ∀ u v, freePhase x R u (centre l) v (free u v)

/-- The actual stopped optical output just before free and centre modulation. -/
def PromptFlight.stoppedBeforeModulation {H : Harmonics} {L : QG.Canonical.BH.Labelled E l}
    {e : ℝ} {U : FourCurrents x e (centre l)} {s : Schedule} {b : Aperture.Travel E s}
    {y : Aperture.Optics b l} {R : ℝ} {g : Wave} {r : Recoil x R l}
    {A : Row H L U y g r} {displacement : Amp} (G : PromptFlight A displacement)
    (toPorts : Unitary x.H U.ports) (u : ℝ) : Op x.H :=
  let incident := A.band.enter.toLinearIsometry.toContinuousLinearMap.comp
    toPorts.toLinearIsometry.toContinuousLinearMap
  let displace := A.band.split.left.pull (unitaryOp (x.F.D displacement))
  let cut := A.band.split.left.pull (G.number.number.P (Set.Iic ((ScalarModel.BH.r l.1)^(17/8:ℝ))))
  let propagated := (G.propagate u).toContinuousLinearMap.comp (cut.comp (displace.comp incident))
  A.phase u • propagated

def PromptFlight.stopped {H : Harmonics} {L : QG.Canonical.BH.Labelled E l}
    {e : ℝ} {U : FourCurrents x e (centre l)} {s : Schedule} {b : Aperture.Travel E s}
    {y : Aperture.Optics b l} {R : ℝ} {g : Wave} {r : Recoil x R l}
    {A : Row H L U y g r} {displacement : Amp} (G : PromptFlight A displacement)
    (toPorts : Unitary x.H U.ports) (u : ℝ) : Op x.H :=
  (G.free u).toLinearIsometry.toContinuousLinearMap.comp (G.stoppedBeforeModulation toPorts u)

def negativeFourier {H : Hilbert} (f : ℝ → H.E) (η : ℝ) : H.E :=
  (Real.sqrt (2 * Real.pi))⁻¹ • ∫ u, cis (-η*u) • f u

/-- The second Fourier variable is dual to the retained window centre. -/
def doubleFourier {H : Hilbert} (g : ℝ → ℝ) (f : ℝ → H.E) (d η : ℝ) : H.E :=
  negativeFourier (fun v => hardTransform g f v d) η

def shiftedWindow {H : Hilbert} (g : ℝ → ℝ) (f : ℝ → H.E) (b d η : ℝ) : H.E :=
  cis (b*d^2/2) • doubleFourier g f d η

/-- Volumes IV and V · Moving frame. Translation by Y acts as f(X−Y). After the travelling
phase exp(−i X·Pₒ), the Fourier variable is P = p−Pₒ. -/
def momentumFourier {H : Hilbert} (f : Space3 → H.E) (p : Space3) : H.E :=
  ((2 * Real.pi) ^ (-3/2 : ℝ)) • ∫ X, cis (-⟪X,p⟫_ℝ) • f X

/-- The centre and age used in the conditional input at observation time t.
The other labels and the signed prompt record stay attached to the column. -/
def atAge (q : Front.Fine) (t u : ℝ) (X : Space3) : Tag :=
  (q.1.1, total q.1, q.1.2.2.1, t-u, X, q.1.2.2.2.2.2)

/-- A fixed coefficient representation preserves the entire vector and
inner products, including the retained multiplicity. -/
structure Coefficients (H : Hilbert) (α : Type) [MeasurableSpace α] (μ : Measure α) where
  read : H.E → α → x.H.E
  square : ∀ v, MemLp (read v) 2 μ
  inner : ∀ v w, (∫ a, ⟪read v a, read w a⟫_ℂ ∂μ) = ⟪v,w⟫_ℂ

def travelEnergy (x : Realized c) (D : Charges x) (R : ℝ) (v : x.H.E) : ℝ :=
  rawMean (D.travelling R) v

/-- The live positive bulk rate is a test of the final premodulation column.
It uses its own travelling energy operator, independently of the Fourier
hard-energy measurement. -/
def PositiveBulk (D : Charges x) {R : ℝ} (L : QG.Canonical.BH.Labelled E l)
    (r : Recoil x R l) : Prop :=
  ∃ U ∈ Set.Ioo ((8+L.law.D)*K l) (last l-8*K l),
    r.Φ (M l*U) ∈ (D.travelling R).operator.domain ∧
      0 < deriv (fun u => travelEnergy x D R (r.Φ u)) (M l*U)

theorem PositiveBulk.not_frozen {D : Charges x} {R : ℝ}
    {L : QG.Canonical.BH.Labelled E l} {r : Recoil x R l} (h : PositiveBulk D L r) :
    ¬ ∀ u, r.Φ u = r.Φ 0 := by
  intro frozen
  obtain ⟨U, _, _, slope⟩ := h
  have fixed : (fun u => travelEnergy x D R (r.Φ u)) =
      fun _ => travelEnergy x D R (r.Φ 0) := funext fun u => congrArg _ (frozen u)
  rw [fixed, deriv_const] at slope
  exact (lt_irrefl 0) slope

variable {w : Field x} {f : Factors x} {J : ℝ}

abbrev JointIndex := Front.Fine × ℝ × ℝ × Space3

abbrev ReleaseIndex := Front.Fine × ℝ × Space3

/-- On compact age and centre sections, first analyse both time
variables, then the centre, all with the negative Fourier sign. -/
def releaseFourier {H : Hilbert} (bump : ℝ → ℝ) (shear : ℝ)
    (f : ReleaseIndex → H.E) (p : JointIndex) : H.E :=
  let scale := K p.1.1
  let window := fun s => (Real.sqrt scale)⁻¹ * bump (s/scale)
  momentumFourier (H := H) (fun X =>
    shiftedWindow (H := H) window (fun u => f (p.1,u,X)) shear p.2.1 p.2.2.1) p.2.2.2

/-- The hard-energy coordinate is the actual scalar hard spectral
projection, and the momentum coordinate is the sum on the complement of
the travelling band. These identities hold on the working chart. The
coefficient representation retains its orthogonal complement as well. -/
structure Placement (B : QG.Canonical.BH.System w f J F) (R : ℝ) where
  labelMeasure : Measure Front.Fine
  source : ℕ → ℝ → ℝ → Coefficients (x := x) x.H (Front.Fine × Space3) (labelMeasure.prod volume)
  residual : Split x.H x.H x.H
  travel : ∀ j, TravelSplit x j residual
  output : Coefficients (x := x) x.H JointIndex (labelMeasure.prod volume)
  reflected : Coefficients (x := x) x.H JointIndex (labelMeasure.prod volume)
  working : Op x.H
  reversal : ∀ v, reflected.read (x.θ.boundary.symmetry.mate (working v)) =ᵐ[labelMeasure.prod volume]
    fun p => x.θ.boundary.symmetry.mate
      (output.read (working v) (p.1,p.2.1,p.2.2.1,-p.2.2.2))
  workingProjection : IsSelfAdjoint working ∧ working*working = working
  hard : ∀ S, MeasurableSet S → Commute working (B.prices.hard.P S) ∧
    ∀ v, output.read (B.prices.hard.P S (working v)) =ᵐ[labelMeasure.prod volume]
      (fun p => if p.2.1 ∈ S then output.read (working v) p else 0)
  momentum : ∀ S : Set Space3, MeasurableSet S → ∃ P : Op x.H,
    (∀ v n, ∀ᵐ k ∂volume, ∀ j, x.F.wave n (P v) k j =
      if (∑ a, if outerBand R (frequency c (k a)) then 0 else c.length • k a) ∈ S then
        x.F.wave n v k j else 0) ∧
    Commute working P ∧
    ∀ v, output.read (P (working v)) =ᵐ[labelMeasure.prod volume]
      (fun p => if p.2.2.2 ∈ S then output.read (working v) p else 0)
  /-- The ordinary travelling algebra on the assigned output is the
  right factor after the row's spatial and temporal modulation. Test the
  whole compression so working cuts may remove parts of a displaced wave. -/
  ordinaryTravel : ∀ g, Amplitude g →
    (∀ᵐ k ∂volume, ¬ outerBand R (frequency c k) → g k = 0) →
    ∀ v w, ⟪working v, x.F.D g (working w)⟫_ℂ =
      ∫ p, ⟪output.read (working v) p,
        residual.right.pull (unitaryOp (x.F.D g)) (output.read (working w) p)⟫_ℂ
          ∂labelMeasure.prod volume
  ordinaryTravelReflected : ∀ g, Amplitude g →
    (∀ᵐ k ∂volume, ¬ outerBand R (frequency c k) → g k = 0) →
    ∀ v w, let mate := x.θ.boundary.symmetry.mate
    ⟪mate (working v), x.F.D g (mate (working w))⟫_ℂ =
      ∫ p, ⟪reflected.read (mate (working v)) p,
        residual.right.pull (unitaryOp (x.F.D g)) (reflected.read (mate (working w)) p)⟫_ℂ
          ∂labelMeasure.prod volume
  shear : ℝ
  shearPositive : 0 < shear

/-- The momentum restriction on the completed source is taken in the
centre variable alone. The other labels and the entire age line stay in
the source carrier. -/
def completedMomentum (μ : Measure Front.Fine) (j : ℕ)
    (v : Lp x.H.E 2 (μ.prod (volume : Measure (ℝ × Space3)))) : Prop :=
  let ν := μ.prod (volume : Measure (ℝ × Space3))
  ∃ h : ReleaseIndex → x.H.E, MemLp h 2 ν ∧
    (∀ᵐ a : ReleaseIndex ∂ν, h a ≠ 0 → a.1.1.1 = j ∧ ‖a.2.2‖ ≤ (r j)/50) ∧
    Tendsto (fun n : ℕ => eLpNorm ((fun a : ReleaseIndex =>
      momentumFourier (H := x.H) (fun X => if ‖X‖ ≤ n then v (a.1,a.2.1,X) else 0) a.2.2) - h)
        2 ν) atTop (𝓝 0)

/-- The completed positive source is onto the whole admitted direct
integral. Its orthogonal unused patch and the conjugate identification
use the original clock entry projections. -/
structure CompletedInput (B : QG.Canonical.BH.System w f J F) (j : ℕ)
    (P : Placement B (r j)) (S : SpatialInput.Residual x) (K : ClockEntry.Reversal B.clock j) where
  coefficient : (B.clock.H j).E →L[ℂ]
    Lp x.H.E 2 (P.labelMeasure.prod (volume : Measure (ℝ × Space3)))
  norm : ∀ v, ‖coefficient v‖ = ‖(ClockEntry.originalJoined B.clock j + K.positiveJoined) v‖
  full : Set.range coefficient = {v | completedMomentum P.labelMeasure j v}
  line : ∀ v, ∃ y, BH.LineFibre B.clock j v y
  original : ∀ v y, BH.LineFibre B.clock j (ClockEntry.originalJoined B.clock j v) y →
    coefficient (ClockEntry.originalJoined B.clock j v) =ᵐ[P.labelMeasure.prod volume]
      fun p : ReleaseIndex =>
        let l := p.1.1
        if l.1 = j then
          let z := BH.analysed B.clock B.Y.Z j (total l) l.2.2.1 y p.2.1
          S.full j (total l) l.2.2.1 z (p.1,p.2.2)
        else 0
  added : x.H.E →L[ℂ] Lp x.H.E 2 (P.labelMeasure.prod (volume : Measure Space3))
  addedNorm : ∀ v, ‖added v‖ = ‖K.positive v‖
  addedLine : ∀ v y, BH.LineFibre B.clock j (K.positiveJoined v) y →
    coefficient (K.positiveJoined v) =ᵐ[P.labelMeasure.prod volume]
      fun p : ReleaseIndex =>
        let u := p.2.1
        let speed := clockSpeed B.clock.s j
        let unwound := forward 1 (-u) (r j) • y (speed*u)
        Real.sqrt speed • added unwound (p.1,p.2.2)
  unused : Hilbert
  store : Between (B.clock.H j) unused
  unusedNorm : ∀ v, ‖store v‖ = ‖K.negativeJoined v‖
  unusedFull : Function.Surjective store

def CompletedInput.positive {B : QG.Canonical.BH.System w f J F} {j : ℕ}
    {P : Placement B (r j)} {S : SpatialInput.Residual x} {K : ClockEntry.Reversal B.clock j}
    (C : CompletedInput B j P S K) (side : Bool) (v : (B.clock.H j).E) :=
  C.coefficient (if side then v else ClockEntry.blockMate B.clock j v)


def workingFrequencies (j : ℕ) (d η : ℝ) : Prop :=
  d ∈ Set.Ioo (r j/4) (3*r j) ∧ η ∈ Set.Ioo (r j/5) (21*r j/10) ∧
    |d-η| ≤ (r j)^(-1/4:ℝ)

/-- Whole-row suppliers, with the same optics, input factors and response
throughout. The successful launch column is constructed from the analysed
vector, and tested in the stopped physical coordinates after both frequency
variables and the recoil transform. -/
structure OnSystem (B : QG.Canonical.BH.System w f J F) (e : ℝ)
    (input : ∀ X, FourCurrents x e X) (vac : Op x.H)
    (promptShape : Tag → Front.Readout → Wave)
    (rows : ∀ R > 0, ∀ l, QG.Canonical.BH.valid B.clock.s l → Front.Readout → Recoil x R l)
    (sample : Bool → ℝ → Measure Front.Fine) where
  optical : ∀ l, QG.Canonical.BH.valid B.clock.s l → Aperture.Optics B.travel l
  lossless : ∀ l h, Aperture.lossless (optical l h)
  promptSquare : ∀ l, QG.Canonical.BH.valid B.clock.s l → ∀ z,
    MemLp (promptShape l z) 2 volume
  promptBand : ∀ l, QG.Canonical.BH.valid B.clock.s l → ∀ z,
    tsupport (promptShape l z) ⊆ Aperture.promptBand l
  row : ∀ R hR l hl z,
    Row B.H (B.wave.value l hl) (input (centre l)) (optical l hl) (promptShape l z) (rows R hR l hl z)
  dateIndependent : ∀ R hR q t t' u X (h : QG.Canonical.BH.valid B.clock.s (atAge q t u X)),
    let a := row R hR (atAge q t u X) h q.2.2
    let b := row R hR (atAge q t' u X) h q.2.2
    a.modulated = b.modulated ∧
      (rows R hR (atAge q t u X) h q.2.2).Φ = (rows R hR (atAge q t' u X) h q.2.2).Φ ∧
      a.conditional = b.conditional
  physicalBand : ∀ᶠ R in atTop, ∀ hR l hl z, active R l.1 →
    (row R hR l hl z).flight.travelBand ⊆ {k | outerBand R (k/M l)}
  bandGapCost : ∀ ε > (0:ℝ), ∀ᶠ R in atTop, ∀ hR l hl z, active R l.1 →
    let G := (row R hR l hl z).flight
    G.releaseGap⁻¹ ≤ R^ε ∧ G.opticalGap⁻¹ ≤ R^ε
  bump : ℝ → ℝ
  evenBump : Function.Even bump
  commonWindow : ∀ R hR l hl z u,
    (rows R hR l hl z).g u = (Real.sqrt (K l))⁻¹ * bump (u/K l)
  spatial : SpatialInput.Residual x
  incident : SpatialInput.Incident input
  frozen : SpatialInput.OldLabel → Iso incident.H x.H
  frozenAt : ∀ R hR q t u X (hl : QG.Canonical.BH.valid B.clock.s (atAge q t u X))
      (v : (input X).ports.E),
    let l := atAge q t u X
    let a := row R hR l hl q.2.2
    let age := ScalarModel.BH.IdleLaw.opens (ScalarModel.BH.IdleLaw.key l)
    a.phase age • a.flight.applyConverted (promptShape l q.2.2) age v =
      frozen (SpatialInput.oldLabel q) (incident.identify X v)
  placement : ∀ R, Placement B R
  residualCoordinates : ∀ R, (placement R).residual = spatial.split
  sourceCoordinates : ∀ R j d z v, ((placement R).source j d z).read v = spatial.read j d z v
  sourceTranslation : ∀ R j d z v Y, ⟪x.o,v⟫_ℂ = 0 →
    spatial.read j d z (SpatialInput.translate x Y v) =ᵐ[(placement R).labelMeasure.prod volume]
      (fun p : Front.Fine × Space3 => spatial.read j d z v (p.1,p.2-Y))
  fullTranslation : ∀ R j d z v Y, ⟪x.o,v⟫_ℂ = 0 →
    spatial.full j d z (SpatialInput.translate x Y v) =ᵐ[(placement R).labelMeasure.prod volume]
      (fun p : Front.Fine × Space3 => spatial.full j d z v (p.1,p.2-Y))
  vacuumCorner : ∀ R j d z v, ∀ᵐ p : Front.Fine × Space3 ∂(placement R).labelMeasure.prod volume,
    p.1.1.2.2.2.2.2.1 = true →
    spatial.split.right.pull (QG.ScalarModel.outer x.o x.o) (spatial.full j d z v p) =
      spatial.split.pair (spatial.read j d z (vac v) p) x.o
  incidentWeyl : ∀ R j d z g, Amplitude g →
    (∀ᵐ k ∂volume, frequency c k ∉ Set.Ioo e (2*e) → g k = 0) → ∀ v,
    ∀ᵐ p : Front.Fine × Space3 ∂(placement R).labelMeasure.prod volume,
      p.1.1.2.2.2.2.2.1 = true →
      spatial.full j d z (x.F.D g v) p =
        spatial.split.right.pull (incident.weyl p.2 g) (spatial.full j d z v p)
  completed : ∀ j (hj : B.clock.s.floor ≤ j),
    CompletedInput B j (placement (r j)) spatial (B.clockEntry.reversal j hj)
  opticalSplit : ∀ R hR l hl z,
    let G := (row R hR l hl z).flight
    ((placement R).travel l.1).respects R G.arms G.multiplicity
  outputModulation : ∀ R hR l hl z u,
    let A := row R hR l hl z
    ∃ U : Unitary x.H x.H, (∀ v, freePhase x R u (centre l) v (U v)) ∧
      ((placement R).travel l.1).modulates U (A.conditional u) (A.modulated u)
  releasedField : ∀ R > (0:ℝ), ℝ → Bool → PortFamily.IsometryField ReleaseIndex x.H x.H
  releasedOn : ∀ R hR t q u X (hl : QG.Canonical.BH.valid B.clock.s (atAge q t u X)) a v,
    let l := atAge q t u X
    let split := (placement R).residual
    (releasedField R hR t true).fibre (q,u,X) (split.pair a v) =
      ((placement R).travel l.1).regroup (split.pair a ((row R hR l hl q.2.2).modulated u (incident.raw X v)))
  releasedMate : ∀ R hR t q u X v,
    let mate := x.θ.boundary.symmetry.mate
    (releasedField R hR t false).fibre (q,u,X) (mate v) =
      mate ((releasedField R hR t true).fibre (q,u,X) v)
  fourier : ∀ R, Bool → (Lp x.H.E 2 ((placement R).labelMeasure.prod volume :
      Measure ReleaseIndex)) →ₗᵢ[ℂ]
    (Lp x.H.E 2 ((placement R).labelMeasure.prod volume : Measure JointIndex))
  fourierCompact : ∀ R (g : ReleaseIndex → x.H.E)
    (hg : MemLp g 2 ((placement R).labelMeasure.prod volume)) (N : ℕ),
    (∀ q u X, (N:ℝ) < |u| ∨ (N:ℝ) < ‖X‖ → g (q,u,X) = 0) →
    fourier R true (hg.toLp g) =ᵐ[(placement R).labelMeasure.prod volume]
      releaseFourier bump (placement R).shear g
  fourierMate : ∀ R (v w : Lp x.H.E 2 ((placement R).labelMeasure.prod volume :
      Measure ReleaseIndex)),
    (v =ᵐ[(placement R).labelMeasure.prod volume] fun a => x.θ.boundary.symmetry.mate (w a)) →
    fourier R false v =ᵐ[(placement R).labelMeasure.prod volume] fun a =>
      x.θ.boundary.symmetry.mate ((fourier R true w) (a.1,a.2.1,a.2.2.1,-a.2.2.2))
  line : ℝ → ℝ → x.H.E → ℕ → ℝ → x.H.E
  lineFibre : ∀ R t v j, BH.LineFibre B.clock j (BH.blockVector B.clock j v) (line R t v j)
  bulk : ∀ i, ∀ᶠ R in atTop, ∀ hR : 0 < R,
    0 < sample i R {q | active R q.1.1 ∧ QG.Canonical.BH.valid B.clock.s q.1 ∧ selected q.1 ∧ q.2.1 = true} ∧
    ∀ᵐ q ∂sample i R, ∀ hl : QG.Canonical.BH.valid B.clock.s q.1,
        active R q.1.1 → selected q.1 → q.2.1 = true →
        PositiveBulk B.prices (B.wave.value q.1 hl) (rows R hR q.1 hl q.2.2)
  bulkRates : ∀ i (j : ℕ) (q : ℝ), 0 < q → ∀ᶠ R in atTop, ∀ hR : 0 < R,
    ∀ᵐ a ∂sample i R, ∀ hl : QG.Canonical.BH.valid B.clock.s a.1,
      selected a.1 → a.2.1 = true → active R a.1.1 →
      let l := a.1
      let L := B.wave.value l hl
      let Φ := (rows R hR l hl a.2.2).Φ
      let E := fun u => travelEnergy x B.prices R (Φ u)
      ∀ U ∈ Set.Icc ((8+L.law.D)*K l) (last l-8*K l),
        let u := M l * U
        Φ u ∈ (B.prices.travelling R).operator.domain ∧ ContDiffAt ℝ j E u ∧
        |iteratedDeriv j (fun s => E s + L.h.m s - total l) u| ≤ R^(-q)

/-- The frozen column is in the converted coordinates, before temporal
and spatial free modulation. -/
theorem OnSystem.frozenVacuum {B : QG.Canonical.BH.System w f J F} {e : ℝ}
    {input : ∀ X, FourCurrents x e X} {vac : Op x.H} {promptShape : Tag → Front.Readout → Wave}
    {rows : ∀ R > 0, ∀ l, QG.Canonical.BH.valid B.clock.s l → Front.Readout → Recoil x R l}
    {sample : Bool → ℝ → Measure Front.Fine}
    (A : OnSystem B e input vac promptShape rows sample) (R : ℝ) (hR : 0 < R)
    (q : Front.Fine) (t u : ℝ) (X : Space3) (hl : QG.Canonical.BH.valid B.clock.s (atAge q t u X)) :
    let l := atAge q t u X
    (A.row R hR l hl q.2.2).conditional (ScalarModel.BH.IdleLaw.opens (ScalarModel.BH.IdleLaw.key l)) x.o =
      A.frozen (SpatialInput.oldLabel q) A.incident.vacuum := by
  have h := A.frozenAt R hR q t u X hl ((input X).analyse x.o)
  rw [A.incident.keepsVacuum] at h
  exact h

theorem OnSystem.referenceRow {B : QG.Canonical.BH.System w f J F} {e : ℝ}
    {input : ∀ X, FourCurrents x e X} {vac : Op x.H} {promptShape : Tag → Front.Readout → Wave}
    {rows : ∀ R > 0, ∀ l, QG.Canonical.BH.valid B.clock.s l → Front.Readout → Recoil x R l}
    {sample : Bool → ℝ → Measure Front.Fine}
    (A : OnSystem B e input vac promptShape rows sample) (R : ℝ) (hR : 0 < R)
    (q : Front.Fine) (t ref u : ℝ) (X : Space3)
    (h : QG.Canonical.BH.valid B.clock.s (atAge q t u X)) :
    let a := A.row R hR (atAge q t u X) h q.2.2
    let b := A.row R hR (atAge q ref 0 X) h q.2.2
    a.modulated = b.modulated ∧ a.conditional = b.conditional := by
  let rowAt := fun offset : ℝ => A.row R hR
    (q.1.1, total q.1, q.1.2.2.1, offset, X, q.1.2.2.2.2.2) h q.2.2
  obtain ⟨hm, _, hp⟩ := A.dateIndependent R hR q t (ref+u) u X h
  change _ = (rowAt (ref+u-u)).modulated at hm
  change _ = (rowAt (ref+u-u)).conditional at hp
  change _ = (rowAt (ref-0)).modulated ∧ _ = (rowAt (ref-0)).conditional
  have offset : ref+u-u = ref-0 := by ring
  rw [offset] at hm hp
  exact ⟨hm,hp⟩

/-- Act on the full released direct integral and then analyse its window
and centre. No vector-dependent response or fibre choice enters this map. -/
def OnSystem.whole {B : QG.Canonical.BH.System w f J F} {e : ℝ}
    {input : ∀ X, FourCurrents x e X} {vac : Op x.H} {promptShape : Tag → Front.Readout → Wave}
    {rows : ∀ R > 0, ∀ l, QG.Canonical.BH.valid B.clock.s l → Front.Readout → Recoil x R l}
    {sample : Bool → ℝ → Measure Front.Fine}
    (A : OnSystem B e input vac promptShape rows sample) (R : ℝ) (hR : 0 < R) (t : ℝ)
    (positive : Bool) :
    (Lp x.H.E 2 ((A.placement R).labelMeasure.prod volume : Measure ReleaseIndex)) →ₗᵢ[ℂ]
      (Lp x.H.E 2 ((A.placement R).labelMeasure.prod volume : Measure JointIndex)) :=
  (A.fourier R positive).comp ((A.releasedField R hR t positive).lift _)

theorem OnSystem.whole_mate {B : QG.Canonical.BH.System w f J F} {e : ℝ}
    {input : ∀ X, FourCurrents x e X} {vac : Op x.H} {promptShape : Tag → Front.Readout → Wave}
    {rows : ∀ R > 0, ∀ l, QG.Canonical.BH.valid B.clock.s l → Front.Readout → Recoil x R l}
    {sample : Bool → ℝ → Measure Front.Fine}
    (A : OnSystem B e input vac promptShape rows sample) (R : ℝ) (hR : 0 < R) (t : ℝ)
    (v w : Lp x.H.E 2 ((A.placement R).labelMeasure.prod volume : Measure ReleaseIndex))
    (paired : v =ᵐ[(A.placement R).labelMeasure.prod volume] fun a =>
      x.θ.boundary.symmetry.mate (w a)) :
    A.whole R hR t false v =ᵐ[(A.placement R).labelMeasure.prod volume] fun a =>
      x.θ.boundary.symmetry.mate ((A.whole R hR t true w) (a.1,a.2.1,a.2.2.1,-a.2.2.2)) := by
  unfold OnSystem.whole
  apply A.fourierMate
  filter_upwards [(A.releasedField R hR t false).coe_lift v,
    (A.releasedField R hR t true).coe_lift w, paired] with a hv hw h
  change ((A.releasedField R hR t false).lift _ v) a =
    x.θ.boundary.symmetry.mate (((A.releasedField R hR t true).lift _ w) a)
  rw [hv, hw, h]
  exact A.releasedMate R hR t a.1 a.2.1 a.2.2 (w a)

def OnSystem.transfers {B : QG.Canonical.BH.System w f J F} {e : ℝ}
    {input : ∀ X, FourCurrents x e X} {vac : Op x.H} {promptShape : Tag → Front.Readout → Wave}
    {rows : ∀ R > 0, ∀ l, QG.Canonical.BH.valid B.clock.s l → Front.Readout → Recoil x R l}
    {sample : Bool → ℝ → Measure Front.Fine}
    (A : OnSystem B e input vac promptShape rows sample) (R : ℝ) (hR : 0 < R) (t : ℝ)
    (v : x.H.E) (m : ℕ) : Prop :=
    let P := A.placement R
    let stopped := f.stopped.symm v
    let p := P.output.read (P.working stopped)
    let pre := fun (N : ℕ) (a : ReleaseIndex) =>
      let q := a.1
      let u := a.2.1
      let X := a.2.2
      let l := atAge q t u X
      if QG.Canonical.BH.valid B.clock.s l ∧
          3*Δ B.clock.s l.1 < clockSpeed B.clock.s l.1*u ∧
          selected l ∧ q.2.1 = true ∧ |u| ≤ N ∧ ‖X‖ ≤ N then
        let entered := BH.analysed B.clock B.Y.Z l.1 (total l) l.2.2.1 (A.line R t v l.1) u
        (A.releasedField R hR t true).fibre a
          (P.residual.pair (A.spatial.read l.1 (total l) l.2.2.1 (vac entered) (q, X)) x.o)
      else 0
    let truncated := fun N => releaseFourier A.bump P.shear (pre N)
    let good := {a : JointIndex | selected a.1.1 ∧ a.1.2.1 = true ∧
      workingFrequencies a.1.1.1 a.2.1 a.2.2.1}
    let μ := P.labelMeasure.prod (volume : Measure (ℝ × ℝ × Space3))
    -- L² Fourier limit of compact age and centre truncations. No pointwise
    -- Fourier integral of an arbitrary untruncated L² section is assumed.
    ∃ target : JointIndex → x.H.E, MemLp target 2 μ ∧
    (∀ N, MemLp (truncated N) 2 μ ∧
      MemLp (pre N) 2 (P.labelMeasure.prod volume)) ∧
    Tendsto (fun N => eLpNorm (truncated N - target) 2 μ) atTop (𝓝 0) ∧
    (∫⁻ a in good, ENNReal.ofReal (‖p a-target a‖^2) ∂μ) +
      (∫⁻ a in goodᶜ, ENNReal.ofReal (‖p a‖^2) ∂μ) +
      (∫⁻ a in goodᶜ, ENNReal.ofReal (‖target a‖^2) ∂μ) +
      ENNReal.ofReal (‖stopped-P.working stopped‖^2) ≤ ENNReal.ofReal ((R^m)⁻¹)

def OnSystem.calibrated {B : QG.Canonical.BH.System w f J F} {e : ℝ}
    {input : ∀ X, FourCurrents x e X} {vac : Op x.H} {promptShape : Tag → Front.Readout → Wave}
    {rows : ∀ R > 0, ∀ l, QG.Canonical.BH.valid B.clock.s l → Front.Readout → Recoil x R l}
    {sample : Bool → ℝ → Measure Front.Fine}
    (A : OnSystem B e input vac promptShape rows sample) (hardRadius : ℝ) : Prop :=
  ∀ R > 0, (A.placement R).shear = hardRadius

end QG.Canonical.ReleasedColumn
