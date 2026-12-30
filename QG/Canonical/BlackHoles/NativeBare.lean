import QG.Canonical.BlackHoles.Exterior
import QG.Canonical.Native
import QG.Witness.Apparatus
import QG.Recognition.Operators

/-! Fixed-design count removal on the bare pulse and its blank, followed by spectral
exhaustion on their actual domains. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Canonical.NativeBare
open ScalarModel ScalarModel.BH ScalarModel.Null Recognition

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F)

def vacuum (i : Native.Index x) : x.H.E :=
  x.Q.embed i.site (x.Q.cutoff.law i.site i.level.level).dyn.S.vacuum

def blank (t : ℝ) (i : Native.Index x) : x.H.E :=
  i.wait (c.length * t) (vacuum i)

def actual (pulse : Bool) (R t : ℝ) (i : Native.Index x) : x.H.E :=
  i.wait (c.length * t) (BH.load (B.pair.ref pulse) w R 8 (vacuum i))

/-- The two thresholds may depend on the fixed design and accuracy. -/
def CountLimit {E : Type*} [PseudoMetricSpace E] (u : Native.Index x → E) (v : E) : Prop :=
  ∀ ε > (0 : ℝ), Native.EventuallyBoth fun i => dist (u i) v < ε

theorem CountLimit.map {E K : Type*} [PseudoMetricSpace E] [PseudoMetricSpace K]
    {u : Native.Index x → E} {v : E} (h : CountLimit u v) {A : E → K}
    (hA : ContinuousAt A v) : CountLimit (fun i => A (u i)) (A v) := by
  intro ε hε bg bs
  obtain ⟨δ, hδ, near⟩ := Metric.continuousAt_iff.mp hA ε hε
  obtain ⟨Ng, Ns, fits⟩ := h δ hδ bg bs
  exact ⟨Ng, Ns, fun i hg hs => near (fits i hg hs)⟩

structure OnSystem : Prop where
  launches : ∀ (pulse : Bool) (R : ℝ), 0 < R → ∀ t : ℝ, CountLimit
    (fun i => (actual B pulse R t i, blank t i))
    (BH.actual B.pair w pulse R t, elapsed x t x.o)

def initialInput (pulse loaded : Bool) (R : ℝ) : x.H.E :=
  if loaded then BH.pulse B.pair w pulse R else x.o

def column (pulse loaded : Bool) (R t : ℝ) (i : Native.Index x) : x.H.E :=
  if loaded then actual B pulse R t i else blank t i

theorem OnSystem.column {B : QG.Canonical.BH.System w f J F} (h : OnSystem B)
    (pulse loaded : Bool) (R t : ℝ) (hR : 0 < R) :
    CountLimit (NativeBare.column B pulse loaded R t)
      (elapsed x t (initialInput B pulse loaded R)) := by
  cases loaded
  · change CountLimit (fun i => blank t i) (elapsed x t x.o)
    exact (h.launches pulse R hR t).map continuous_snd.continuousAt
  · change CountLimit (fun i => actual B pulse R t i) (BH.actual B.pair w pulse R t)
    exact (h.launches pulse R hR t).map continuous_fst.continuousAt

def square (e : ℝ) : ℂ := ↑(e ^ 2)
def linear (e : ℝ) : ℂ := ↑e

def squareCeiling (w : Field x) (o : Bool) (a : Amp) (n : ℕ) (v : x.H.E) : x.H.E :=
  (detector w o a).bounded (cut square n) (conversionOp x o v)

def countCeiling (w : Field x) (o : Bool) (a : Amp) (n : ℕ) (v : x.H.E) : x.H.E :=
  (conversionOp x o).symm ((4 : ℝ)⁻¹ •
    (squareCeiling w o a n v + squareCeiling w o (Complex.I • a) n v -
      (2 * normAmp a ^ 2) • conversionOp x o v))

private theorem continuous_squareCeiling (o : Bool) (a : Amp) (n : ℕ) :
    Continuous (squareCeiling w o a n) :=
  ((detector w o a).bounded (cut square n)).continuous.comp (conversionOp x o).continuous

theorem OnSystem.squares {B : QG.Canonical.BH.System w f J F} (h : OnSystem B)
    (pulse loaded o : Bool) (R t : ℝ) (hR : 0 < R) (a : Amp) (n : ℕ) :
    let read := fun v => (squareCeiling w o a n v, squareCeiling w o (Complex.I • a) n v)
    CountLimit (fun i => read (NativeBare.column B pulse loaded R t i))
      (read (elapsed x t (initialInput B pulse loaded R))) := by
  dsimp only
  exact (h.column pulse loaded R t hR).map
    (((continuous_squareCeiling o a n).prodMk
      (continuous_squareCeiling o (Complex.I • a) n)).continuousAt)

theorem square_exhaustion (o : Bool) (a : Amp) {v y : x.H.E}
    (hy : Graph ((detector w o a).mult square) (conversionOp x o v) y) :
    Tendsto (fun n => squareCeiling w o a n v) atTop (𝓝 y) :=
  (graphCuts _ (Complex.continuous_ofReal.comp (continuous_id.pow 2)).measurable _ _).mp hy

/-- Retain the same per-mode vector and interval integral from the actual raw
observation. Count removal at fixed ceiling and subsequent exhaustion hold
pointwise at each position of that instrument. -/
theorem OnSystem.raw {B : QG.Canonical.BH.System w f J F} (h : OnSystem B)
    (pulse loaded o : Bool) {R : ℝ} (hR : 0 < R) (A : Cover R) (t d₁ d₂ : ℝ)
    {y : x.H.E} (hy : ScalarModel.BH.raw B.H A w o t d₁ d₂ (initialInput B pulse loaded R) y) :
    ∃ z : ModeIndex → ℝ → x.H.E,
      (∀ j ∈ A.indices, IntervalIntegrable (z j) volume d₂ d₁ ∧
        ∀ u ∈ Set.uIcc d₂ d₁,
          let a := dilate (length c R) (coverAxis B.H A j u)
          let v := elapsed x t (initialInput B pulse loaded R)
          ScalarModel.BH.count w o a v (z j u) ∧
          (∀ n, CountLimit (fun i => countCeiling w o a n
            (NativeBare.column B pulse loaded R t i)) (countCeiling w o a n v)) ∧
          Tendsto (fun n => countCeiling w o a n v) atTop (𝓝 (z j u))) ∧
      elapsed x t y = R⁻¹ • (∑ j ∈ A.indices, ∫ u in d₂..d₁, z j u) := by
  obtain ⟨z, modes, integral⟩ := hy
  refine ⟨z, fun j hj => ⟨(modes j hj).1, fun u hu => ?_⟩, integral⟩
  dsimp only
  generalize ha : dilate (length c R) (coverAxis B.H A j u) = a
  have hc := (modes j hj).2 u hu
  rw [ha] at hc
  refine ⟨hc, fun n => ?_, ?_⟩
  · apply (h.column pulse loaded R t hR).map
    have hs (b : Amp) : Continuous (squareCeiling w o b n) := continuous_squareCeiling o b n
    exact ((conversionOp x o).symm.continuous.comp (continuous_const.smul
      (((hs a).add (hs (Complex.I • a))).sub (continuous_const.smul
        (conversionOp x o).continuous)))).continuousAt
  · obtain ⟨q, p, hq, hp, hsum⟩ := hc
    have hsumCuts := (square_exhaustion o a hq).add (square_exhaustion o (Complex.I • a) hp)
    have ht := hsumCuts.sub_const
      ((2 * normAmp a ^ 2) • conversionOp x o (elapsed x t (initialInput B pulse loaded R)))
    simpa only [countCeiling, Function.comp_def, ← hsum, LinearIsometryEquiv.symm_apply_apply] using
      ((conversionOp x o).symm.continuous.tendsto _).comp (ht.const_smul ((4 : ℝ)⁻¹))

def chargeCeiling (A : Spectrum x.H) (n : ℕ) (v : x.H.E) : x.H.E :=
  A.bounded (cut linear n) (ordinary x v)

private theorem continuous_chargeCeiling (A : Spectrum x.H) (n : ℕ) :
    Continuous (chargeCeiling A n) :=
  (A.bounded (cut linear n)).continuous.comp x.J.symm.continuous

theorem OnSystem.charge {B : QG.Canonical.BH.System w f J F} (h : OnSystem B)
    (pulse loaded : Bool) (R t : ℝ) (hR : 0 < R) (A : Spectrum x.H) {y : x.H.E}
    (hy : applied A t (initialInput B pulse loaded R) y) :
    (∀ n, CountLimit (fun i => chargeCeiling A n (NativeBare.column B pulse loaded R t i))
      (chargeCeiling A n (elapsed x t (initialInput B pulse loaded R)))) ∧
    Tendsto (fun n => chargeCeiling A n (elapsed x t (initialInput B pulse loaded R))) atTop
      (𝓝 (ordinary x (elapsed x t y))) := by
  exact ⟨fun n => (h.column pulse loaded R t hR).map (continuous_chargeCeiling A n).continuousAt,
    (graphCuts A Complex.continuous_ofReal.measurable _ _).mp hy⟩

/-- Compare the two applied charges at one fixed date on the same count rectangle. -/
theorem OnSystem.charges {B : QG.Canonical.BH.System w f J F} (h : OnSystem B)
    (pulse loaded : Bool) (R t : ℝ) (hR : 0 < R) {y z : x.H.E}
    (hy : applied B.prices.hard t (initialInput B pulse loaded R) y)
    (hz : applied (B.prices.travelling R) t (initialInput B pulse loaded R) z) :
    let read := fun n v => (chargeCeiling B.prices.hard n v, chargeCeiling (B.prices.travelling R) n v)
    let v := elapsed x t (initialInput B pulse loaded R)
    (∀ n, CountLimit (fun i => read n (NativeBare.column B pulse loaded R t i)) (read n v)) ∧
    Tendsto (fun n => read n v) atTop (𝓝 (ordinary x (elapsed x t y), ordinary x (elapsed x t z))) := by
  dsimp only
  refine ⟨fun n => ?_, ?_⟩
  · exact (h.column pulse loaded R t hR).map
      (((continuous_chargeCeiling B.prices.hard n).prodMk
        (continuous_chargeCeiling (B.prices.travelling R) n)).continuousAt)
  · exact (h.charge pulse loaded R t hR _ hy).2.prodMk_nhds
      (h.charge pulse loaded R t hR _ hz).2

theorem OnSystem.tags {B : QG.Canonical.BH.System w f J F} (h : OnSystem B)
    (pulse : Bool) :
    ∀ᶠ R in atTop, ∀ D : Set Tag, MeasurableSet D →
      CountLimit (fun i => (B.Y.μ (BH.startTime B R) (actual B pulse R (BH.startTime B R) i)).real D)
        ((BH.labels B pulse R).real D) := by
  obtain ⟨K, H, split, z, P, flag, U, _, _, _, _, _, law, _⟩ := B.receiver pulse
  filter_upwards [law, eventually_gt_atTop (0 : ℝ)] with R hR hpos D hD
  have hc : Continuous fun v => ‖P.P D (flag (U R 1 (split.pair v z)))‖ ^ 2 :=
    ((P.P D).continuous.comp (flag.continuous.comp
      ((U R 1).continuous.comp (QG.Witness.pairWith split z).continuous))).norm.pow 2
  change CountLimit (fun i => (B.Y.μ _ _).real D) ((B.Y.μ _ _).real D)
  simp only [BH.startTime, hR, P.mass _ _ hD]
  exact ((h.launches pulse R hpos (BH.startTime B R)).map continuous_fst.continuousAt).map
    hc.continuousAt

end QG.Canonical.NativeBare
