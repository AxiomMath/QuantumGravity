import QG.ScalarModel.Histories

/-! Theorem 3(i),(ii),(iv). Uniform ordered tests and the quadratic response forms. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

variable {c : Constants} {x : Realized c} (w : Field x) (e : Background x)

def macroscopic (L : ℝ) (h : History) (f : Amp) :=
  returned w L h (responseProbe L f)

def Zmean (L : ℝ) (h : History) (f : Amp) :=
  rawMean (w.Φ (responseProbe L f)) (run w L h x.o)

def fluctuation (L : ℝ) (a : History × Amp) : Op x.H :=
  cis (-L * Zmean w L a.1 a.2) • returned w L a.1 (dilate L a.2)

def centered (L : ℝ) (a : History × Amp) : List (PartialOp x.H) :=
  let P := run w L a.1
  let A := w.Φ (responseProbe L a.2)
  [everywhere (unitaryOp P.symm), A.mult (fun z => ↑(L * (z - Zmean w L a.1 a.2))),
    everywhere (unitaryOp P)]

def orderedPhase : List Amp → ℝ
  | [] => 0
  | f :: rest => (pairAmp f rest.sum).im + orderedPhase rest

def gaussianWord (s : List Amp) :=
  Complex.exp (-Complex.I * orderedPhase s - (normAmp s.sum ^ 2 / 2 : ℝ))

def Moves (L ε : ℝ) (d : History) (f : Amp) : Prop :=
  ∀ h, Mark d h →
    let v := run w L h x.o
    let y := follow e h
    rms (w.Φ (responseProbe L f)) v (ell c f y) ε ∧
    chargeRms x v (L • (e.E y, flux y)) (L * ε) ∧ rms x.F.energy v (L * normAmp y ^ 2) (L * ε)

def WordsAt (S : History → Tangent) (L ε : ℝ) (s : List (History × Amp)) : Prop :=
  let g := s.map fun a => (S a.1).inverse a.2
  let phase := (s.map fun a => cis (ell c a.2 (follow e a.1))).prod
  ‖(s.map (fun a => macroscopic w L a.1 a.2)).prod x.o - phase • x.o‖ < ε ∧
  ‖ev x.o (s.map (fluctuation w L)).prod - gaussianWord g‖ < ε ∧
  ∃ u v, QG.Targets.Evaluates (s.flatMap (centered w L)) x.o u ∧
    QG.Targets.Evaluates (g.map fun f => (w.freeΦ f).operator) x.o v ∧
    ‖⟪x.o, u⟫_ℂ - ⟪x.o, v⟫_ℂ‖ < ε

def Trajectories (S : History → Tangent) : Prop :=
  Linearizes e S ∧ ∀ D, GoodFamily e D →
    (∀ f, Probe c f → ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ d ∈ D, Moves w e L ε d f) ∧
    ∀ F : List Amp, (∀ f ∈ F, Probe c f) → ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
      ∀ d ∈ D, ∀ h : List History, h.length = F.length → (∀ a ∈ h, Mark d a) →
        WordsAt w e S L ε (h.zip F)

def RelativeEnergy : Prop :=
  ∀ (n : ℕ) (z : Fin n → Label) (K : Set Label), IsCompact K →
    K ⊆ Submodule.span ℝ (Set.range z) →
    (∀ a ∈ K, smallData x.Q.cutoff.chart.radius a) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ a ∈ K, a ≠ 0 →
      let v := w.W (L • dilate L (amplitude c.hbar a)) x.o
      v ∈ x.D.energy.root.domain ∧
      |rawMean x.D.energy v / (L * x.Q.cutoff.chart.energy a) - 1| < ε

abbrev TestsAtMarks := List (History × Label)
def FixedList (s : TestsAtMarks) : Prop :=
  ∃ d, ∀ a ∈ s, Mark d a.1

def quantumResponse (s : TestsAtMarks) (L b : ℝ) : Op x.H :=
  comoving x L ((s.map fun a => macroscopic w L (scaled b a.1) (amplitude c.hbar a.2)).prod)

def classicalResponse (s : TestsAtMarks) (b : ℝ) :=
  cis ((s.map fun a => ell c (amplitude c.hbar a.2) (follow e (scaled b a.1))).sum)

def SlopeAt (s : TestsAtMarks) (L : ℝ) (D : x.H.E → x.H.E) : Prop :=
  ∀ v ∈ (x.F.energy.power (23/15)).domain,
    HasDerivAt (fun b => quantumResponse w s L b v) (D v) 0

def residual (s : TestsAtMarks) (D : ℝ → x.H.E → x.H.E) (L b : ℝ) (v : x.H.E) :=
  (b ^ 2)⁻¹ • (quantumResponse w s L b v - quantumResponse w s L 0 v - b • D L v) -
    (iteratedDeriv 2 (classicalResponse e s) 0 / 2) • v

def FormExtension (T : x.H.E → x.H.E) (p u : ℝ) (B : Op x.H) : Prop :=
  ∀ a b v z, Graph (x.F.energy.power u) a v → Graph (x.F.energy.power (p-u)) b z →
    b ∈ (x.F.energy.power (23/15)).domain → ⟪v, B z⟫_ℂ = ⟪a, T b⟫_ℂ

def AmplifiedStrong {H : Hilbert} (B : ℕ → Op H) : Prop :=
  StrongStar atTop B ∧ ∀ (R : Type) [Countable R] (v : Idle H R),
    Tendsto (fun n => ∑' j, ENNReal.ofReal (‖B n (v j)‖ ^ 2 + ‖(B n).adjoint (v j)‖ ^ 2))
      atTop (𝓝 0)

def ResponseMean (T : ℕ → x.H.E → x.H.E) (ρ : ℕ → Density x.H.E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ a : ℂ, ‖a‖ < ε ∧
    HasSum (fun j => ⟪(ρ n).vec j, T n ((ρ n).vec j)⟫_ℂ) a

def SmallSignal (L b : ℕ → ℝ) : Prop :=
  Tendsto L atTop atTop ∧ Tendsto b atTop (𝓝[≠] 0)

def Response : Prop :=
  ∀ s, FixedList s → ContDiffAt ℝ 2 (classicalResponse e s) 0 ∧
    ∃ D, (∀ L : ℝ, 1 ≤ L → SlopeAt w s L (D L)) ∧
    ∀ L b, SmallSignal L b →
      let T := fun n => residual w e s D (L n) (b n)
      (∀ p : ℝ, 46/15 ≤ p → ∀ u ∈ Set.Icc (0 : ℝ) p,
        ∃ B, (∀ᶠ n in atTop, FormExtension (x := x) (T n) p u (B n)) ∧
          (p = 46/15 → AmplifiedStrong B) ∧ (46/15 < p → Tendsto B atTop (𝓝 0))) ∧
      (∀ ρ, moment x.F.energy ρ (46/15) < ⊤ → ResponseMean (x := x) T (fun _ => ρ)) ∧
      ∀ ρ : ℕ → Density x.H.E, (∃ p > (46/15 : ℝ), (⨆ n, moment x.F.energy (ρ n) p) < ⊤) →
        ResponseMean (x := x) T ρ

end QG.ScalarModel
