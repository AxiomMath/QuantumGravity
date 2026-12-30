import QG.Canonical.BlackHoles.Launch
import QG.Canonical.BlackHoles.ClockMargins
import QG.Canonical.BlackHoles.FractionSymbol

/-! Volume IV · The fitted switches. The joint graph in Planck units tests applied window
losses on displaced vectors and finite products. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace QG.Canonical.BH
open ScalarModel ScalarModel.BH ScalarModel.Null

variable {c : Constants} {x : Realized c} {w : Field x}
  {J : ℝ} {f : Factors x} (d : HighClock x f J)

def residualBall (x : Realized c) (R : ℝ) (p : ℕ) (v : x.H.E) :=
  x.F.number.graphBound p v 1 ∧
    ∃ u, Graph (x.F.energy.mult fun e => ↑((1 + R * e / c.mass) ^ p)) v u ∧ ‖u‖ ≤ 1

/-- Products act on the displaced input, in any order, including the
empty product. Both sides of each low compression use the same test. -/
def appliedWindow (d : HighClock x f J) (R : ℝ) (y : Amp) (j p m : ℕ) (ε : ℝ) :=
  let h := d.data.windows
  let E := h.energy.window (h.activeEnergy j) j 1
  let N := h.counts.window x.F.number j ((r j) ^ 2)
  ∃ A : Op x.H, (h.fit j).operator = everywhere A ∧
  ∀ a : List (Op x.H), a.length ≤ m → (∀ U ∈ a, U ∈ [A, h.correction j, h.Z j, E, N]) →
    ∀ v, residualBall x R p v →
      let b := a.prod (x.F.D (R • dilate (length c R) (toAmp units y)) v)
      (d.s.χ j (R * e₀ y) ≠ 0 → ‖E b - b‖ ≤ ε) ∧
      (active R j → ‖N b - b‖ ≤ ε)

variable (a : Pair J)

structure FittedPath (s : Schedule) (a : Pair J) where
  symbols : Fits
  z : Bool → ℝ → ℝ → Amp
  start : ∀ i R, z i R 0 = launchData (a.ref i) 8
  follows : ∀ i, ∀ᶠ R in atTop, ∀ t ∈ Set.Icc 0 (2 * activation s R / R),
    motion s symbols R (z i R) t
  accuracy : ∀ i (m n : ℕ), ∀ᶠ R in atTop, ∀ t ∈ Set.Icc 0 (2 * activation s R / R),
    let A := (a.ref i).evolution
    xNorm m (z i R t - A.y (A.launch 8 + t)) ≤ (R ^ n)⁻¹

variable {a} {s : Schedule} (p : FittedPath s a)

def FittedPath.energy (i : Bool) (R : ℝ) :=
  R * fitted s p.symbols R (p.z i R 0)

def FittedPath.trigger (i : Bool) (R : ℝ) (k : ℕ) :=
  s.χ k (p.energy i R) ≠ 0 ∧ commonPlateau s R (p.energy i R) (p.z i R)

def FittedPath.delay (i : Bool) (R : ℝ) (k : ℕ) :=
  ∫ t in (0:ℝ)..endpoint s k, deficit s R (p.energy i R) (p.z i R) t

def FittedPath.sphere (i : Bool) (R : ℝ) (k : ℕ) :=
  let A := (a.ref i).evolution
  A.D (A.launch 8 + (p.delay i R k + uStar s (p.energy i R)) / R)

def FittedPath.accurate (i : Bool) :=
  rapid atTop id (fun R => p.energy i R - R)

def placed (p : FittedPath d.s a) :=
  (∀ i, ∀ ε > (0:ℝ), ∀ᶠ R in atTop, ∀ t ∈ Set.Icc 0 (2 * activation d.s R / R),
    ∀ j ≥ d.s.floor, onColumn d p.symbols R j (p.z i R t) ε) ∧
  ∀ i (m n : ℕ), ∃ q : ℕ, ∀ᶠ R in atTop, ∀ t ∈ Set.Icc 0 (2 * activation d.s R / R),
    ∀ j ≥ d.s.floor, appliedWindow d R (p.z i R t) j q m ((R ^ n)⁻¹)

structure Analysis (w : Field x) (a : Pair J) (d : HighClock x f J) where
  Z : ℝ → Spectrum x.H
  law : ∀ b, partition d b (Z b)
  μ : ℝ → x.H.E → Measure Tag
  actualLaw : ∀ t v, resolves d Z t v (μ t v)
  path : FittedPath d.s a
  scheduleBounds : ClockMargins.ScheduleBounds d.s
  plateaux : ClockMargins.PlateauPair a d.s scheduleBounds.neighbours path.energy path.z
  index : Bool → ℝ → ℕ
  trigger : ∀ i, ∀ᶠ R in atTop, path.trigger i R (index i R)
  exactPlateau : FreePlateau d a
  fit : launchFits w d a
  jets : calibratedJets d path.symbols (fun R =>
    {y | ∃ i t, t ∈ Set.Icc 0 (2 * activation d.s R / R) ∧
      (y = path.z i R t ∨ y = ClockMargins.referencePath a i t)})
  fractionSymbol : FractionSymbol.Calibrates d path.symbols (fun R =>
    {y | ∃ i t, t ∈ Set.Icc 0 (2 * activation d.s R / R) ∧
      (y = path.z i R t ∨ y = ClockMargins.referencePath a i t)})
  windows : placed d path
  active : subpower atTop id (activation d.s) 1
  origin : ∀ i, path.accurate i
  pulsePrice : ∀ i, ∀ ε > (0:ℝ), ∀ᶠ R in atTop,
    let v := f.placement.symm ((f.regular.trans f.particle).symm (pulse a w i R))
    v ∈ d.data.C.root.domain ∧ |rawMean d.data.C v - path.energy i R| ≤ R^(-1+ε)
  time : ∀ i, Tendsto (fun R => path.delay i R (index i R) / R) atTop atTop ∧
    ∀ᶠ R in atTop, let k := index i R
                  let t := path.delay i R k
                  let T := t + uStar d.s (path.energy i R)
                  t ∈ Set.Ioc 0 (endpoint d.s k) ∧
                  T ∈ Set.Ioo (activation d.s R) (3 * activation d.s R / 2) ∧
                  ∃ q, IsGreatest (outer (path.sphere i R k) 6) q

variable {d} (Y : Analysis w a d)

def Analysis.center := Y.path.energy

def origin (i : Bool) (R : ℝ) := Y.path.delay i R (Y.index i R)

def Zstar (i : Bool) (R : ℝ) :=
  exteriorRatio (Y.path.sphere i R (Y.index i R))

def Mstar (i : Bool) (R : ℝ) := Y.center i R * (1 - Zstar Y i R)

def weights (i : Bool) (R : ℝ) :=
  let t := activation d.s R
  Y.μ t (actual a w i R t)

def Concentration := ∀ i,
  Tendsto (fun R => Mstar Y i R/R) atTop (𝓝 (mf a i)) ∧
  ∀ ε > (0:ℝ), rapid atTop id (fun R =>
    1-(weights Y i R).real {l | selected l ∧ active R l.1 ∧
      |shift l-origin Y i R| + |total l-Y.center i R| + ‖centre l‖ +
      R*|prompt l-Zstar Y i R| + |M l-Mstar Y i R| ≤ R^ε})

theorem sameOrigin (i : Bool) :
    ∀ᶠ R in atTop, ∀ j, d.s.χ j (Y.center i R) ≠ 0 →
      origin Y i R = Y.path.delay i R j ∧
        Zstar Y i R = exteriorRatio (Y.path.sphere i R j) := by
  filter_upwards [Y.trigger i] with R h j hj
  have he : Y.path.delay i R (Y.index i R) = Y.path.delay i R j := h.2.same h.1 hj
  exact ⟨he, by rw [Zstar, FittedPath.sphere, he]; rfl⟩

end QG.Canonical.BH
