import QG.Canonical.BlackHoles.Launch
import QG.Canonical.BlackHoles.ClockFit

/-! The width bounds are uniform before choosing the common launch width. Clock estimates
also use a fixed enlargement of the active list, while the delay uses contributing weights.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology Classical

namespace QG.Canonical.ClockMargins
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}

/-- The radius, dates and constant already in the pair are shared by
both reference families throughout the open interval of widths. -/
structure WidthFamily (a : QG.Canonical.BH.Pair J) where
  upper : ℝ
  contains : a.width ∈ Set.Ioo 0 upper
  ref : ∀ δ ∈ Set.Ioo 0 upper, ∀ i, QG.Canonical.BH.Reference (a.P i) δ J a.C
  chosen : ∀ i, ref a.width contains i = a.ref i
  uniform : ∀ δ hδ i, QG.Canonical.BH.early (ref δ hδ i) a.u a.d a.C

def neighbouring (width : ℕ) (R : ℝ) (j : ℕ) : Prop :=
  ∃ k, active R k ∧ j ≤ k+width ∧ k ≤ j+width

theorem active_neighbouring {width j : ℕ} {R : ℝ} (hj : active R j) :
    neighbouring width R j :=
  ⟨j, hj, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

def minimumGain (s : Schedule) (width : ℕ) (R : ℝ) :=
  sInf (gain s '' {j | neighbouring width R j})

structure ScheduleBounds (s : Schedule) where
  neighbours : ℕ
  includesAdjacent : 0 < neighbours
  thresholds : Monotone s.Λ
  steps : ∀ j, s.m (j+1) = s.m j ∨ s.m (j+1) = s.m j+1
  separated : ∀ j k, j < k → s.m (j+1) ≠ s.m j → s.m (k+1) ≠ s.m k → j+10 < k
  growth : ∀ p : ℕ, Tendsto (fun R => (1+Real.log R)^p / minimumGain s neighbours R)
    atTop (𝓝 0)
  comparableGains : ∀ ε > (0:ℝ), ∀ᶠ R in atTop, ∀ j, neighbouring neighbours R j →
    (minimumGain s neighbours R)^(1-ε) ≤ gain s j ∧ gain s j ≤ (minimumGain s neighbours R)^(1+ε)

def plateauTimes (s : Schedule) (j k : ℕ) : Set ℝ :=
  Set.uIcc (QG.Canonical.BH.endpoint s j) (QG.Canonical.BH.endpoint s k) ∪
    Set.Icc (QG.Canonical.BH.endpoint s j) (14*r j*s.h j)

/-- The thresholds are strict even at the neighbouring dyads used for
block estimates. Only switches with nonzero partition weight contribute
to the integrand in the delay. -/
def Plateau (s : Schedule) (width : ℕ) (R u : ℝ) (z : ℝ → Amp) : Prop :=
  2*r s.floor ≤ u ∧
    (∀ j, s.χ j u ≠ 0 → active R j) ∧
    ∀ j, neighbouring width R j →
      IntervalIntegrable (QG.Canonical.BH.deficit s R u z) volume 0 (QG.Canonical.BH.endpoint s j) ∧
      ∀ k, neighbouring width R k → ∀ t ∈ plateauTimes s j k,
        ∀ m, neighbouring width R m → 2*r m*s.Λ m < R*e₀ (z (t/R))

theorem Plateau.common {s : Schedule} {width : ℕ} {R u : ℝ} {z : ℝ → Amp}
    (h : Plateau s width R u z) : QG.Canonical.BH.commonPlateau s R u z := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro j hj
  obtain ⟨hi, upper⟩ := h.2.2 j (active_neighbouring hj)
  refine ⟨hi, ?_⟩
  intro k hk t ht m hm
  exact upper k (active_neighbouring hk) t ht m (active_neighbouring (h.2.1 m hm))

def referencePath (a : QG.Canonical.BH.Pair J) (i : Bool) (u : ℝ) : Amp :=
  let p := (a.ref i).evolution
  p.y (p.launch 8+u)

/-- The fitted and exact comparison use one centre and one enlarged
dyadic list, including every interstice between quarter-block starts. -/
def PlateauPair (a : QG.Canonical.BH.Pair J) (s : Schedule) (width : ℕ)
    (centre : Bool → ℝ → ℝ) (fitted : Bool → ℝ → ℝ → Amp) : Prop :=
  ∀ i, ∀ᶠ R in atTop,
    Plateau s width R (centre i R) (fitted i R) ∧
    Plateau s width R (centre i R) (referencePath a i)

def lowPlateau (s : Schedule) (width : ℕ) (z : Bool → ℝ → ℝ → Amp) : Prop :=
  ∀ i T, 0 ≤ T → ∀ᶠ R in atTop, ∀ t ∈ Set.Icc 0 T,
    ∀ j, neighbouring width R j → R*e₀ (z i R t) < r j*s.Λ j

/-- An additional applied graph-free test of the joined operator on
the principal clock component of the actual pulse at each upper plateau. -/
def ObservedUpper (d : BH.HighClock x f J) (a : QG.Canonical.BH.Pair J) (w : Field x)
    (width : ℕ) : Prop :=
  ∀ i (n : ℕ), ∀ᶠ R in atTop, ∀ j, neighbouring width R j → d.s.floor ≤ j →
    ∀ t ∈ Set.Icc (QG.Canonical.BH.endpoint d.s j) (14*r j*d.s.h j),
    ∀ Q : Op x.H, (∀ v, HasSum (fun k => BH.triggerOp d.data j k v) (Q v)) →
      let v := QG.Canonical.BH.actual a w i R t
      let block := (d.join j).left.pull (BH.bandProject d.data j) (BH.blockVector d j v)
      ‖(d.join j).left.pull Q block-block‖ ≤ (R^n)⁻¹

end QG.Canonical.ClockMargins
