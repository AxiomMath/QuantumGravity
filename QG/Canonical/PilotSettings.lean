import QG.Canonical.StationPlacement

/-! Volume III · The survey fixes its pulse designs and uses the installed oscillator
columns for the linear long-pulse compression. -/

noncomputable section
open MeasureTheory
open scoped Classical

namespace QG.Canonical.PilotSettings
open ScalarModel

structure Design where
  rimX : Bool → ℝ
  rimXPositive : ∀ i, 0 < rimX i
  saturation : ℝ → ℝ
  saturationRadius : ℝ
  saturationLarge : 1 ≤ saturationRadius
  saturationSmooth : ∀ n : ℕ, ContDiff ℝ n saturation
  saturationCompact : HasCompactSupport saturation
  saturationIdentity : ∀ r, |r| ≤ saturationRadius → saturation r = r
  bump : Fin 6 → ℝ → ℝ
  bumpSmooth : ∀ i (n : ℕ), ContDiff ℝ n (bump i)
  bumpSupport : ∀ i, tsupport (bump i) ⊆ Set.Icc (-1) 1
  bumpNonnegative : ∀ i t, 0 ≤ bump i t
  bumpUnit : ∀ i, (∫ t, bump i t) = 1
  width : Fin 6 → ℝ
  widthPositive : ∀ i, 0 < width i
  depth : ℝ
  depthPositive : 0 < depth
  grazingSine : ℝ
  grazingSinePositive : 0 < grazingSine
  offset : Fin 6 → ℝ
  offsetPositive : ∀ i, 0 < offset i

def Design.endBump (D : Design) (N : ℕ) (i : Fin 6) (t : ℝ) : ℝ :=
  let width := D.width i / N
  D.bump i (t / width) / width

variable {ι : Type} [Fintype ι]

/-- Coefficients of the symplectic compression in a frame with
`Ω(qᵢ,pⱼ) = δᵢⱼ` and `Ω(a,b) = 2 Im ⟨a,b⟩`. -/
def coordinates (q p : ι → Amp) (a : Amp) (j : ι) (momentum : Bool) : ℝ :=
  if momentum then 2 * (pairAmp (q j) a).im else -2 * (pairAmp (p j) a).im

def synthesis (q p : ι → Amp) (u : ι → Bool → ℝ) : Amp :=
  ∑ j, (u j false • q j + u j true • p j)

variable {c : Constants} {x : Realized c} {w : Field x}

/-- The linear quadrature on an ordinary number column of the physical frame. -/
def ladder (T : OscFrame w ι) (u : ι → Bool → ℝ) (n : ι → ℕ) (v : T.rem.E) : x.H.E :=
  ∑ j,
    let up := Real.sqrt ((n j : ℝ)+1) • T.V (changeNumber n j (n j+1)) v
    let down := Real.sqrt (n j) • T.V (changeNumber n j (n j-1)) v
    u j false • ((Real.sqrt 2)⁻¹ • (up + down)) +
      u j true • ((Complex.I / Real.sqrt 2) • (up - down))

/-- Both projections of `Π X Π` act through the endpoint's number cut. -/
def linearCut (T : OscFrame w ι) (u : ι → Bool → ℝ) (K : ℝ) (cut B : Op x.H) : Prop :=
  ∀ n v, B (T.V n v) = if (∑ j, (n j : ℝ)) ≤ K then cut (ladder T u n v) else 0

end QG.Canonical.PilotSettings
