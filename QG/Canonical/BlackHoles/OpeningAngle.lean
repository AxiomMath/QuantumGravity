import QG.Canonical.BlackHoles.Capture
import QG.ScalarModel.BlackHoles.Placement

/-! The angle acts in the completed clock chart, before the optical identification. The
unused summand stays at rest. -/

noncomputable section
open MeasureTheory
open scoped Classical

namespace QG.Canonical.OpeningAngle
open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (B : BH.System w f J F)

/-- Undo the placement in the same order as the completed line input. -/
def block (j : ℕ) (v : x.H.E) : (B.clock.H j).E :=
  (B.clock.put j).toContinuousLinearMap.adjoint (f.placement (f.binding v))

def half (j : ℕ) (v : x.H.E) : x.H.E :=
  if B.clock.s.floor ≤ j then
    let P := B.clock.line.X.P (Set.Ioi (3 * Δ B.clock.s j))
    let u := (B.clock.join j).right.pull P (block B j v)
    f.binding.symm (f.placement.symm (B.clock.put j u))
  else 0

variable {B}

structure Data (a : BH.Inputs B) (active : ScalarModel.BH.IdleLaw.Setting → Prop)
    (angle : ScalarModel.BH.IdleLaw.Setting → ℝ → ℝ)
    (positive cosine sine : ℕ → Op x.H)
    (σ : ℕ → Spectral x.H (ScalarModel.BH.IdleLaw.Setting × ℝ)) : Prop where
  physical : ∀ j v, positive j v = half B j v
  rectangles : ∀ j (hj : B.clock.s.floor ≤ j) v, positive j v = v →
    ∀ s, active s → ∀ I : Set ℝ, MeasurableSet I →
      let C := a.released.completed j hj
      let u := (σ j).P ({s} ×ˢ I) v
      C.store (block B j u) = 0 ∧
        C.positive true (block B j u) =ᵐ[(a.released.placement (r j)).labelMeasure.prod volume]
          fun p : ReleasedColumn.ReleaseIndex =>
            if key p.1.1 = s ∧ p.2.1 ∈ I then C.positive true (block B j v) p else 0
  mirror : ∀ j v, positive j v = v → ∀ s, active s → ∀ I : Set ℝ, MeasurableSet I →
    (σ j).P ({s} ×ˢ I) (mate x v) = mate x ((σ j).P ({s} ×ˢ I) v)
  working : ∀ j (hj : B.clock.s.floor ≤ j) v, positive j v = v →
    let C := a.released.completed j hj
    ∀ᵐ p : ReleasedColumn.ReleaseIndex ∂(a.released.placement (r j)).labelMeasure.prod volume,
      let γ := angle (key p.1.1) p.2.1
      let y := C.positive true (block B j v) p
      C.positive true (block B j (cosine j v)) p = Real.cos γ • y ∧
      C.positive true (block B j (sine j v)) p = Real.sin γ • y
  stored : ∀ j (hj : B.clock.s.floor ≤ j) v, positive j v = v →
    let C := a.released.completed j hj
    C.store (block B j (cosine j v)) = C.store (block B j v) ∧
    C.store (block B j (sine j v)) = 0

end QG.Canonical.OpeningAngle
