import QG.ScalarModel.BlackHoles.LabelLaw
import QG.Canonical.BlackHoles.Exterior
import QG.Recognition.NecessaryContinuity

/-! Volume V, `sp:V:original`. The full late space still contains the added multiplicities.
The original mass analysis selects Eⱼ on the first leg as well as the positive late clock
interval on the second, on arbitrary input vectors. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate Classical
namespace QG.Canonical.BH.IdleLaw
open QG.ScalarModel QG.ScalarModel.BH

variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {F : Barrier} {f : Factors x}
variable (B : BH.System w f J F) (j : ℕ)

def originalProjection : Op (B.clock.H j) :=
  let d := B.clock
  let P := d.line.X.P (Set.Ioi (3*Δ d.s j))
  (d.join j).right.pull P * (d.join j).left.pull (bandProject d.data j)

def clockSector (v : x.H.E) :=
  B.clock.put j (originalProjection B j (blockVector B.clock j v))

def activeClock (R : ℝ) (v : x.H.E) :=
  ∑' k, if active R k then clockSector B k v else 0

theorem outsideOriginal (v : x.H.E)
    (h : (B.clock.join j).left.pull (bandProject B.clock.data j) (blockVector B.clock j v) = 0) :
    clockSector B j v = 0 := by
  simp only [clockSector, originalProjection, mul_apply_eq_comp, h, map_zero]

theorem onTensor (u : x.H.E) (a : B.clock.line.H.E) :
    originalProjection B j ((B.clock.join j).pair u a) =
      (B.clock.join j).pair (bandProject B.clock.data j u)
        (B.clock.line.X.P (Set.Ioi (3*Δ B.clock.s j)) a) := by
  simp only [originalProjection, mul_apply_eq_comp, Split.second, Split.first]

theorem recover (v : (B.clock.H j).E) :
    clockSector B j ((f.regular.trans f.particle) (B.clock.put j v)) =
      B.clock.put j (originalProjection B j v) := by
  rw [clockSector, blockVector, LinearIsometryEquiv.symm_apply_apply, Recognition.adjointIso]

theorem inBand (u : x.H.E) (a : B.clock.line.H.E)
    (hu : bandProject B.clock.data j u = u)
    (ha : B.clock.line.X.P (Set.Ioi (3*Δ B.clock.s j)) a = a) :
    originalProjection B j ((B.clock.join j).pair u a) = (B.clock.join j).pair u a := by
  rw [onTensor, hu, ha]

theorem offBand (u : x.H.E) (a : B.clock.line.H.E) (hu : bandProject B.clock.data j u = 0) :
    originalProjection B j ((B.clock.join j).pair u a) = 0 := by
  rw [onTensor, hu, ← inner_self_eq_zero (𝕜 := ℂ), Split.inner]
  simp

theorem superposition (v v' : (B.clock.H j).E) (z : ℂ) :
    originalProjection B j (v + z • v') =
      originalProjection B j v + z • originalProjection B j v' := by
  rw [map_add, map_smul]

end QG.Canonical.BH.IdleLaw
