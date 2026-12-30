import QG.Approximation.Regulators.Accumulation
import QG.Approximation.Regulators.PowerRead

/-! At each fixed site of the constructed series, the estimates hold simultaneously. Both
the empty word and all the number graphs use the very same oriented vacua and mixed
columns. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel Construction QG.Oscillator QG.Spectral QG.Geometry

variable {c : Constants} {P : WeightedAxes} {t : Counts → Demand}
    {m : ℕ → ℕ} {L : Bands}

namespace TestedSeries

variable (b : TestedSeries c P L t m)

def data : Cutoffs.FiniteData b.plan :=
  b.built.padded.finiteData b.walls (fun _ => plane_bounds _ _) b.built.prices b.blocks

def numberBlocks (k : ℕ) : Cutoffs.FiniteBlocks b.visits (b.visits.images k) where
  bare := b.images k
  tests g s j _ n w K hK := by
    obtain ⟨l,hl⟩ := sampleBound c.hbar hK
    refine ⟨max (max (countIndex g s) j) (max k (max l w.length)),fun a hg hs ha => ?_⟩
    subst g s
    constructor
    · exact fun _ _ => b.degrees.even _
    · intro i hi d hd hu he z hz
      obtain ⟨h₀,h₁⟩ := max_le_iff.mp hi
      obtain ⟨hk,h₂⟩ := max_le_iff.mp h₁
      exact b.image_step (le_of_max_le_left h₀) (InBox.mono ha
        ((le_of_max_le_right h₀).trans (Nat.le_succ _))) hd hu he hk w
        (le_of_max_le_right h₂) z ((hl z hz).trans (Nat.cast_le.mpr (le_of_max_le_left h₂)))
    intro i hi d hd _ he u z hz
    obtain ⟨h₀,h₁⟩ := max_le_iff.mp hi
    obtain ⟨hk,h₂⟩ := max_le_iff.mp h₁
    have hid := (b.degrees.increasing.id_le i).trans hd.le
    exact (b.image_wall ((b.degrees.increasing.monotone (le_of_max_le_left h₀)).trans hd.le)
      (InBox.mono ha ((le_of_max_le_right h₀).trans ((b.degrees.stage_ge hd.le).trans
        (Nat.le_succ _)))) he u (hk.trans hid) w ((le_of_max_le_right h₂).trans hid)
        z ((hl z hz).trans (Nat.cast_le.mpr ((le_of_max_le_left h₂).trans hid)))).2

def number (k : ℕ) : Cutoffs.NumberTests b.data.fixed k := b.data.number (b.numberBlocks k)

def entire (s : Site) : Point s → ℂ := (b.data.layers s).series.series.sum

theorem symbol (s : Site) : EntireSymbol b.data.regulator s (b.entire s) :=
  (b.data.layers s).series.entire (b.data.layers s).jets (b.data.model s).graph

theorem intrinsic : Intrinsic b.data.regulator b.entire := intrinsic_of_entire b.symbol

theorem degree : DegreeEstimates b.data.regulator := b.data.degree

theorem infinite (s : Site) :
    let v := b.visits.ref s
    let A := b.data.regulator.law s none
    let g := (L.permanent c).ref s
    A.bottom ∈ Set.Icc g.κ g.limit ∧ A.dyn.simple ∧
    7 / 8 ≤ ‖Cutoffs.groundProjection A.dyn v‖ ^ 2 ∧
    0 < (⟪v,A.dyn.S.vacuum⟫_ℂ).re ∧
    ∀ u y, Graph A.dyn.energy.operator u y → ⟪u,A.dyn.S.vacuum⟫_ℂ = 0 →
      (7 * g.Δ / 8) * ‖u‖ ^ 2 ≤ (⟪u,y⟫_ℂ).re :=
  b.built.padded.infinite_ground b.walls (fun _ => plane_bounds _ _) b.built.prices b.blocks s

end TestedSeries
end QG.Approximation
