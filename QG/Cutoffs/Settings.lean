import QG.Cutoffs.ShapePhase

/-! The rectangular comparison in `sp:I:fit`. The two independent shape boxes and compact
test are fixed before choosing a degree threshold. -/

noncomputable section
namespace QG.Cutoffs
open ScalarModel Construction Oscillator QG.Geometry QG.Approximation

variable {c : Constants} {n : ℕ}

def rawError (R : Regulator c) (a : Site) (m : ℕ × Wall) : ℝ :=
  let M := R.law a (some m)
  let L := R.law a none
  ‖resolvent M - resolvent L‖ + |M.bottom - L.bottom| +
    ‖groundProjection M.dyn - groundProjection L.dyn‖

/-- The test uses the identity in the site's fixed coordinates.
The projected and damped products are compared in operator norm. -/
def innerTest (R : Regulator c) (a : Site) (m : ℕ × Wall) (β : Decay) (k : ℕ)
    (w u : Pattern n) (d e : List (Fin n)) (z : Sample n) (ε : ℝ) : Prop :=
  let M := (R.law a (some m)).dyn
  let L := (R.law a none).dyn
  let T := numberPower R a k
  let B := rootInput c.quantum (R.coordinates a) β.val
  ColumnClose M L (LinearIsometryEquiv.refl ℂ _) w u d e z.1 z.2 ε ∧
    (∃ x y v t, ColumnAt M w z.1 d z.2 x ∧ ColumnAt L w z.1 d z.2 y ∧
      Graph T x v ∧ Graph T y t ∧ dist x y < ε ∧ dist v t < ε) ∧
    (∃ P Q, Projected M T w d z P ∧ Projected L T w d z Q ∧ dist P Q < ε) ∧
    (∃ P Q, After M T B w d z P ∧ After L T B w d z Q ∧ dist P Q < ε)

namespace PaddedData

variable {F : WeightedAxes} {C : Chart c} {b : Series}
    {hp : ∀ a, PlaneBounds C (liftLinear (F.basis a))}
    {q : Degrees} {r : References (F.plan C b hp)}
    (D : PaddedData (F.plan C b hp) q r)

/-- One threshold covers both independent shape boxes, every later
admissible degree and every wall strength, even for the first counts. -/
theorem onBoxes (A : Counts) (bg bs : ℕ) (β : Decay) (k : ℕ) (w u : Pattern n)
    (d e : List (Fin n)) {K : Set (Sample n)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    let R := D.direct.regulator
    ∃ N, ∀ i : Setting bg bs b.threshold, i.g = A.g → i.s = A.s → N ≤ i.degree →
      let a := site i
      let m := (i.degree,i.wall)
      rawError R a m < ε ∧
      dist (R.law a (some m)).dyn.S.vacuum (R.law a none).dyn.S.vacuum < ε ∧
      ∀ z ∈ K, innerTest R a m β k w u d e z ε := by
  let j := max 1 (max bg bs)
  have hj : 1 ≤ j := le_max_left _ _
  obtain ⟨N,hN⟩ := D.rawOnBox A j (continuousJets F C b hp A j) hj hε
  obtain ⟨V,hV⟩ := boxEventually.mp
    ((D.comparison.vacuumOnBox (g := A.g) (s := A.s) D.direct.finiteRuns
      (fun a => (D.direct.atSite a).1) hj (Set.univ : Set Unit)).eventually (gt_mem_nhds hε))
  obtain ⟨G,hG⟩ := D.graphsOnBox (g := A.g) (s := A.s) k hj hK w d hε
  obtain ⟨W,hW⟩ := D.columnsOnBox (g := A.g) (s := A.s) hj hK w u d e hε
  obtain ⟨P,hP⟩ := D.projectedOnBox (g := A.g) (s := A.s) k hj hK w d hε
  obtain ⟨E,hE⟩ := D.exponentialOnBox (g := A.g) (s := A.s) (j := j) β k hK w d hε
  refine ⟨max (max N V) (max (max G W) (max P E)),fun i hg hs hi => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨⟨hn,hv⟩,⟨hg',hw⟩,hp',he⟩ := hi
  have hb : InBox (site i) j := settingBox i
  refine ⟨?_,?_,fun z hz =>
    ⟨hW _ hg hs hb _ hw i.even i.wall z hz,hG _ hg hs hb _ hg' i.even i.wall z hz,
     hP _ hg hs hb _ hp' i.even i.wall z hz,hE _ hg hs hb _ he i.even i.wall z hz⟩⟩
  · obtain ⟨θ,hθ⟩ := hb.represents
    have ha : shapeSite A θ = site i := by
      have heq : A = counts (site i) := by
        apply Counts.index_injective
        change countIndex A.g A.s = countIndex i.g i.s
        rw [hg,hs]
      rw [heq]
      exact hθ
    have ht : rawError D.direct.regulator (shapeSite A θ) (i.degree,i.wall) < ε :=
      hN i.degree hn i.even _ θ
    rwa [ha] at ht
  · rw [dist_comm]
    exact hV _ hg hs hb _ hv i.even i.wall () trivial

end PaddedData
end QG.Cutoffs
