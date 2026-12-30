import QG.Cutoffs.ShapeScale
import QG.Cutoffs.RootPowers

/-! Uniform energy and number bounds at all sufficiently late even
degrees, through arbitrary intermediate flights on one shape box. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs.PaddedData
open ScalarModel Construction Oscillator Spectral QG.Geometry QG.Approximation

variable {c : Constants} {F : WeightedAxes} {C : Chart c} {b : Series}
    {hp : ∀ a, PlaneBounds C (liftLinear (F.basis a))}
    {q : Degrees} {r : References (F.plan C b hp)}
    (D : PaddedData (F.plan C b hp) q r)
    (A : Counts) (j : ℕ)

theorem powers (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ m in shapeTail A j b, ∀ θ, ∀ t : ℝ, 0 ≤ t → t ≤ k →
      let E := (D.law A j θ (some m)).dyn.energy
      let S := (D.anchor A j).scaleAt m
      PowerEstimate E S t t C ∧ PowerEstimate S E t t C ∧
      (E.power t).domain = (S.power t).domain ∧
      IsGraphCore (E.power t) (Set.range (core c.quantum (axesMap A))) := by
  obtain ⟨M,hM,hb⟩ := D.shifts A j
  obtain ⟨B,hB,h⟩ := familyPowers (g := A.g) (s := A.s) (D.pairs A j) (center j)
    (Nat.add_pos_left A.hg _) b hM (D.prefixOnBox A j) k
  let L := D.anchor A j
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,L.indexDegree,L.indexLimit.eventually h,(D.raw A j).finite]
    with m hbottom hd hp hw θ
  refine hp m.2 θ (D.law A j θ (some m)) ?_ (hbottom θ)
  have he : 2 * ((RadialTests.ofBlocks (D.pairs A j θ)).K + L.index m) = m.1 := hd
  rw [RadialTests.Matches,he]
  exact (onCore_iff c.quantum (axesMap A) _ _).mp (hw θ).onCore

theorem control :
    PowerControl (onShapes A j b) c.quantum (axesMap A)
      (fun x => F.basis (shapeSite A x.2))
      (fun x => (D.law A j x.2 (some x.1)).dyn) (fun x => (D.anchor A j).diagonal x.1) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨L,hL,hl⟩ := (D.anchor A j).steps
    exact ⟨L,hL,acrossFst.eventually hl⟩
  · intro k
    obtain ⟨B,hB,h⟩ := D.powers A j k
    refine ⟨B,hB,eventuallyAcross.mpr ?_⟩
    filter_upwards [h] with m hm θ
    obtain ⟨h₁,h₂,_⟩ := hm θ _ (Nat.cast_nonneg k) le_rfl
    exact ⟨h₁,h₂⟩
  · apply eventuallyAcross.mpr
    filter_upwards [evenTail (shapeSite A (center j)) b] with m he θ
    rw [D.finiteAt A j θ he]
    have h := D.visits.model (shapeSite A θ) m.1 he m.2
    exact ⟨h.field,h.displacement⟩

theorem runs :
    ∀ᶠ i in onShapes A j b, Runs (D.law A j i.2 (some i.1)).dyn
      (D.visits.values (shapeSite A i.2) i.1) := by
  apply eventuallyAcross.mpr
  filter_upwards [evenTail (shapeSite A (center j)) b] with m he θ
  rw [D.finiteAt A j θ he]
  exact D.visits.runs (shapeSite A θ) m.1 he m.2

variable {n : ℕ} {K : Set (Sample n)}

theorem groundBounds (hK : IsCompact K) (u : Mixed n) :
    BoundedPowers (onShapes A j b) (fun _ => number c.quantum (axesMap A))
      (fun i (z : K) => D.visits.values (shapeSite A i.2) i.1 n u z) :=
  let G := D.control A j
  G.numbers (G.mixedPowers (X := fun i _ => D.visits.values (shapeSite A i.2) i.1)
    hK (fun z : K => z.property) ((D.runs A j).mono fun _ h _ => h) G.vacuumPowers u)

theorem dampedBounds {Ω : Type} (β : Decay) {x : Ω → (axesSpace A).E} {z : Ω → Sample n}
    {B : ℝ} (hB : 0 ≤ B) (hx : ∀ t, ‖x t‖ ≤ B) (hK : IsCompact K) (hz : ∀ t, z t ∈ K)
    (u : Mixed n) :
    BoundedPowers (onShapes A j b) (fun _ => number c.quantum (axesMap A))
      (fun i t => D.visits.damped (shapeSite A i.2) i.1 β 0 n u (z t) (x t)) := by
  have G := D.control A j
  apply G.numbers
  refine G.mixedPowers
    (X := fun i t => atInput (D.visits.damped (shapeSite A i.2) i.1 β 0) (x t))
    hK hz ?_ ((D.anchor A j).rootPowers β hB hx).across u
  apply eventuallyAcross.mpr
  filter_upwards [evenTail (shapeSite A (center j)) b] with m he θ t
  rw [D.finiteAt A j θ he]
  exact D.visits.dampedRuns (shapeSite A θ) he m.2 β (x t)

end QG.Cutoffs.PaddedData
