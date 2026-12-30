import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOuterSupport
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalBlocks

/-! The moving graph read on a general Bochner section before imposing
the travelling momentum, energy and particle number screens. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH hiding Base
open QG.Canonical.MovingProduct (Cell)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedOuterRead

open MovingFieldGenerators (Base localRead localRead_norm)
open MovingFieldBridge (bridge physical shellMeasure ae_shell_iff)
open MovingFillingFamilies
open MovingCellInternal (internal Allowed)
open MovingBlockSymmetrization (OccupationCoefficients occupationMass orderedCoefficient movingBands
  Admitted HardScalar OrderedBlocks AdmissibleOccupations)
open MovingOrderedCoefficients (extract extract_ae_of extract_memLp extract_mass_hasSum)
open private ordered_of_productScreens screens_congr from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingGraphScreens
open private appendBlocks appendMeasurableEquiv appendBlocks_preserving
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
open private scalar_append from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalSupport

set_option maxHeartbeats 1600000

abbrev Sections (H : Hilbert) (N : ℕ) :=
  Lp (internal H N).E 2 (volume : Measure Base)

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b}
    {C τ : ℝ} {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
    {first : ℕ} (hN : 0 < N (rowCell a))
    (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)

local notation "E" => Sections x.H (N (rowCell a))
local notation "B" => bridge (first := first) x F a hN hmargin
local notation "base" => (volume : Measure Base)

def coefficient : E →L[ℂ] Lp ℂ 2 (shellMeasure a.val) :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (B).physicalLaw).toContinuousLinearMap.comp (B).read

local notation "read" => coefficient (first := first) x F a hN hmargin

theorem coefficient_ae (u : E) : read u =ᵐ[shellMeasure a.val] fun e =>
    (B).read u (physical c a.val e) :=
  Lp.coeFn_compMeasurePreserving _ _

/-- The remaining hard and filling coordinates are isometric over the full
physical base, independently of the travelling states. -/
theorem coefficient_norm (u : E)
    (hu : ∀ᵐ z ∂base, ¬a.val.fibreDomain first z.1 z.2 → u z = 0) : ‖read u‖ = ‖u‖ := by
  change ‖Lp.compMeasurePreservingₗᵢ ℂ _ (B).physicalLaw ((B).read u)‖ = _
  rw [LinearIsometry.norm_map]
  apply (B).norm_eq
  filter_upwards [hu] with z hz
  by_cases h : a.val.fibreDomain first z.1 z.2
  · exact localRead_norm x F a hN hmargin z h _
  · let w : (MovingFieldGenerators.product (first := first) x a hN).internal.E := u z
    have hw : w = 0 := hz h
    change ‖localRead (first := first) x F a hN hmargin z w‖ = ‖w‖
    simp only [hw, map_zero, norm_zero]

def raw : E →ₗ[ℂ] OccupationCoefficients a.val.hardCount := by
  rcases a with ⟨⟨j,s,o,k⟩, ha⟩
  cases o <;> exact extract (coefficient (first := first) x F _ hN hmargin).toLinearMap

local notation "g" => raw (first := first) x F a hN hmargin
local notation "law[" n ", " l "]" => (Measure.prod (volume : Measure (Shell n))
  (Measure.prod (volume : Measure (Shell a.val.hardCount)) (volume : Measure (Shell l))))

theorem raw_curry (v : MovingCellCoefficients.State a.val c first (N (rowCell a))) :
    g (MovingCellSections.curry x v) = MovingFieldBridge.raw x F a hN hmargin v := by
  rcases a with ⟨⟨j,s,o,k⟩, ha⟩
  cases o <;> rfl

theorem raw_mass (u : E) : HasSum (occupationMass (g u)) (‖read u‖ ^ 2) := by
  rcases a with ⟨⟨j,s,o,k⟩, ha⟩
  cases o <;> exact extract_mass_hasSum (coefficient (first := first) x F _ hN hmargin).toLinearMap u

theorem raw_ae (u : E) {n l : ℕ} (t : Spins n) (f : Spins l) :
    (fun q => g u n l q t f) =ᵐ[law[n,l]] fun q =>
      (B).read u (physical c a.val (⟨n,q.1,t⟩,q.2.1,⟨l,q.2.2,f⟩)) := by
  rcases a with ⟨⟨j,s,o,k⟩, ha⟩
  cases o <;> exact extract_ae_of (coefficient (first := first) x F _ hN hmargin).toLinearMap u
    (coefficient_ae (first := first) x F _ hN hmargin u) t f

private theorem ordered (u : E) (n l : ℕ) : ScalarModel.Ordered (orderedCoefficient (g u n l)) := by
  apply ordered_of_productScreens
  · intro t f
    rcases a with ⟨⟨j,s,o,k⟩, ha⟩
    cases o <;> exact extract_memLp (coefficient (first := first) x F _ hN hmargin).toLinearMap u t f
  · refine screens_congr (ae_all_iff.mpr fun t => ae_all_iff.mpr fun f =>
      raw_ae (first := first) x F a hN hmargin u t f) ?_
    exact MovingGraphScreens.physical_read_screens (first := first) x F a hN hmargin u

private theorem permute (u : E) {n l : ℕ} (t : Equiv.Perm (Fin n))
    (h : Equiv.Perm (Fin a.val.hardCount)) (f : Equiv.Perm (Fin l)) :
    ∀ᵐ k ∂volume, ∀ σ, orderedCoefficient (g u n l)
        (k ∘ MovingBlockSymmetrization.blockPerm t h f)
        (σ ∘ MovingBlockSymmetrization.blockPerm t h f) =
      orderedCoefficient (g u n l) k σ := by
  open MovingOrderedPermutations MovingGraphPermutations in
  have hi := physical_read_invariant x F a hN hmargin (B).physicalLaw (B).read (B).slices
    (B).ae_graph (atCount t) h (atCount f) u
  open MovingOrderedPermutations MovingGraphPermutations in
  have he := ordered_invariant_of_graph (B).physicalLaw (atCount t) h (atCount f)
    (physicalBase_permute c (atCount t) h (atCount f)) (coefficient_ae (first := first) x F a hN hmargin u) hi
  rcases a with ⟨⟨j,s,o,k⟩, ha⟩
  cases o <;> exact MovingOrderedPermutations.extract_orderedCoefficient_permute
    (coefficient (first := first) x F _ hN hmargin).toLinearMap u t h f he

variable {R : ℝ} (h10 : 10 ≤ a.val.scaleIndex)
    (hlow : ∀ h, outerBand R h → h ∈ Body.low a.val.scale)

include h10 hlow

/-- The ordered nonzero branch keeps the true complementary cell and
particle count, even after an arbitrary outer-band displacement. -/
theorem support (u : E)
    (hu : ∀ᵐ z ∂base, ∀ i : Allowed (N (rowCell a)), ∀ n, ∀ᵐ k ∂volume, ∀ σ,
      x.F.wave n (u z i) k σ ≠ 0 → ∀ j, outerBand R (frequency c (k j))) (n l : ℕ) :
    ∀ᵐ q ∂law[n,l], ∀ t f, g u n l q t f ≠ 0 →
      (∀ j, outerBand R (frequency c (q.1 j))) ∧
      (∀ j, frequency c (q.2.1 j) ∈ Body.hardBand a.val.scale ∧
        frequency c (q.2.1 j) ∉ Body.low a.val.scale) ∧
      (∀ j, frequency c (q.2.2 j) ∉ Body.low a.val.scale ∪ Body.hardBand a.val.scale) ∧
      l = MovingFilling.size a.val ∧
      (Fin.append q.1 (Fin.append q.2.1 q.2.2), Fin.append t (Fin.append (fun _ => sc) f)) ∈
        MovingCellApart.cellEvent F c a _ := by
  have hs := (ae_shell_iff (a := a.val)).mp
    (OccupiedOuterSupport.graph_ordered_support (first := first) F a x hN hmargin h10 hlow u hu) n l
  filter_upwards [ae_all_iff.mpr fun t => ae_all_iff.mpr fun f =>
    (raw_ae (first := first) x F a hN hmargin u t f).and (hs t f)] with q hq t f hn
  exact (hq t f).2 fun h => hn ((hq t f).1.trans h)

/-- The extension has a valid bosonic assembly on every occupation. -/
theorem admissible (u : E)
    (hu : ∀ᵐ z ∂base, ∀ i : Allowed (N (rowCell a)), ∀ n, ∀ᵐ k ∂volume, ∀ σ,
      x.F.wave n (u z i) k σ ≠ 0 → ∀ j, outerBand R (frequency c (k j))) : AdmissibleOccupations (movingBands c a.val.scale) (g u) := by
  refine ⟨fun n l => ⟨ordered (first := first) x F a hN hmargin u n l, ?_,
    permute (first := first) x F a hN hmargin u⟩, (raw_mass (first := first) x F a hN hmargin u).summable⟩
  let L := appendMeasurableEquiv n a.val.hardCount l
  have hmap := (appendBlocks_preserving n a.val.hardCount l).map_eq
  change Measure.map L _ = volume at hmap
  rw [← hmap, L.measurableEmbedding.ae_map_iff]
  filter_upwards [support (first := first) x F a hN hmargin h10 hlow u hu n l] with q hq σ hn
  obtain ⟨s, rfl⟩ := (appendBlocks n a.val.hardCount l).surjective σ
  change orderedCoefficient (g u n l) (appendBlocks n a.val.hardCount l q)
    (appendBlocks n a.val.hardCount l s) ≠ 0 at hn
  simp only [orderedCoefficient, Equiv.symm_apply_apply] at hn
  split at hn
  · rename_i hs
    obtain ⟨ht, hh, hf, _⟩ := hq s.1 s.2.2 hn
    refine ⟨MovingBlockSymmetrization.admitted_append q.1 q.2.1 q.2.2
      (fun j => hlow _ (ht j)) hh hf, ?_⟩
    change HardScalar (n := n) (h := a.val.hardCount) (l := l)
      (Fin.append s.1 (Fin.append s.2.1 s.2.2))
    rw [hs]
    exact scalar_append s.1 s.2.2
  · exact (hn rfl).elim

end QG.Scalar.Binding.OccupiedOuterRead
