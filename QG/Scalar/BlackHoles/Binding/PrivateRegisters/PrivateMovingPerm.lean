import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingBridge
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingGraphPermutations

/-! Block permutations of the actual marked-code graph read. -/

noncomputable section

set_option maxHeartbeats 1600000

open Filter MeasureTheory QG.ScalarModel QG.Canonical.ReserveFibre QG.Canonical.MovingProduct
open QG.ScalarModel.BH hiding Base raw
open QG.Canonical.BindingRanges (shape)
open scoped Classical ENNReal

namespace QG.Scalar.Binding.PrivateMovingPerm

open PrivateSchedule (Schedule digits)
open MovingFillingFamilies (ActiveCell)
open MovingFieldGenerators (Base Ordered)
open MovingFieldBridge (physical shellMeasure)
open PrivateMovingCell
open PrivateMovingBridge
open MovingOrderedPermutations (occupationPermute atCount extract_orderedCoefficient_permute)
open MovingGraphPermutations hiding shellMeasure
open MovingBlockSymmetrization (orderedCoefficient blockPerm)
open private ae_occupation_iff from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
open private travelling_permute from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingGraphPermutations

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
    (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)

private theorem filling_permute (i : ℕ) (π : ∀ k : ℕ, Equiv.Perm (Fin k)) :
    ∀ᵐ q ∂occupationMeasure, MovingComplement.fillingWave (PrivateMovingCell.fill S hm a) i (occupationPermute π q) =
      MovingComplement.fillingWave (PrivateMovingCell.fill S hm a) i q := by
  apply ae_occupation_iff.mpr
  rintro ⟨l, σ⟩
  exact ((valid S hm a l i).2.1 (π l)).mono fun _ h => h σ

private theorem generatorRead_ordered_invariant
    (t : x.H.E) (i : MovingComplement.Index (digits S m))
    (travel : ∀ k : ℕ, Equiv.Perm (Fin k)) (hard : Equiv.Perm (Fin a.val.hardCount))
    (filling : ∀ l : ℕ, Equiv.Perm (Fin l)) (z : Ordered a.val → Base) :
    ∀ᵐ e ∂shellMeasure a.val,
      generatorRead S hm a t i
          (z e, occupationPermute travel e.1, e.2.1 ∘ hard, occupationPermute filling e.2.2) =
        generatorRead S hm a t i (z e, e) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (travelling_permute x t travel),
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (filling_permute S hm a i.1.1 filling))] with e ht hf
  change OccupationRead.read x t (occupationPermute travel e.1) = OccupationRead.read x t e.1 at ht
  change MovingComplement.fillingWave (PrivateMovingCell.fill S hm a) i.1.1 (occupationPermute filling e.2.2) =
    MovingComplement.fillingWave (PrivateMovingCell.fill S hm a) i.1.1 e.2.2 at hf
  simp only [generatorRead, ht, hf, (MovingHardGeometry.hardMeasure c a.val).permute,
    vacancyShape_perm, PrivateCellHard.hard_perm]

private theorem pairRead_graph_invariant
    (travel : ∀ k : ℕ, Equiv.Perm (Fin k)) (hard : Equiv.Perm (Fin a.val.hardCount))
    (filling : ∀ l : ℕ, Equiv.Perm (Fin l)) (v : pairGenerators S a) :
    (fun ze => pairRead S hm a v (graphPermute travel hard filling ze))
      =ᵐ[(bridge S hm a).graphMeasure] pairRead S hm a v := by
  let B := bridge S hm a
  have hR := measurable_pairRead S hm a v
  have hP : Measurable (graphPermute travel hard filling) :=
    measurable_id.prodMap (orderedPermuteShell_preserving travel hard filling).measurable
  change ∀ᵐ ze ∂B.graphMeasure,
    pairRead S hm a v (graphPermute travel hard filling ze) = pairRead S hm a v ze
  rw [← B.physicalLaw.map_eq]
  apply (ae_map_iff B.physicalLaw.measurable.aemeasurable
    (measurableSet_eq_fun (hR.comp hP) hR)).mpr
  exact generatorRead_ordered_invariant S hm a v.property.choose.1 v.property.choose.2
    travel hard filling (fun e => (physical c a.val e).1)

/-- The reindexed hard and marked filling generators give block symmetry on every section. -/
theorem graph_read_invariant
    (travel : ∀ k : ℕ, Equiv.Perm (Fin k)) (hard : Equiv.Perm (Fin a.val.hardCount))
    (filling : ∀ l : ℕ, Equiv.Perm (Fin l))
    (u : Lp (product S a).internal.E 2 (volume : Measure Base)) :
    let B := bridge S hm a
    Lp.compMeasurePreserving (graphPermute travel hard filling)
      (graphPermute_preserving_of_law B.physicalLaw travel hard filling
        (physicalBase_permute c travel hard filling)) (B.read u) = B.read u :=
  invariant_of_generators (localRead S hm a) (bridge S hm a).read (bridge S hm a).slices
    (bridge S hm a).ae_graph (pairGenerators S a) (dense_pairGenerators S a)
    (pairRead S hm a) (measurable_pairRead S hm a)
    (fun v => ae_of_all _ fun z => pairRead_ae S hm a v z)
    travel hard filling _ (pairRead_graph_invariant S hm a travel hard filling) u

private theorem components_permute {z : Cell} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (R : E →ₗ[ℂ] Lp ℂ 2 (shellMeasure z)) (v : E)
    {n l : ℕ} (t : Equiv.Perm (Fin n)) (h : Equiv.Perm (Fin z.hardCount))
    (f : Equiv.Perm (Fin l))
    (hinv : Lp.compMeasurePreserving (orderedPermuteShell (atCount t) h (atCount f))
      (orderedPermuteShell_preserving (atCount t) h (atCount f)) (R v) = R v) :
    ∀ᵐ k ∂volume, ∀ σ, orderedCoefficient (components z (R v) n l)
        (k ∘ blockPerm t h f) (σ ∘ blockPerm t h f) =
      orderedCoefficient (components z (R v) n l) k σ := by
  rcases z with ⟨j,s,o,k⟩
  cases o
  · exact extract_orderedCoefficient_permute (n := 8) R v t h f hinv
  · exact extract_orderedCoefficient_permute (n := 7) R v t h f hinv

/-- The new physical ordered coefficient is invariant under the same three block permutations. -/
theorem raw_permute (v : MovingCellCoefficients.State a.val c S.first (digits S m))
    {n l : ℕ} (t : Equiv.Perm (Fin n)) (h : Equiv.Perm (Fin a.val.hardCount))
    (f : Equiv.Perm (Fin l)) :
    ∀ᵐ k ∂volume, ∀ σ, orderedCoefficient (raw S hm a v n l)
        (k ∘ blockPerm t h f) (σ ∘ blockPerm t h f) =
      orderedCoefficient (raw S hm a v n l) k σ := by
  let B := bridge S hm a
  have he := ordered_invariant_of_graph B.physicalLaw (atCount t) h (atCount f)
    (physicalBase_permute c (atCount t) h (atCount f)) (coefficient_ae S hm a v)
    (graph_read_invariant S hm a (atCount t) h (atCount f) (MovingCellSections.curry x v))
  simpa only [raw, LinearMap.comp_apply] using
    components_permute (coefficient S hm a) v t h f he

end QG.Scalar.Binding.PrivateMovingPerm
