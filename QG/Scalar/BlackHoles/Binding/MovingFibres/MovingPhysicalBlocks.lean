import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalSupport
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingGraphPermutations
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingGraphScreens

/-! The ordered block laws for the actual physical graph coefficients. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base
open scoped ENNReal

set_option maxHeartbeats 1000000

namespace QG.Scalar.Binding.MovingPhysicalBlocks

open MovingFillingFamilies MovingBlockSymmetrization MovingFieldGenerators MovingFieldBridge
open private appendBlocks appendMeasurableEquiv appendBlocks_preserving
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
  {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
  {first : ℕ} (hN : 0 < N (rowCell a))
  (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)

theorem graph_support (v : MovingCellCoefficients.State a.val c first (N (rowCell a))) :
    ∀ᵐ e ∂shellMeasure a.val,
      (bridge (first := first) x F a hN hmargin).read (MovingCellSections.curry x v)
          (physical c a.val e) ≠ 0 →
      MovingPhysicalSupport.SupportData F a c first (physical c a.val e).1 e := by
  let B := bridge (first := first) x F a hN hmargin
  let u := MovingCellSections.curry x v
  let P (ze : Base × Ordered a.val) : Prop :=
    B.read u ze ≠ 0 → MovingPhysicalSupport.SupportData F a c first ze.1 ze.2
  refine B.physicalLaw.quasiMeasurePreserving.ae (p := P) ?_
  apply B.ae_graph
  · exact ((measurableSet_eq_fun (Lp.stronglyMeasurable (B.read u)).measurable
        measurable_const).compl.imp (MovingPhysicalSupport.supportData_measurable F a c first))
  · filter_upwards [B.slices u, MovingPhysicalSupport.localRead_supportData F a x hN hmargin v] with z hz hs
    filter_upwards [hz, hs] with e he hse hn
    exact hse (he ▸ hn)

theorem raw_support (h10 : 10 ≤ a.val.scaleIndex)
    (v : MovingCellCoefficients.State a.val c first (N (rowCell a))) (n l : ℕ) :
    ∀ᵐ k ∂volume, ∀ σ,
      orderedCoefficient (raw x F a hN hmargin v n l) k σ ≠ 0 →
      Admitted (movingBands c a.val.scale) k ∧ HardScalar (n := n) (h := a.val.hardCount) (l := l) σ := by
  let E := appendMeasurableEquiv n a.val.hardCount l
  have hmap := (appendBlocks_preserving n a.val.hardCount l).map_eq
  change Measure.map E _ = volume at hmap
  rw [← hmap, E.measurableEmbedding.ae_map_iff]
  have hs := (ae_shell_iff (a := a.val)).mp (graph_support x F a hN hmargin v) n l
  filter_upwards [ae_all_iff.mpr fun t : Spins n => ae_all_iff.mpr fun f : Spins l =>
    (raw_ae x F a hN hmargin v t f).and (hs t f)] with k hk σ hn
  obtain ⟨s, rfl⟩ := (appendBlocks n a.val.hardCount l).surjective σ
  change orderedCoefficient (raw x F a hN hmargin v n l)
    (appendBlocks n a.val.hardCount l k) (appendBlocks n a.val.hardCount l s) ≠ 0 at hn
  simp only [orderedCoefficient, Equiv.symm_apply_apply] at hn
  split at hn
  · rename_i hh
    let e : Ordered a.val := (⟨n,k.1,s.1⟩, k.2.1, ⟨l,k.2.2,s.2.2⟩)
    have hdata := (hk s.1 s.2.2).2 (fun he => hn ((hk s.1 s.2.2).1.trans he))
    have hfull : MovingPhysicalSupport.Support F a c first (physical c a.val e).1 e :=
      hdata.support F a h10 rfl
    have he : appendBlocks n a.val.hardCount l s = MovingPhysicalSupport.SpinString a e := by
      change Fin.append s.1 (Fin.append s.2.1 s.2.2) =
        Fin.append s.1 (Fin.append (fun _ => sc) s.2.2)
      rw [hh]
    rw [he]
    exact ⟨hfull.admitted, hfull.hardScalar⟩
  · exact (hn rfl).elim

theorem raw_permute (v : MovingCellCoefficients.State a.val c first (N (rowCell a)))
    {n l : ℕ} (t : Equiv.Perm (Fin n)) (h : Equiv.Perm (Fin a.val.hardCount)) (f : Equiv.Perm (Fin l)) :
    ∀ᵐ k ∂volume, ∀ σ, orderedCoefficient (raw x F a hN hmargin v n l)
        (k ∘ blockPerm t h f) (σ ∘ blockPerm t h f) =
      orderedCoefficient (raw x F a hN hmargin v n l) k σ := by
  let B := bridge (first := first) x F a hN hmargin
  open MovingOrderedPermutations MovingGraphPermutations in
  have hi := physical_read_invariant x F a hN hmargin B.physicalLaw B.read B.slices
    B.ae_graph (atCount t) h (atCount f) (MovingCellSections.curry x v)
  open MovingOrderedPermutations MovingGraphPermutations in
  have he := ordered_invariant_of_graph B.physicalLaw (atCount t) h (atCount f)
    (physicalBase_permute c (atCount t) h (atCount f)) (coefficient_ae x F a hN hmargin v) hi
  rcases a with ⟨⟨j,s,o,k⟩,ha⟩
  cases o
  · exact MovingOrderedPermutations.extract_orderedCoefficient_permute (coefficient x F _ hN hmargin) v t h f he
  · exact MovingOrderedPermutations.extract_orderedCoefficient_permute (coefficient x F _ hN hmargin) v t h f he

theorem raw_blocks (h10 : 10 ≤ a.val.scaleIndex)
    (v : MovingCellCoefficients.State a.val c first (N (rowCell a))) (n l : ℕ) :
    OrderedBlocks (movingBands c a.val.scale)
      (orderedCoefficient (raw x F a hN hmargin v n l)) :=
  ⟨MovingGraphScreens.raw_ordered x F a hN hmargin v,
    raw_support x F a hN hmargin h10 v n l,
    raw_permute x F a hN hmargin v⟩

end QG.Scalar.Binding.MovingPhysicalBlocks
