import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedBaseCut
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingRowSet
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentMomentum
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachedSupport

/-! The moving-cell base indicator on the actual assembled Fock attachment. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.MovingProduct
open QG.ScalarModel.BH hiding Base
open scoped Classical ENNReal

namespace QG.Scalar.Binding.OccupiedAttachedCut

open MovingCellCoefficients (State)
open MovingFieldGenerators (Base Ordered)
open MovingFillingFamilies
open MovingFieldBridge (ae_shell_iff raw_ae)
open MovingPhysicalSupport (Momenta SpinString Support)
open MovingBlockSymmetrization (orderedCoefficient assemble occupationSector OccupationCoefficients Counts)
open MovingDigitSupply (digits digits_pos)
open private Pack shellBase graph_ordered_support from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachedSupport
open private appendBlocks appendBlocks_preserving appendMeasurableEquiv
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
open private piece from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOccupationAssembly

set_option maxHeartbeats 1800000

private abbrev BranchLink {c : Constants} {b : Radius} {p : Body.Calibration b}
    {C τ : ℝ} {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
    (first : ℕ) (Z : Set Base) (event : ∀ d, Shell d → Spins d → Prop) :=
  ∀ (n l : ℕ) (q : Shell n × Shell a.val.hardCount × Shell l) (t : Spins n) (f : Spins l),
    let e : Ordered a.val := (⟨n,q.1,t⟩,q.2.1,⟨l,q.2.2,f⟩)
    Support F a c first (shellBase a c e) e →
      (event (n + (a.val.hardCount + l)) (Momenta a e) (SpinString a e) ↔
        (Body.energy c q.2.1, Body.momentum c q.2.1 + Body.momentum c q.2.2) ∈ Z)

section Active

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
  {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
  {first : ℕ} (hN : 0 < N (rowCell a))
  (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)

private theorem ordered_cut (h10 : 10 ≤ a.val.scaleIndex) {Z : Set Base} (hZ : MeasurableSet Z)
    {event : ∀ d, Shell d → Spins d → Prop} (hlink : BranchLink (c := c) F a first Z event)
    (v : State a.val c first (N (rowCell a))) (n l : ℕ) :
    ∀ᵐ k : Shell (n + (a.val.hardCount + l)) ∂volume, ∀ σ,
      orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin (OccupiedBaseCut.input hZ v) n l) k σ =
        if event (n + (a.val.hardCount + l)) k σ
          then orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin v n l) k σ else 0 := by
  let E := appendMeasurableEquiv n a.val.hardCount l
  have hmap := (appendBlocks_preserving n a.val.hardCount l).map_eq
  change Measure.map E _ = volume at hmap
  rw [← hmap, E.measurableEmbedding.ae_map_iff]
  have hs := (ae_shell_iff (a := a.val)).mp
    (graph_ordered_support x F a hN hmargin (Or.inr h10) v) n l
  filter_upwards [OccupiedBaseCut.raw_cut x F a hN hmargin hZ v n l,
    ae_all_iff.mpr fun t : Spins n => ae_all_iff.mpr fun f : Spins l =>
      (raw_ae x F a hN hmargin v t f).and (hs t f)] with q hq hsup σ
  obtain ⟨s,rfl⟩ := (appendBlocks n a.val.hardCount l).surjective σ
  change orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin (OccupiedBaseCut.input hZ v) n l)
    (appendBlocks n a.val.hardCount l q) (appendBlocks n a.val.hardCount l s) =
      if event (n + (a.val.hardCount + l))
          (appendBlocks n a.val.hardCount l q) (appendBlocks n a.val.hardCount l s)
        then orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin v n l)
          (appendBlocks n a.val.hardCount l q) (appendBlocks n a.val.hardCount l s) else 0
  simp only [orderedCoefficient, Equiv.symm_apply_apply]
  by_cases hh : s.2.1 = fun _ => sc
  · simp only [ite_eq_left hh]
    by_cases hn : MovingFieldBridge.raw x F a hN hmargin v n l q s.1 s.2.2 ≠ 0
    · let e := Pack a n l q s.1 s.2.2
      have hsupport : Support F a c first (shellBase a c e) e :=
        (hsup s.1 s.2.2).2 (fun hzero => hn ((hsup s.1 s.2.2).1.trans hzero))
      have he : appendBlocks n a.val.hardCount l s = SpinString a e := by
        change Fin.append s.1 (Fin.append s.2.1 s.2.2) =
          Fin.append s.1 (Fin.append (fun _ => sc) s.2.2)
        rw [hh]
      have hχ : event (n + (a.val.hardCount + l))
          (appendBlocks n a.val.hardCount l q) (SpinString a e) ↔
          (Body.energy c q.2.1, Body.momentum c q.2.1 + Body.momentum c q.2.2) ∈ Z :=
        hlink n l q s.1 s.2.2 hsupport
      rw [he, hχ]
      exact hq s.1 s.2.2
    · have hzero := not_ne_iff.mp hn
      simpa only [hzero, ite_self] using hq s.1 s.2.2
  · simp only [ite_eq_right hh, ite_self]

end Active

private theorem assemble_cut {event : ∀ d, Shell d → Spins d → Prop}
    (hperm : ∀ d (k : Shell d) (σ : Spins d) (π : Equiv.Perm (Fin d)),
      event d (k ∘ π) (σ ∘ π) ↔ event d k σ)
    {n h l : ℕ} {u w : Sector (n + (h + l))}
    (he : ∀ᵐ k : Shell (n + (h + l)) ∂volume, ∀ σ,
      w k σ = if event (n + (h + l)) k σ then u k σ else 0) :
    ∀ᵐ k : Shell (n + (h + l)) ∂volume, ∀ σ,
      assemble w k σ = if event (n + (h + l)) k σ then assemble u k σ else 0 := by
  have hp (π : Equiv.Perm (Fin (n + (h + l)))) :=
    (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae he
  filter_upwards [ae_all_iff.mpr hp] with k hk σ
  have hπ (π : Equiv.Perm (Fin (n + (h + l)))) :
      w (k ∘ π) (σ ∘ π) = if event (n + (h + l)) k σ then u (k ∘ π) (σ ∘ π) else 0 := by
    simpa only [hperm (n + (h + l)) k σ π] using hk π (σ ∘ π)
  by_cases h : event (n + (h + l)) k σ
  · simp only [MovingBlockSymmetrization.assemble, symmetrize, Pi.smul_apply, hπ, ite_eq_left h]
  · simp only [MovingBlockSymmetrization.assemble, symmetrize, Pi.smul_apply, hπ, ite_eq_right h, Finset.sum_const_zero,
      zero_div, smul_zero]

private theorem occupationSector_cut {event : ∀ d, Shell d → Spins d → Prop}
    (hperm : ∀ d (k : Shell d) (σ : Spins d) (π : Equiv.Perm (Fin d)),
      event d (k ∘ π) (σ ∘ π) ↔ event d k σ)
    {h : ℕ} {g f : OccupationCoefficients h}
    (he : ∀ n l, ∀ᵐ k : Shell (n + (h + l)) ∂volume, ∀ σ,
      orderedCoefficient (f n l) k σ =
        if event (n + (h + l)) k σ then orderedCoefficient (g n l) k σ else 0)
    (d : ℕ) : ∀ᵐ k : Shell d ∂volume, ∀ σ,
      occupationSector f d k σ = if event d k σ then occupationSector g d k σ else 0 := by
  have hp (q : Counts h d) : ∀ᵐ k : Shell d ∂volume, ∀ σ,
      piece f q k σ = if event d k σ then piece g q k σ else 0 := by
    rcases q with ⟨⟨n,l⟩,rfl⟩
    exact assemble_cut hperm (he n l)
  filter_upwards [ae_all_iff.mpr hp] with k hk σ
  by_cases h : event d k σ
  · simp only [occupationSector, Finset.sum_apply, hk, ite_eq_left h]
  · simp only [occupationSector, Finset.sum_apply, hk, ite_eq_right h, Finset.sum_const_zero]

private theorem attach_cut {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b}
    {C τ : ℝ} {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
    {first : ℕ} (hN : 0 < N (rowCell a))
    (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)
    (h10 : 10 ≤ a.val.scaleIndex)
    (ho : MovingPhysicalAttachment.OrderedData (first := first) x F a hN hmargin)
    {Z : Set Base} (hZ : MeasurableSet Z) (T : Op x.H) (event : ∀ d, Shell d → Spins d → Prop)
    (hperm : ∀ d (k : Shell d) (σ : Spins d) (π : Equiv.Perm (Fin d)),
      event d (k ∘ π) (σ ∘ π) ↔ event d k σ)
    (hT : ∀ (u : x.H.E) (d : ℕ), ∀ᵐ k : Shell d ∂volume, ∀ σ,
      x.F.wave d (T u) k σ = if event d k σ then x.F.wave d u k σ else 0)
    (hlink : BranchLink (c := c) F a first Z event) (v : State a.val c first (N (rowCell a))) :
    MovingPhysicalAttachment.attach x F a hN hmargin ho (OccupiedBaseCut.input hZ v) =
      T (MovingPhysicalAttachment.attach x F a hN hmargin ho v) := by
  let w := MovingPhysicalAttachment.attach x F a hN hmargin ho v
  let w' := MovingPhysicalAttachment.attach x F a hN hmargin ho (OccupiedBaseCut.input hZ v)
  change w' = T w
  apply (RowTableSpectrum.sectors x).ext
  intro d
  change x.F.wave d w' =ᵐ[volume] x.F.wave d (T w)
  have hL : x.F.wave d w =ᵐ[volume] occupationSector (MovingFieldBridge.raw x F a hN hmargin v) d :=
    MovingBlockSymmetrization.attachOccupations_wave x.F
      (MovingBlockSymmetrization.movingBands_disjoint c a.val.scale)
      (MovingPhysicalAttachment.admissible x F a hN hmargin ho v) d
  have hR : x.F.wave d w' =ᵐ[volume]
      occupationSector (MovingFieldBridge.raw x F a hN hmargin (OccupiedBaseCut.input hZ v)) d :=
    MovingBlockSymmetrization.attachOccupations_wave x.F
      (MovingBlockSymmetrization.movingBands_disjoint c a.val.scale)
      (MovingPhysicalAttachment.admissible x F a hN hmargin ho (OccupiedBaseCut.input hZ v)) d
  have hp := occupationSector_cut hperm (ordered_cut x F a hN hmargin h10 hZ hlink v) d
  filter_upwards [hL, hR, hp, hT w d] with k h₁ h₂ h₃ h₄
  funext σ
  rw [h₂, h₃ σ, h₄ σ, h₁]

/-- A physical shell event that reads the base cut on supported ordered
branches intertwines it with the concrete moving-row attachment. -/
theorem attachment_cut {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b}
    {C τ : ℝ} {first : ℕ} (D : MovingRowSet.Supply p first C τ) (a : Cell)
    (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty)
    {Z : Set Base} (hZ : MeasurableSet Z) (T : Op x.H) (event : ∀ d, Shell d → Spins d → Prop)
    (hperm : ∀ d (k : Shell d) (σ : Spins d) (π : Equiv.Perm (Fin d)),
      event d (k ∘ π) (σ ∘ π) ↔ event d k σ)
    (hT : ∀ (u : x.H.E) (d : ℕ), ∀ᵐ k : Shell d ∂volume, ∀ σ,
      x.F.wave d (T u) k σ = if event d k σ then x.F.wave d u k σ else 0)
    (hlink :
      let A : ActiveCell a.scaleIndex := ⟨a,rfl,hband⟩
      ∀ (n l : ℕ) (q : Shell n × Shell a.hardCount × Shell l) (t : Spins n) (f : Spins l),
        let e : Ordered a := (⟨n,q.1,t⟩,q.2.1,⟨l,q.2.2,f⟩)
        Support (D.family a.scaleIndex hfirst) A c first (shellBase A c e) e →
          (event (n + (a.hardCount + l)) (Momenta A e) (SpinString A e) ↔
            (Body.energy c q.2.1, Body.momentum c q.2.1 + Body.momentum c q.2.2) ∈ Z))
    (v : State a c first (digits a.scaleIndex)) :
    MovingRowSet.attachment x D a (OccupiedBaseCut.input hZ v) =
      T (MovingRowSet.attachment x D a v) := by
  have ha : first ≤ a.scaleIndex ∧ a.band.Nonempty := ⟨hfirst,hband⟩
  simp only [MovingRowSet.attachment, dite_eq_left ha]
  let A : ActiveCell a.scaleIndex := ⟨a,rfl,hband⟩
  let F := D.family a.scaleIndex hfirst
  let margin := D.margin a hfirst
  have h10 := D.start.trans hfirst
  let ordered := MovingPhysicalBlocks.raw_blocks (first := first) x F A (digits_pos _) margin h10
  exact attach_cut x F A (digits_pos _) margin h10 ordered hZ T event hperm hT hlink v

end QG.Scalar.Binding.OccupiedAttachedCut
