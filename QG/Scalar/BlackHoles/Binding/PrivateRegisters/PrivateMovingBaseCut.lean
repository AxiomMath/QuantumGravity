import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingSupport
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedRowCuts

/-! Base indicators on the attached marked moving cell. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base raw
open scoped Classical ENNReal

namespace QG.Scalar.Binding.PrivateMovingBaseCut

open MovingCellCoefficients (State)
open MovingFieldGenerators (Base Ordered)
open MovingFillingFamilies (ActiveCell)
open MovingFieldBridge (physical ae_shell_iff)
open MovingPhysicalSupport (Momenta SpinString)
open MovingBlockSymmetrization (orderedCoefficient occupationSector AdmissibleOccupations
  attachOccupations attachOccupations_wave movingBands movingBands_disjoint)
open OccupiedBaseCut (input curry_input)
open PrivateSchedule (Schedule digits)
open PrivateMovingCell (product)
open PrivateMovingBridge (bridge raw raw_ae)
open PrivateMovingSupport (Support graph_ordered_support)
open private occupationSector_cut from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedAttachedCut
open private appendBlocks appendBlocks_preserving appendMeasurableEquiv
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization

set_option maxHeartbeats 1800000

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
    (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)

/-- On every supported ordered branch the shell event reads the indicated base region. -/
abbrev BranchLink (Z : Set Base) (event : ∀ d, Shell d → Spins d → Prop) :=
  ∀ (n l : ℕ) (q : Shell n × Shell a.val.hardCount × Shell l) (t : Spins n) (f : Spins l),
    let e : Ordered a.val := (⟨n,q.1,t⟩,q.2.1,⟨l,q.2.2,f⟩)
    Support S hm a (physical c a.val e).1 e →
      (event (n + (a.val.hardCount + l)) (Momenta a e) (SpinString a e) ↔
        (Body.energy c q.2.1, Body.momentum c q.2.1 + Body.momentum c q.2.2) ∈ Z)

/-- The active graph read carries the same base event as the input section. -/
theorem graph_read_cut {Z : Set Base} (hZ : MeasurableSet Z)
    (v : State a.val c S.first (digits S m)) :
    let B := bridge S hm a
    ∀ᵐ ze ∂B.graphMeasure,
      B.read (MovingCellSections.curry x (input hZ v)) ze =
        if ze.1 ∈ Z then B.read (MovingCellSections.curry x v) ze else 0 := by
  let X := product S a
  let B := bridge S hm a
  let u : Lp X.internal.E 2 (volume : Measure Base) := MovingCellSections.curry x v
  let w : Lp X.internal.E 2 (volume : Measure Base) := MovingCellSections.curry x (input hZ v)
  let g (ze : Base × Ordered a.val) := if ze.1 ∈ Z then B.read u ze else 0
  have hg : Measurable g :=
    Measurable.ite (measurable_fst hZ)
      (Lp.stronglyMeasurable (B.read u)).measurable measurable_const
  change ∀ᵐ ze ∂B.graphMeasure, B.read w ze = g ze
  apply B.ae_graph (measurableSet_eq_fun (Lp.stronglyMeasurable (B.read w)).measurable hg)
  filter_upwards [B.slices u, B.slices w, curry_input x hZ v] with z hu hw hz
  change w z = (if z ∈ Z then u z else 0) at hz
  by_cases h : z ∈ Z
  · rw [ite_eq_left h] at hz
    filter_upwards [hu, hw] with e h₁ h₂
    change B.read w (z,e) = if z ∈ Z then B.read u (z,e) else 0
    rw [ite_eq_left h, h₂, hz, ← h₁]
  · rw [ite_eq_right h] at hz
    filter_upwards [hw, Lp.coeFn_zero ℂ 2 (occupationMeasure.prod
      ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2))] with e h₂ hzero
    change B.read w (z,e) = if z ∈ Z then B.read u (z,e) else 0
    rw [ite_eq_right h, h₂, hz, map_zero]
    exact hzero

/-- The physical branch sees the hard energy and the hard-plus-filling momentum. -/
theorem raw_cut {Z : Set Base} (hZ : MeasurableSet Z)
    (v : State a.val c S.first (digits S m)) (n l : ℕ) :
    ∀ᵐ q : Shell n × Shell a.val.hardCount × Shell l
        ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)),
      ∀ t : Spins n, ∀ f : Spins l,
        raw S hm a (input hZ v) n l q t f =
          if (Body.energy c q.2.1, Body.momentum c q.2.1 + Body.momentum c q.2.2) ∈ Z
            then raw S hm a v n l q t f else 0 := by
  let B := bridge S hm a
  have hg := B.physicalLaw.quasiMeasurePreserving.ae (graph_read_cut S hm a hZ v)
  have hbranch := (ae_shell_iff (a := a.val)).mp hg n l
  apply ae_all_iff.mpr
  intro t
  apply ae_all_iff.mpr
  intro f
  filter_upwards [hbranch t f, raw_ae S hm a (input hZ v) t f,
    raw_ae S hm a v t f] with q hq hL hR
  let e : Ordered a.val := (⟨n,q.1,t⟩,q.2.1,⟨l,q.2.2,f⟩)
  change B.read (MovingCellSections.curry x (input hZ v)) (physical c a.val e) =
    if (Body.energy c q.2.1, Body.momentum c q.2.1 + Body.momentum c q.2.2) ∈ Z
      then B.read (MovingCellSections.curry x v) (physical c a.val e) else 0 at hq
  exact hL.trans (hq.trans (congrArg
    (fun y => if (Body.energy c q.2.1, Body.momentum c q.2.1 + Body.momentum c q.2.2) ∈ Z then y else 0)
    hR.symm))

private theorem ordered_cut {Z : Set Base} (hZ : MeasurableSet Z)
    {event : ∀ d, Shell d → Spins d → Prop} (hlink : BranchLink S hm a Z event)
    (v : State a.val c S.first (digits S m)) (n l : ℕ) :
    ∀ᵐ k : Shell (n + (a.val.hardCount + l)) ∂volume, ∀ σ,
      orderedCoefficient (raw S hm a (OccupiedBaseCut.input hZ v) n l) k σ =
        if event (n + (a.val.hardCount + l)) k σ
          then orderedCoefficient (raw S hm a v n l) k σ else 0 := by
  let E := appendMeasurableEquiv n a.val.hardCount l
  have hmap := (appendBlocks_preserving n a.val.hardCount l).map_eq
  change Measure.map E _ = volume at hmap
  rw [← hmap, E.measurableEmbedding.ae_map_iff]
  have hs := (ae_shell_iff (a := a.val)).mp
    (graph_ordered_support S hm a v) n l
  filter_upwards [raw_cut S hm a hZ v n l,
    ae_all_iff.mpr fun t : Spins n => ae_all_iff.mpr fun f : Spins l =>
      (raw_ae S hm a v t f).and (hs t f)] with q hq hsup σ
  obtain ⟨s,rfl⟩ := (appendBlocks n a.val.hardCount l).surjective σ
  change orderedCoefficient (raw S hm a (OccupiedBaseCut.input hZ v) n l)
    (appendBlocks n a.val.hardCount l q) (appendBlocks n a.val.hardCount l s) =
      if event (n + (a.val.hardCount + l))
          (appendBlocks n a.val.hardCount l q) (appendBlocks n a.val.hardCount l s)
        then orderedCoefficient (raw S hm a v n l)
          (appendBlocks n a.val.hardCount l q) (appendBlocks n a.val.hardCount l s) else 0
  simp only [orderedCoefficient, Equiv.symm_apply_apply]
  by_cases hh : s.2.1 = fun _ => sc
  · simp only [ite_eq_left hh]
    by_cases hn : raw S hm a v n l q s.1 s.2.2 ≠ 0
    · let e : Ordered a.val := (⟨n,q.1,s.1⟩,q.2.1,⟨l,q.2.2,s.2.2⟩)
      have hsupport : Support S hm a (physical c a.val e).1 e :=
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

/-- A permutation-invariant physical event that reads the base cut on the
support of the ordered coefficient intertwines the actual attachment. -/
theorem attach_cut {Z : Set Base} (hZ : MeasurableSet Z) (T : Op x.H)
    (event : ∀ d, Shell d → Spins d → Prop)
    (hperm : ∀ d (k : Shell d) (σ : Spins d) (π : Equiv.Perm (Fin d)),
      event d (k ∘ π) (σ ∘ π) ↔ event d k σ)
    (hT : ∀ (u : x.H.E) (d : ℕ), ∀ᵐ k : Shell d ∂volume, ∀ σ,
      x.F.wave d (T u) k σ = if event d k σ then x.F.wave d u k σ else 0)
    (hlink : BranchLink S hm a Z event)
    (v : State a.val c S.first (digits S m))
    (hg : AdmissibleOccupations (movingBands c a.val.scale) (raw S hm a v))
    (hg' : AdmissibleOccupations (movingBands c a.val.scale) (raw S hm a (input hZ v))) :
    attachOccupations x.F (movingBands_disjoint c a.val.scale) hg' =
      T (attachOccupations x.F (movingBands_disjoint c a.val.scale) hg) := by
  let w := attachOccupations x.F (movingBands_disjoint c a.val.scale) hg
  let w' := attachOccupations x.F (movingBands_disjoint c a.val.scale) hg'
  change w' = T w
  apply (RowTableSpectrum.sectors x).ext
  intro d
  change x.F.wave d w' =ᵐ[volume] x.F.wave d (T w)
  have hL : x.F.wave d w =ᵐ[volume] occupationSector (raw S hm a v) d :=
    attachOccupations_wave x.F (movingBands_disjoint c a.val.scale) hg d
  have hR : x.F.wave d w' =ᵐ[volume] occupationSector (raw S hm a (input hZ v)) d :=
    attachOccupations_wave x.F (movingBands_disjoint c a.val.scale) hg' d
  have hp := occupationSector_cut hperm (ordered_cut S hm a hZ hlink v) d
  filter_upwards [hL, hR, hp, hT w d] with k h₁ h₂ h₃ h₄
  funext σ
  rw [h₂, h₃ σ, h₄ σ, h₁]

end QG.Scalar.Binding.PrivateMovingBaseCut
