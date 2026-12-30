import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFieldBridge
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockRealization

/-! Assemble the physical ordered coefficients in the original Fock space. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base
open scoped ENNReal

set_option maxHeartbeats 1800000

namespace QG.Scalar.Binding.MovingPhysicalAttachment

open MovingFieldGenerators MovingFillingFamilies MovingBlockSymmetrization

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
  {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
  {first : ℕ} (hN : 0 < N (rowCell a))
  (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)

abbrev source := (product (first := first) x a hN).H

abbrev OrderedData := ∀ (v : (source (first := first) x a hN).E) (n l : ℕ),
  OrderedBlocks (movingBands c a.val.scale)
    (orderedCoefficient (MovingFieldBridge.raw x F a hN hmargin v n l))

theorem admissible (hordered : OrderedData (first := first) x F a hN hmargin)
    (v : (source (first := first) x a hN).E) :
    AdmissibleOccupations (movingBands c a.val.scale) (MovingFieldBridge.raw x F a hN hmargin v) :=
  ⟨hordered v, (MovingFieldBridge.raw_mass_hasSum x F a hN hmargin v).summable⟩

/-- The full Fock isometry once the exact block admissibility is supplied. -/
def attach (hordered : OrderedData (first := first) x F a hN hmargin) :
    Iso (source (first := first) x a hN) x.H :=
  attachOccupationsIso x.F (movingBands_disjoint c a.val.scale)
    (MovingFieldBridge.raw x F a hN hmargin) (admissible x F a hN hmargin hordered)
    (fun v => (MovingFieldBridge.raw_mass_hasSum x F a hN hmargin v).tsum_eq)

theorem attach_ordered (hordered : OrderedData (first := first) x F a hN hmargin)
    (v : (source (first := first) x a hN).E) {n l : ℕ} :
    ∀ᵐ q : Shell n × Shell a.val.hardCount × Shell l
      ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)),
      (∀ j, frequency c (q.1 j) ∈ Body.low a.val.scale) →
      (∀ j, frequency c (q.2.1 j) ∈ Body.hardBand a.val.scale \ Body.low a.val.scale) →
      (∀ j, frequency c (q.2.2 j) ∉ Body.low a.val.scale ∪ Body.hardBand a.val.scale) →
      ∀ t : Spins n, ∀ f : Spins l,
      (symmetrization n a.val.hardCount l : ℂ) *
        x.F.wave (n + (a.val.hardCount + l)) (attach x F a hN hmargin hordered v)
          (Fin.append q.1 (Fin.append q.2.1 q.2.2))
          (Fin.append t (Fin.append (fun _ => sc) f)) =
      (MovingFieldBridge.bridge (first := first) x F a hN hmargin).read
        (MovingCellSections.curry x v) (MovingFieldBridge.physical c a.val (⟨n,q.1,t⟩,q.2.1,⟨l,q.2.2,f⟩)) := by
  have hr := attachOccupationsIso_append (K := source (first := first) x a hN) x.F
    (n := n) (l := l) (movingBands_disjoint c a.val.scale)
    (MovingFieldBridge.raw (first := first) x F a hN hmargin)
    (admissible (first := first) x F a hN hmargin hordered)
    (fun u => (MovingFieldBridge.raw_mass_hasSum (first := first) x F a hN hmargin u).tsum_eq) v
  have hs := ae_all_iff.mpr fun t : Spins n => ae_all_iff.mpr fun f : Spins l =>
    MovingFieldBridge.raw_ae (first := first) x F a hN hmargin v t f
  filter_upwards [hr, hs] with q hq hraw ht hh hf t f
  exact (hq ht hh hf t f).trans (hraw t f)

private def orderedRead (hordered : OrderedData (first := first) x F a hN hmargin)
    (v : (source (first := first) x a hN).E) (e : Ordered a.val) : ℂ :=
  let t := e.1
  let h := e.2.1
  let q := e.2.2
  (symmetrization t.1 a.val.hardCount q.1 : ℂ) *
    x.F.wave (t.1 + (a.val.hardCount + q.1)) (attach x F a hN hmargin hordered v)
      (Fin.append t.2.1 (Fin.append h q.2.1)) (Fin.append t.2.2 (Fin.append (fun _ => sc) q.2.2))

/-- The literal physical field identity of the frozen moving row. The
frequency disjointness is applied only at the scale of this cell. -/
theorem physical (hordered : OrderedData (first := first) x F a hN hmargin)
    (hband : Disjoint (Body.hardBand a.val.scale) (Body.low a.val.scale))
    (v : (source (first := first) x a hN).E) :
    ∀ᵐ z : Base ∂volume, ∀ hz : a.val.fibreDomain first z.1 z.2,
      ∀ᵐ e ∂occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2),
        let X := product (first := first) x a hN
        let K := MovingPhysicalFibre.fibre x F a hN hz hmargin
        a.val.enlarged z.1 z.2 e.1.1 e.1.2.1 c →
        (∀ j, frequency c (e.2.1 j) ∈ Body.hardBand a.val.scale) →
        (∀ j, frequency c (e.2.2.2.1 j) ∉ Body.low a.val.scale ∪ Body.hardBand a.val.scale) →
        orderedRead x F a hN hmargin hordered v e =
          a.val.phase b.b z.1 * K.read (K.transfer (X.fibre v z.1 z.2)) e := by
  let B := MovingFieldBridge.bridge (first := first) x F a hN hmargin
  let u := MovingCellSections.curry x v
  let g := B.read u
  let P (ze : Base × Ordered a.val) : Prop :=
    (∀ j, frequency c (ze.2.1.2.1 j) ∈ Body.low a.val.scale) →
    (∀ j, frequency c (ze.2.2.1 j) ∈ Body.hardBand a.val.scale) →
    (∀ j, frequency c (ze.2.2.2.2.1 j) ∉ Body.low a.val.scale ∪ Body.hardBand a.val.scale) →
    orderedRead x F a hN hmargin hordered v ze.2 = g ze
  have ho : ∀ᵐ e ∂MovingFieldBridge.shellMeasure a.val, P (MovingFieldBridge.physical c a.val e) := by
    apply (MovingFieldBridge.ae_shell_iff (a := a.val)).mpr
    intro n l t f
    filter_upwards [attach_ordered x F a hN hmargin hordered v (n := n) (l := l)] with q hq
    intro ht hh hf
    exact hq ht (fun j => ⟨hh j, Set.disjoint_left.mp hband (hh j)⟩) hf t f
  have hg : ∀ᵐ ze ∂B.graphMeasure, P ze := by
    rw [← B.physicalLaw.map_eq]
    exact (MovingFieldBridge.physical_measurableEmbedding (c := c) a.val).ae_map_iff.mpr ho
  filter_upwards [B.ae_fibres hg, B.slices u, MovingSectionSupport.product_fibre_ae x hN v]
    with z hp hs hX hz
  let K := MovingPhysicalFibre.fibre x F a hN hz hmargin
  have hscalar := Lp.coeFn_smul (a.val.phase b.b z.1) (K.read (K.transfer (u z)))
  filter_upwards [hp, hs, hscalar] with e he hsl hsc
  dsimp only
  intro ht hh hf
  have hread : g (z,e) = (a.val.phase b.b z.1 • K.read (K.transfer (u z))) e := by
    exact hsl.trans (by rw [localRead, dite_eq_left hz]; rfl)
  change orderedRead x F a hN hmargin hordered v e =
    a.val.phase b.b z.1 * K.read (K.transfer ((product (first := first) x a hN).fibre v z.1 z.2)) e
  have htravel (j : Fin e.1.1) : frequency c (e.1.2.1 j) ∈ Body.low a.val.scale :=
    (ht.2.2.2.2.2.2 j).1
  have h₁ : orderedRead x F a hN hmargin hordered v e = g (z,e) := he htravel hh hf
  have h₂ : g (z,e) = a.val.phase b.b z.1 * K.read (K.transfer (u z)) e :=
    hread.trans (hsc.trans (by rw [Pi.smul_apply, smul_eq_mul]))
  exact h₁.trans (h₂.trans (congrArg (fun w => a.val.phase b.b z.1 * K.read (K.transfer w) e) hX.symm))

end QG.Scalar.Binding.MovingPhysicalAttachment
