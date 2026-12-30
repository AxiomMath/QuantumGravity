import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingSection
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingScreens
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingPerm
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingWhole

/-! The very same shifted singlets and quotient profiles, attached in
the original Fock space and evaluated on each physical recoil fibre. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base raw
open QG.Canonical.BindingRanges (rowSpan)
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Binding.PrivateMovingAttachment

open MovingBlockSymmetrization
open MovingFillingFamilies (ActiveCell)
open MovingCellCoefficients (State)
open MovingFieldGenerators (Base Ordered)
open MovingFieldBridge (physical ae_shell_iff)
open PrivateSchedule (Schedule digits positive)
open PrivateMovingCell (product large localRead fibre)
open PrivateMovingBridge (bridge raw raw_ae raw_mass_hasSum)

set_option maxHeartbeats 1000000

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
    (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)
    (v : State a.val c S.first (digits S m))

theorem admissible :
    AdmissibleOccupations (movingBands c a.val.scale) (raw S hm a v) := by
  refine ⟨fun n l => ⟨PrivateMovingScreens.raw_ordered S hm a v n l, ?_,
    PrivateMovingPerm.raw_permute S hm a v⟩, (raw_mass_hasSum S hm a v).summable⟩
  filter_upwards [PrivateMovingSupport.coefficient_support S hm a v n l] with k hk σ hn
  obtain ⟨q,t,f,rfl,rfl,hs⟩ := hk σ hn
  exact ⟨hs.admitted,hs.hardScalar⟩

/-- All occupation counts and all spin and quotient coordinates are retained. -/
def attach : Iso (product S a).H x.H :=
  attachOccupationsIso x.F (movingBands_disjoint c a.val.scale) (raw S hm a)
    (admissible S hm a) (fun u => (raw_mass_hasSum S hm a u).tsum_eq)

theorem shifted : attach S hm a v ∈ rowSpan x p a.val.scaleIndex true Set.univ := by
  refine PrivateMovingSection.membership S hm a v ?_ (admissible S hm a v)
  filter_upwards [PrivateMovingSupport.graph_ordered_support S hm a v] with e he hn
  exact ⟨(he hn).enlarged,(he hn).hardRatios⟩

theorem event (L : ℕ) :
    ∀ᵐ k ∂volume, ∀ σ, x.F.wave L (attach S hm a v) k σ ≠ 0 →
      (k,σ) ∈ PrivateCellHard.event c a.val L :=
  PrivateMovingWhole.wave_cellEvent S hm a v (admissible S hm a v) L

private def value (e : Ordered a.val) : ℂ :=
  let t := e.1
  let h := e.2.1
  let q := e.2.2
  (symmetrization t.1 a.val.hardCount q.1 : ℂ) *
    x.F.wave (t.1 + (a.val.hardCount + q.1)) (attach S hm a v)
      (Fin.append t.2.1 (Fin.append h q.2.1))
      (Fin.append t.2.2 (Fin.append (fun _ => sc) q.2.2))

private def readable (e : Ordered a.val) : Prop :=
  (∀ i, frequency c (e.1.2.1 i) ∈ Body.low a.val.scale) ∧
  (∀ i, frequency c (e.2.1 i) ∈ Body.hardBand a.val.scale) ∧
  (∀ i, frequency c (e.2.2.2.1 i) ∉ Body.low a.val.scale ∪ Body.hardBand a.val.scale)

private theorem graph :
    ∀ᵐ ze ∂(bridge S hm a).graphMeasure, readable (c := c) a ze.2 →
      value S hm a v ze.2 = (bridge S hm a).read (MovingCellSections.curry x v) ze := by
  let H := bridge S hm a
  let P (ze : Base × Ordered a.val) := readable (c := c) a ze.2 →
    value S hm a v ze.2 = H.read (MovingCellSections.curry x v) ze
  change ∀ᵐ ze ∂H.graphMeasure, P ze
  rw [← H.physicalLaw.map_eq, (MovingFieldBridge.physical_measurableEmbedding (c := c) a.val).ae_map_iff]
  apply (ae_shell_iff (a := a.val)).mpr
  intro n l t f
  have hsep := MovingCellGeometry.hardBand_disjoint_low (a := a.val)
    (S.large.trans (large S hm a))
  have hr := attachOccupations_append (n := n) (l := l) x.F
    (movingBands_disjoint c a.val.scale) (admissible S hm a v)
  filter_upwards [hr,raw_ae S hm a v t f] with q hq he
  rintro ⟨ht,hh,hf⟩
  exact (hq ht (fun j => ⟨hh j,Set.disjoint_left.mp hsep (hh j)⟩) hf t f).trans he

/-- The canonical physical formula, with the original phase and the
hard total adjusted by the actual momentum of the complete filling. -/
theorem physical_read :
    ∀ᵐ z : Base ∂volume, ∀ hz : a.val.fibreDomain S.first z.1 z.2,
      ∀ᵐ e ∂occupationMeasure.prod ((MovingHardGeometry.hardMeasure c a.val).recoiling z.1 z.2),
        let K := fibre S hm a hz
        a.val.enlarged z.1 z.2 e.1.1 e.1.2.1 c →
        (∀ j, frequency c (e.2.1 j) ∈ Body.hardBand a.val.scale) →
        (∀ j, frequency c (e.2.2.2.1 j) ∉ Body.low a.val.scale ∪ Body.hardBand a.val.scale) →
        value S hm a v e =
          a.val.phase b.b z.1 * K.read (K.transfer ((product S a).fibre v z.1 z.2)) e := by
  let B := bridge S hm a
  let u := MovingCellSections.curry x v
  filter_upwards [B.ae_fibres (graph S hm a v), B.slices u,
    MovingSectionSupport.product_fibre_ae x (positive S m) v] with z hg hs hf hz
  let K := fibre S hm a hz
  have hr := Lp.coeFn_smul (a.val.phase b.b z.1) (K.read (K.transfer (u z)))
  filter_upwards [hg,hs,hr] with e he hs hr
  intro _ ht hh hq
  have ht' (j : Fin e.1.1) : frequency c (e.1.2.1 j) ∈ Body.low a.val.scale :=
    (ht.2.2.2.2.2.2 j).1
  have hread : B.read u (z,e) = (a.val.phase b.b z.1 • K.read (K.transfer (u z))) e :=
    hs.trans (by rw [localRead, dite_eq_left hz]; rfl)
  exact (he ⟨ht',hh,hq⟩).trans (hread.trans (hr.trans
    (congrArg (fun w => a.val.phase b.b z.1 * K.read (K.transfer w) e) hf.symm)))

end QG.Scalar.Binding.PrivateMovingAttachment
