import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipolePivot

/-! A single open neighborhood of the marked cut for both low degrees. -/

noncomputable section

open Set Matrix QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Strict)
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedHighPolarM from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}

/-- A signed band of incoming leaves with all three scalar pivots
nonzero after division by their prescribed powers of radius. -/
structure SeedMasterLowChart (P : SeedDiamondRawInputs e z τ b) where
  U : Set ℝ
  I : Set ℝ
  open_u : IsOpen U
  open_i : IsOpen I
  convex_i : Convex ℝ I
  zero_u : 0 ∈ U
  arc : Icc 0 P.rim ⊆ I
  sub : U ×ˢ I ⊆ P.U ×ˢ P.S
  W₀ : QuotientPoint → ℝ
  smooth : ContDiffOn ℝ ∞ W₀ (U ×ˢ I)
  point : ∀ p ∈ U ×ˢ I,
    W₀ p ≠ 0 ∧ radialSliceDeriv P.fields.φ p ≠ 0 ∧ angularSliceDeriv P.fields.φ p ≠ 0 ∧
    (0 < p.2 → seedMasterDipolePivot P p = p.2^5 * W₀ p ∧
      (seedHighPolarM P 2 p).det = (p.2^5 * W₀ p)^2 ∧ IsUnit (seedHighPolarM P 2 p).det)

theorem SeedDiamondRawInputs.seedMaster_lowChart
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (hStrict : Strict (P.realize hχ hz) B true) : Nonempty (SeedMasterLowChart P) := by
  obtain ⟨W₀,U,hU,h₀,l,hl,R,hR,hSub,hSmooth,hPoint⟩ := P.seedMaster_dipoleNeighborhood hχ hz hStrict
  exact ⟨⟨U,Ioo l R,hU,isOpen_Ioo,convex_Ioo l R,h₀,
    fun _ hr => ⟨hl.trans_le hr.1,hr.2.trans_lt hR⟩,hSub,W₀,hSmooth,hPoint⟩⟩

namespace SeedMasterLowChart

variable {P : SeedDiamondRawInputs e z τ b} (L : SeedMasterLowChart P)

def positive : Set QuotientPoint := L.U ×ˢ (L.I ∩ Ioi 0)

theorem zero_i : 0 ∈ L.I := L.arc ⟨le_rfl,P.rim_pos.le⟩

theorem patch (hχ : Completion χ) (hz : Seed c χ θ z) :
    L.positive ⊆ (P.realize hχ hz).patch := by
  intro p hp
  have h : p ∈ P.U ×ˢ P.S := L.sub ⟨hp.1,hp.2.1⟩
  exact ⟨h.1,h.2,hp.2.2⟩

theorem marked {r : ℝ} (hr : r ∈ Ioc 0 P.rim) : (0,r) ∈ L.positive :=
  ⟨L.zero_u,L.arc (Ioc_subset_Icc_self hr),hr.1⟩

theorem radial {p : QuotientPoint} (hp : p ∈ L.positive) {r : ℝ} (hr : r ∈ Ioc 0 p.2) :
    (p.1,r) ∈ L.positive :=
  ⟨hp.1,L.convex_i.ordConnected.out L.zero_i hp.2.1 (Ioc_subset_Icc_self hr),hr.1⟩

theorem g_ne {p : QuotientPoint} (hp : p ∈ L.positive) : monopoleG P p ≠ 0 :=
  mul_ne_zero (show 0 < p.2 from hp.2.2).ne' (L.point p ⟨hp.1,hp.2.1⟩).2.2.1

theorem det_unit {p : QuotientPoint} (hp : p ∈ L.positive) :
    IsUnit (seedHighPolarM P 2 p).det :=
  ((L.point p ⟨hp.1,hp.2.1⟩).2.2.2 hp.2.2).2.2

end SeedMasterLowChart

end QG.Scalar.Laboratory
