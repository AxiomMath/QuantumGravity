import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonLinearity

/-! The isometric polygon column of a packed slot uses that slot's actual
Lp read map. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalPolygonReadColumn

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView QG.Scalar.Microscopic.PhysicalPolygonRead
open QG.Scalar.Microscopic.PhysicalPolygonEmbedding QG.Scalar.Microscopic.PhysicalPolygonPackedColumn
open QG.Scalar.Microscopic.PhysicalPolygonPackedNorm QG.Scalar.Microscopic.PhysicalPolygonLinearity
open QG.Canonical.BH.IdleLaw (polygonMeasure)

variable {c : Constants} {x : Realized c} {w : QG.ScalarModel.Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {P : QG.Canonical.BH.IdleLaw.Opening B s} (D : Insertion P)
  (z : QG.ScalarModel.BH.IdleLaw.Slot)

abbrev readSection (u : (D.space z).E) : PhysicalPolygonRead.Base → x.H.E :=
  ⇑(D.read z u)

private theorem readSection_add (u v : (D.space z).E) :
    readSection D z (u+v) =ᵐ[polygonMeasure P.frame.μ] fun q =>
      readSection D z u q + readSection D z v q := by
  change ⇑(D.read z (u+v)) =ᵐ[polygonMeasure P.frame.μ] ⇑(D.read z u) + ⇑(D.read z v)
  rw [map_add]
  exact Lp.coeFn_add _ _

private theorem readSection_smul (a : ℂ) (u : (D.space z).E) :
    readSection D z (a • u) =ᵐ[polygonMeasure P.frame.μ] fun q =>
      a • readSection D z u q := by
  change ⇑(D.read z (a • u)) =ᵐ[polygonMeasure P.frame.μ] a • ⇑(D.read z u)
  rw [map_smul]
  exact Lp.coeFn_smul _ _

variable
  (admitted : ∀ odd n, Shell (16 + scalarCount odd + n) → Spins (16 + scalarCount odd + n) → Prop)
  (hOrdered : ∀ odd n u, OrderedCarrier (admitted odd n)
    (fun q σ => orderedRaw P.polygonChart c odd n
      (polygonCoefficient P.polygonChart c odd n z (readSection D z u) σ) q))
  (hJ : ∀ odd, AEMeasurable (jacobianWeight P.polygonChart)
    ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
  (hRows : ∀ odd n u σ, AEMeasurable
    (polygonCoefficient P.polygonChart c odd n z (readSection D z u) σ)
    (rowProduct P.polygonChart odd n))
  (hApart : ∀ u N, ∀ᵐ p ∂volume, ∀ σ,
    shiftedSectors (branch P.polygonChart x z (readSection D z) false u) N p σ = 0 ∨
      shiftedSectors (branch P.polygonChart x z (readSection D z) true u) N p σ = 0)
  (hJoint : ∀ u n j, AEMeasurable
    (fun p : PhysicalPolygonRead.Base × Shell n => x.F.wave n (readSection D z u p.1) p.2 j)
    ((polygonMeasure P.frame.μ).prod volume))
  (hSource : ∀ u, ∀ᵐ q ∂polygonMeasure P.frame.μ, readSection D z u q ≠ 0 →
    P.polygonChart.armAt q.2.2.2 = arm z ∧ P.polygonChart.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2)
  (hSet : ∀ odd, MeasurableSet (branchSet P.polygonChart z odd))

/-- Install the literal physical wave of the actual packed slot read. -/
def putFromRead : (D.space z).E →ₗᵢ[ℂ] x.H.E := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  refine putOfResidual P.polygonChart x z (readSection D z) admitted hOrdered hJ hRows hApart
    hJoint hSource hSet (fun u => Lp.memLp (D.read z u)) ?_ ?_ ?_
  · intro u
    rw [← coefficient_norm_sq (D.read z u), LinearIsometry.norm_map]
  · intro N u v
    exact total_add P.polygonChart x z (readSection D z) hRows hJ (readSection_add D z u v) N
  · intro N a u
    exact total_smul P.polygonChart x z (readSection D z) hRows hJ (readSection_smul D z a u) N

theorem putFromRead_wave (N : ℕ) (u : (D.space z).E) :
    x.F.wave N (putFromRead D z admitted hOrdered hJ hRows hApart hJoint hSource hSet u)
      =ᵐ[volume] PhysicalPolygonPackedColumn.total P.polygonChart x z (readSection D z) N u := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  unfold putFromRead
  apply putOfResidual_wave

end QG.Scalar.Microscopic.PhysicalPolygonReadColumn
