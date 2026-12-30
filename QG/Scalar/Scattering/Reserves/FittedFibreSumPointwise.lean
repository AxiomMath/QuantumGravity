import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryAssemblyClasses
import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitarySum
import QG.Scalar.Scattering.Reserves.FourReserveCellSplice
import QG.Scalar.Scattering.Reserves.PhysicalAxialAction

/-! The Hilbert sum of the physical axial and parity classes on a single
momentum fibre, including both directions of the partial isometry. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Scalar.Binding
open scoped Classical Topology InnerProductSpace BigOperators

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre)
open private hasSum_of_complete_projections from QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryAssemblyClasses
open private fittedFiniteInner hasSum_of_single from QG.Scalar.Scattering.UpperClock.Operators.FittedUnitarySum
open private projection_mul from QG.Scalar.Integration.SlowRows.RegisteredUpperFit

private abbrev FibreClass := ℤ × Bool
private abbrev fibreClass (P : Space3) (i : FibreClass) : Op internalFibreHilbert :=
  (physicalAxialAction P).classProjection (-i.1) i.2

private theorem fibreClass_projection (P : Space3) (i : FibreClass) :
    IsStarProjection (fibreClass P i) :=
  (physicalAxialAction P).classProjection_isStarProjection _ _

private theorem fibreClass_apart (P : Space3) (i j : FibreClass) (hij : i ≠ j) :
    fibreClass P i * fibreClass P j = 0 := by
  let U := physicalAxialAction P
  apply ContinuousLinearMap.ext
  intro v
  change U.classProjection (-i.1) i.2 (U.classProjection (-j.1) j.2 v) = 0
  have hi : (-i.1, i.2) ≠ (-j.1, j.2) := fun h => by
    have h1 : -i.1 = -j.1 := congrArg Prod.fst h
    have h2 := congrArg (fun z : ℤ × Bool => z.2) h
    exact hij (Prod.ext (neg_injective h1) h2)
  rw [U.classProjection_eq_starProjection (-i.1) i.2]
  apply ext_inner_left ℂ
  intro u
  rw [inner_zero_right, ← (U.classSpace (-i.1) i.2).inner_starProjection_left_eq_right]
  exact U.classSpaces_orthogonal hi ((U.classSpace (-i.1) i.2).starProjection_apply_mem u)
    ((U.mem_classSpace _ _ _).mpr (U.classProjection_apply_action _ _ _))

theorem physicalAxialClass_hasSum (P : Space3) (v : InternalFibre) :
    HasSum (fun i : ℤ × Bool => (physicalAxialAction P).classProjection (-i.1) i.2 v) v := by
  apply hasSum_of_complete_projections (fibreClass P)
    (fun i => ⟨(fibreClass_projection P i).2, (fibreClass_projection P i).1.eq⟩)
    (fibreClass_apart P) _ v
  intro u hu
  apply (physicalAxialAction P).eq_zero_of_classProjection_eq_zero u
  intro s odd
  simpa only [fibreClass, neg_neg] using hu (-s, odd)

private theorem fibreCut_projection (P : Space3) {X : Op internalFibreHilbert}
    (hX : IsStarProjection X) (i : FibreClass) (hi : Commute (fibreClass P i) X) :
    IsStarProjection (fibreClass P i * X) := by
  have h := projection_mul
    ⟨(fibreClass_projection P i).2, (fibreClass_projection P i).1.eq⟩ ⟨hX.2, hX.1.eq⟩ hi
  exact ⟨h.2, h.1⟩

private theorem fibreCut_apart (P : Space3) {X : Op internalFibreHilbert}
    (hX : ∀ i, Commute (fibreClass P i) X) (i j : FibreClass) (hij : i ≠ j) :
    (fibreClass P i * X) * (fibreClass P j * X) = 0 := by
  calc
    _ = (fibreClass P i * (X * fibreClass P j)) * X := by simp only [mul_assoc]
    _ = 0 := by rw [← (hX j).eq, ← mul_assoc (fibreClass P i), fibreClass_apart P i j hij, zero_mul, zero_mul]

section GenericSum

variable {H : Hilbert} {ι : Type*}
variable (S Z L : ι → Op H) (hS : ∀ i, IsStarProjection (S i))
  (hZ : ∀ i, IsStarProjection (Z i))
  (hSa : ∀ i j, i ≠ j → S i * S j = 0) (hZa : ∀ i j, i ≠ j → Z i * Z j = 0)
  (hI : ∀ i, (L i).adjoint * L i = S i) (hF : ∀ i, L i * (L i).adjoint = Z i)
  (T : Op H) (hSum : ∀ v, HasSum (fun i => S i v) (T v))

include hS hZ hSa hZa hI hF hSum in
private theorem partialFamily_summable (v : H.E) : Summable (fun i => L i v) := by
  apply summable_iff_cauchySeq_finset.mpr
  have hx := summable_iff_cauchySeq_finset.mp (hSum v).summable
  rw [NormedAddCommGroup.cauchySeq_iff] at hx ⊢
  intro ε hε
  obtain ⟨s, hs⟩ := hx ε hε
  refine ⟨s, fun t ht r hr => ?_⟩
  have he :
      ‖(∑ i ∈ r, L i v) - ∑ i ∈ t, L i v‖ =
        ‖(∑ i ∈ r, S i v) - ∑ i ∈ t, S i v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [← @inner_self_eq_norm_sq ℂ, inner_sub_left, inner_sub_right,
      fittedFiniteInner S Z L hS hZ hSa hZa hI hF]
  have hs' : ‖(∑ i ∈ r, S i v) - ∑ i ∈ t, S i v‖ < ε := by
    simpa only [sub_eq_add_neg, add_comm] using hs t ht r hr
  simpa only [sub_eq_add_neg, add_comm] using he.trans_lt hs'

include hS hZ hSa hZa hI hF hSum in
private theorem partialFamily_norm (v : H.E) : ‖∑' i, L i v‖ = ‖T v‖ := by
  have hL := (partialFamily_summable S Z L hS hZ hSa hZa hI hF T hSum v).hasSum
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact tendsto_nhds_unique (hL.norm.pow 2) (((hSum v).norm.pow 2).congr fun s => by
    simp only [← @inner_self_eq_norm_sq ℂ, fittedFiniteInner S Z L hS hZ hSa hZa hI hF])

private def partialFamily_sum (hT : ∀ v, ‖T v‖ ≤ ‖v‖) : Op H :=
  let h := partialFamily_summable S Z L hS hZ hSa hZa hI hF T hSum
  let M : H.E →ₗ[ℂ] H.E :=
    { toFun := fun v => ∑' i, L i v
      map_add' := fun u v => by simpa only [map_add] using ((h u).hasSum.add (h v).hasSum).tsum_eq
      map_smul' := fun z v => by
        simpa only [RingHom.id_apply, map_smul] using ((h v).hasSum.const_smul z).tsum_eq }
  M.mkContinuous 1 fun v =>
    (partialFamily_norm S Z L hS hZ hSa hZa hI hF T hSum v).le.trans (by simpa using hT v)

include hS hZ hSa hZa hI hF hSum in
private theorem partialFamily_sum_hasSum (hT : ∀ v, ‖T v‖ ≤ ‖v‖) (v : H.E) :
    HasSum (fun i => L i v) (partialFamily_sum S Z L hS hZ hSa hZa hI hF T hSum hT v) :=
  (partialFamily_summable S Z L hS hZ hSa hZa hI hF T hSum v).hasSum

end GenericSum

private theorem classRightRestriction {H : Hilbert} {ι : Type*} (K L : ι → Op H)
    (hA : ∀ i j, i ≠ j → K i * K j = 0) (hL : ∀ i, L i * K i = L i)
    (A : Op H) (hSum : ∀ v, HasSum (fun i => L i v) (A v)) (i : ι) :
    A * K i = L i := by
  ext v : 1
  have hzero (j : ι) (hj : j ≠ i) : L j (K i v) = 0 := by
    exact DFunLike.congr_fun (show L j * K i = 0 by
      rw [← hL j, mul_assoc, hA j i hj, mul_zero]) v
  exact ((hSum (K i v)).unique (hasSum_of_single hzero)).trans (DFunLike.congr_fun (hL i) v)

private theorem classLeftRestriction {H : Hilbert} {ι : Type*} (K L : ι → Op H)
    (hA : ∀ i j, i ≠ j → K i * K j = 0) (hL : ∀ i, K i * L i = L i)
    (A : Op H) (hSum : ∀ v, HasSum (fun i => L i v) (A v)) (i : ι) :
    K i * A = L i := by
  ext v : 1
  have hzero (j : ι) (hj : j ≠ i) : K i (L j v) = 0 :=
    DFunLike.congr_fun (show K i * L j = 0 by
      rw [← hL j, ← mul_assoc, hA i j hj.symm, zero_mul]) v
  exact (((hSum v).mapL (K i)).unique (hasSum_of_single hzero)).trans (DFunLike.congr_fun (hL i) v)

set_option maxHeartbeats 950000 in
/-- The two pointwise sums retain the local restrictions and give the exact
initial and final projections on the full physical fibre. -/
theorem exists_physicalFibrePartialSum (P : Space3)
    (X Z : Op internalFibreHilbert) (L : ℤ × Bool → Op internalFibreHilbert)
    (hX : IsStarProjection X) (hZ : IsStarProjection Z)
    (hReduce : ∀ i, Commute (fibreClass P i) X ∧ Commute (fibreClass P i) Z)
    (hL : ∀ i, (L i).adjoint * L i = fibreClass P i * X ∧
      L i * (L i).adjoint = fibreClass P i * Z ∧ L i * fibreClass P i = L i ∧
      fibreClass P i * L i = L i) :
    ∃ A : Op internalFibreHilbert,
      (∀ v, HasSum (fun i => L i v) (A v) ∧ HasSum (fun i => (L i).adjoint v) (A.adjoint v)) ∧
      (∀ v, ‖A v‖ ≤ ‖v‖ ∧ ‖A.adjoint v‖ ≤ ‖v‖) ∧
      A.adjoint * A = X ∧ A * A.adjoint = Z ∧
      (∀ i, A * fibreClass P i = L i ∧ fibreClass P i * A = L i) := by
  let K := fibreClass P
  let S i := K i * X
  let T i := K i * Z
  let L' i := (L i).adjoint
  have hS i := fibreCut_projection P hX i (hReduce i).1
  have hT i := fibreCut_projection P hZ i (hReduce i).2
  have hSa := fibreCut_apart P (fun i => (hReduce i).1)
  have hTa := fibreCut_apart P (fun i => (hReduce i).2)
  have hI i : (L i).adjoint * L i = S i := (hL i).1
  have hF i : L i * (L i).adjoint = T i := (hL i).2.1
  have hI' i : (L' i).adjoint * L' i = T i := by simpa only [L', ContinuousLinearMap.adjoint_adjoint] using hF i
  have hF' i : L' i * (L' i).adjoint = S i := by simpa only [L', ContinuousLinearMap.adjoint_adjoint] using hI i
  have hSs (v : InternalFibre) : HasSum (fun i => S i v) (X v) :=
    physicalAxialClass_hasSum P (X v)
  have hTs (v : InternalFibre) : HasSum (fun i => T i v) (Z v) :=
    physicalAxialClass_hasSum P (Z v)
  have hXn : ∀ v, ‖X v‖ ≤ ‖v‖ := fun v => by
    rw [← one_mul ‖v‖]
    exact X.le_of_opNorm_le hX.norm_le v
  have hZn : ∀ v, ‖Z v‖ ≤ ‖v‖ := fun v => by
    rw [← one_mul ‖v‖]
    exact Z.le_of_opNorm_le hZ.norm_le v
  let A := partialFamily_sum S T L hS hT hSa hTa hI hF X hSs hXn
  let B := partialFamily_sum T S L' hT hS hTa hSa hI' hF' Z hTs hZn
  have hA := partialFamily_sum_hasSum S T L hS hT hSa hTa hI hF X hSs hXn
  have hB := partialFamily_sum_hasSum T S L' hT hS hTa hSa hI' hF' Z hTs hZn
  have hAdj : A.adjoint = B := by
    ext v : 1
    apply ext_inner_left ℂ
    intro u
    rw [A.adjoint_inner_right]
    have hf := (hA u).map (innerSLFlip ℂ v).toLinearMap.toAddMonoidHom (innerSLFlip ℂ v).continuous
    have hb := (hB v).mapL (innerSL ℂ u)
    exact hf.unique (hb.congr_fun fun i => ((L i).adjoint_inner_right u v).symm)
  have hR := classRightRestriction K L (fibreClass_apart P) (fun i => (hL i).2.2.1) A hA
  have hJ := classLeftRestriction K L (fibreClass_apart P) (fun i => (hL i).2.2.2) A hA
  have hJ' (i : FibreClass) : K i * B = L' i := by
    rw [← hAdj]
    have hk : star (K i) = K i := (fibreClass_projection P i).2.star_eq
    simpa only [star_mul, hk, ContinuousLinearMap.star_eq_adjoint, L'] using congrArg star (hR i)
  have hRL (i : FibreClass) : L' i * K i = L' i := by
    simpa only [star_mul, (fibreClass_projection P i).2.star_eq, ContinuousLinearMap.star_eq_adjoint, L'] using
      congrArg star (hL i).2.2.2
  have hBA : B * A = X := by
    ext v : 1
    apply (hB (A v)).unique
    apply (hSs v).congr_fun
    intro i
    change L' i (A v) = (S i) v
    rw [← DFunLike.congr_fun (hRL i) (A v)]
    change L' i ((K i * A) v) = S i v
    rw [hJ i]
    exact DFunLike.congr_fun (hI i) v
  have hAB : A * B = Z := by
    ext v : 1
    apply (hA (B v)).unique
    apply (hTs v).congr_fun
    intro i
    rw [← DFunLike.congr_fun (hL i).2.2.1 (B v)]
    change L i ((K i * B) v) = T i v
    rw [hJ' i]
    exact DFunLike.congr_fun (hF i) v
  refine ⟨A, fun v => ⟨hA v, hAdj ▸ hB v⟩, ?_, hAdj.symm ▸ hBA, hAdj.symm ▸ hAB,
    fun i => ⟨hR i, hJ i⟩⟩
  intro v
  rw [hAdj, ← (hA v).tsum_eq, ← (hB v).tsum_eq]
  exact ⟨(partialFamily_norm S T L hS hT hSa hTa hI hF X hSs v).le.trans (hXn v),
    (partialFamily_norm T S L' hT hS hTa hSa hI' hF' Z hTs v).le.trans (hZn v)⟩

end QG.Scalar.Scattering
