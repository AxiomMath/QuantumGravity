import QG.Scalar.Scattering.Reserves.ReserveSpliceIdentities
import QG.ScalarModel.WordArray

/-! A Hilbert sum of partial isometries between orthogonal resolutions of the identity. -/

noncomputable section
open Filter InnerProductSpace
open scoped InnerProductSpace Topology BigOperators

namespace QG.Scalar.Scattering
open ScalarModel
open private partial_mul_initial adjoint_mul_eq_zero_of_orthogonal_final from QG.Scalar.Scattering.Reserves.ReserveSplice

variable {H : Hilbert} {ι : Type*}

/-- The fitted map matches every partial isometry, including the summand
assigned to an unchanged complement, and is their pointwise Hilbert sum. -/
structure FittedUnitarySum (X Z L : ι → Op H) (U : Unitary H H) : Prop where
  source : ∀ i v, U (X i v) = L i v
  target : ∀ i v, U.symm (Z i v) = (L i).adjoint v
  forward_sum : ∀ v, HasSum (fun i => L i v) (U v)
  inverse_sum : ∀ v, HasSum (fun i => (L i).adjoint v) (U.symm v)

private theorem hasSum_of_single {v : ι → H.E} {i : ι}
    (h : ∀ j ≠ i, v j = 0) : HasSum v (v i) := by
  classical
  change Tendsto (fun s : Finset ι => ∑ j ∈ s, v j) atTop (𝓝 (v i))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
  exact (Finset.sum_eq_single_of_mem i (hs (Finset.mem_singleton_self i))
    (fun j _ hj => h j hj)).symm

private theorem partial_target {L X Z : Op H} (hX : IsStarProjection X)
    (hI : L.adjoint * L = X) (hF : L * L.adjoint = Z) : Z * L = L := by
  rw [← hF, mul_assoc, hI, partial_mul_initial hX hI]

private theorem fittedInner_eq (X Z L : ι → Op H)
    (hX : ∀ i, IsStarProjection (X i)) (hZ : ∀ i, IsStarProjection (Z i))
    (hX₀ : ∀ i j, i ≠ j → X i * X j = 0)
    (hZ₀ : ∀ i j, i ≠ j → Z i * Z j = 0)
    (hI : ∀ i, (L i).adjoint * L i = X i) (hF : ∀ i, L i * (L i).adjoint = Z i)
    (i j : ι) (u v : H.E) :
    ⟪L i u, L j v⟫_ℂ = ⟪X i u, X j v⟫_ℂ := by
  by_cases hij : i = j
  · subst j
    rw [← (L i).adjoint_inner_right, ← (X i).adjoint_inner_right]
    have hSelf : (X i).adjoint = X i := (hX i).isSelfAdjoint.star_eq
    change ⟪u, ((L i).adjoint * L i) v⟫_ℂ = ⟪u, ((X i).adjoint * X i) v⟫_ℂ
    rw [hI, hSelf, (hX i).isIdempotentElem.eq]
  · have hLL : (L i).adjoint * L j = 0 := by
      apply adjoint_mul_eq_zero_of_orthogonal_final (hZ i)
        (partial_target (hX i) (hI i) (hF i))
      rw [← partial_target (hX j) (hI j) (hF j), ← mul_assoc, hZ₀ i j hij, zero_mul]
    have hSelf : (X i).adjoint = X i := (hX i).isSelfAdjoint.star_eq
    rw [← (L i).adjoint_inner_right, ← (X i).adjoint_inner_right]
    change ⟪u, ((L i).adjoint * L j) v⟫_ℂ = ⟪u, ((X i).adjoint * X j) v⟫_ℂ
    rw [hLL, hSelf, hX₀ i j hij]

section OneDirection

variable (X Z L : ι → Op H)
variable (hX : ∀ i, IsStarProjection (X i)) (hZ : ∀ i, IsStarProjection (Z i))
variable (hX₀ : ∀ i j, i ≠ j → X i * X j = 0) (hZ₀ : ∀ i j, i ≠ j → Z i * Z j = 0)
variable (hI : ∀ i, (L i).adjoint * L i = X i) (hF : ∀ i, L i * (L i).adjoint = Z i)
variable (hSum : ∀ v, HasSum (fun i => X i v) v)

include hX hZ hX₀ hZ₀ hI hF in
private theorem fittedFiniteInner (s t : Finset ι) (u v : H.E) :
    ⟪∑ i ∈ s, L i u, ∑ j ∈ t, L j v⟫_ℂ = ⟪∑ i ∈ s, X i u, ∑ j ∈ t, X j v⟫_ℂ := by
  simp only [sum_inner, inner_sum, fittedInner_eq X Z L hX hZ hX₀ hZ₀ hI hF]

include hX hZ hX₀ hZ₀ hI hF hSum in
private theorem fittedSummable (v : H.E) : Summable (fun i => L i v) := by
  classical
  apply summable_iff_cauchySeq_finset.mpr
  have hx : CauchySeq (fun s : Finset ι => ∑ i ∈ s, X i v) :=
    (summable_iff_cauchySeq_finset.mp (hSum v).summable)
  rw [NormedAddCommGroup.cauchySeq_iff] at hx ⊢
  intro ε hε
  obtain ⟨s, hs⟩ := hx ε hε
  refine ⟨s, fun t ht r hr => ?_⟩
  have he :
      ‖(∑ i ∈ r, L i v) - ∑ i ∈ t, L i v‖ =
        ‖(∑ i ∈ r, X i v) - ∑ i ∈ t, X i v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [← @inner_self_eq_norm_sq ℂ, inner_sub_left, inner_sub_right,
      fittedFiniteInner X Z L hX hZ hX₀ hZ₀ hI hF]
  have hs' : ‖(∑ i ∈ r, X i v) - ∑ i ∈ t, X i v‖ < ε := by
    simpa only [sub_eq_add_neg, add_comm] using hs t ht r hr
  simpa only [sub_eq_add_neg, add_comm] using he.trans_lt hs'

private def fittedIsometry : H.E →ₗᵢ[ℂ] H.E where
  toFun v := ∑' i, L i v
  map_add' u v := by
    have hu := fittedSummable X Z L hX hZ hX₀ hZ₀ hI hF hSum u
    have hv := fittedSummable X Z L hX hZ hX₀ hZ₀ hI hF hSum v
    simpa only [map_add] using (hu.hasSum.add hv.hasSum).tsum_eq
  map_smul' z v := by
    have hv := fittedSummable X Z L hX hZ hX₀ hZ₀ hI hF hSum v
    simpa only [map_smul, RingHom.id_apply] using (hv.hasSum.const_smul z).tsum_eq
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    let S (s : Finset ι) : H.E := ∑ i ∈ s, L i v
    let T (s : Finset ι) : H.E := ∑ i ∈ s, X i v
    have hS : Tendsto S atTop (𝓝 (∑' i, L i v)) :=
      (fittedSummable X Z L hX hZ hX₀ hZ₀ hI hF hSum v).hasSum
    have hT : Tendsto T atTop (𝓝 v) := hSum v
    exact tendsto_nhds_unique (hS.norm.pow 2) ((hT.norm.pow 2).congr fun s => by
      simp only [S, T, ← @inner_self_eq_norm_sq ℂ,
        fittedFiniteInner X Z L hX hZ hX₀ hZ₀ hI hF])

include hX hZ hX₀ hZ₀ hI hF hSum in
private theorem fittedIsometry_sum (v : H.E) :
    HasSum (fun i => L i v) (fittedIsometry X Z L hX hZ hX₀ hZ₀ hI hF hSum v) :=
  (fittedSummable X Z L hX hZ hX₀ hZ₀ hI hF hSum v).hasSum

include hX hZ hX₀ hZ₀ hI hF hSum in
private theorem fittedIsometry_source (i : ι) (v : H.E) :
    fittedIsometry X Z L hX hZ hX₀ hZ₀ hI hF hSum (X i v) = L i v := by
  have h₀ (j : ι) (hj : j ≠ i) : L j (X i v) = 0 := by
    have h : L j * X i = 0 := by
      calc
        L j * X i = (L j * X j) * X i :=
          congrArg (· * X i) (partial_mul_initial (hX j) (hI j)).symm
        _ = 0 := by rw [mul_assoc, hX₀ j i hj, mul_zero]
    exact DFunLike.congr_fun h v
  exact ((fittedIsometry_sum X Z L hX hZ hX₀ hZ₀ hI hF hSum (X i v)).unique
    (hasSum_of_single h₀)).trans (DFunLike.congr_fun (partial_mul_initial (hX i) (hI i)) v)

end OneDirection

/-- Pointwise resolutions on both sides assemble into a unitary with
both sum rules. The indexing type can be arbitrary. -/
theorem exists_fittedUnitary_of_partialIsometries (X Z L : ι → Op H)
    (hX : ∀ i, IsStarProjection (X i)) (hZ : ∀ i, IsStarProjection (Z i))
    (hX₀ : ∀ i j, i ≠ j → X i * X j = 0) (hZ₀ : ∀ i j, i ≠ j → Z i * Z j = 0)
    (hI : ∀ i, (L i).adjoint * L i = X i) (hF : ∀ i, L i * (L i).adjoint = Z i)
    (hXSum : ∀ v, HasSum (fun i => X i v) v)
    (hZSum : ∀ v, HasSum (fun i => Z i v) v) :
    ∃ U : Unitary H H, FittedUnitarySum X Z L U := by
  let A := fittedIsometry X Z L hX hZ hX₀ hZ₀ hI hF hXSum
  let L' (i : ι) := (L i).adjoint
  have hI' (i : ι) : (L' i).adjoint * L' i = Z i := by
    simpa only [L', ContinuousLinearMap.adjoint_adjoint] using hF i
  have hF' (i : ι) : L' i * (L' i).adjoint = X i := by
    simpa only [L', ContinuousLinearMap.adjoint_adjoint] using hI i
  let B := fittedIsometry Z X L' hZ hX hZ₀ hX₀ hI' hF' hZSum
  have hA := fittedIsometry_source X Z L hX hZ hX₀ hZ₀ hI hF hXSum
  have hB := fittedIsometry_source Z X L' hZ hX hZ₀ hX₀ hI' hF' hZSum
  have hAS := fittedIsometry_sum X Z L hX hZ hX₀ hZ₀ hI hF hXSum
  have hBS := fittedIsometry_sum Z X L' hZ hX hZ₀ hX₀ hI' hF' hZSum
  have hAB (v : H.E) : A (B v) = v := by
    have h := (hBS v).mapL A.toContinuousLinearMap
    have he (i : ι) : A (L' i v) = Z i v := by
      calc
        _ = A (X i (L' i v)) := by
          rw [show X i (L' i v) = L' i v from
            DFunLike.congr_fun (partial_target (hZ i) (hI' i) (hF' i)) v]
        _ = L i (L' i v) := hA i _
        _ = Z i v := DFunLike.congr_fun (hF i) v
    exact (h.congr_fun (fun i => (he i).symm)).unique (hZSum v)
  let U : Unitary H H := LinearIsometryEquiv.ofSurjective A (fun v => ⟨B v, hAB v⟩)
  have hU (v : H.E) : U.symm v = B v := U.injective (by
    rw [U.apply_symm_apply]
    exact (hAB v).symm)
  refine ⟨U, ⟨hA, ?_, hAS, ?_⟩⟩
  · intro i v
    rw [hU]
    exact hB i v
  · intro v
    rw [hU]
    exact hBS v

/-- Continuous additive symmetries commute with the two fitted sums as
soon as they commute with every forward summand. This applies both to
complex-linear symmetries and to conjugate-linear symmetries. -/
theorem FittedUnitarySum.commute_additive {X Z L : ι → Op H} {U : Unitary H H}
    (h : FittedUnitarySum X Z L U) (S : H.E →+ H.E) (hS : Continuous S)
    (hComm : ∀ i, Function.Commute S (L i)) :
    Function.Commute S U ∧ Function.Commute S U.symm := by
  have hU : Function.Commute S U := fun v =>
    ((h.forward_sum v).map S hS).unique ((h.forward_sum (S v)).congr_fun
      (fun i => hComm i v))
  refine ⟨hU, fun v => U.injective ?_⟩
  rw [U.apply_symm_apply, ← hU, U.apply_symm_apply]

/-- The scalar homomorphism can be the identity or complex conjugation. -/
theorem FittedUnitarySum.commute_semilinear {X Z L : ι → Op H} {U : Unitary H H}
    (h : FittedUnitarySum X Z L U) {σ : ℂ →+* ℂ} (S : H.E →SL[σ] H.E)
    (hComm : ∀ i, Function.Commute S (L i)) :
    Function.Commute S U ∧ Function.Commute S U.symm :=
  h.commute_additive S.toLinearMap.toAddMonoidHom S.continuous hComm

/-- The source and target projections are intertwined on each summand. -/
theorem FittedUnitarySum.intertwines {X Z L : ι → Op H} {U : Unitary H H}
    (h : FittedUnitarySum X Z L U) (hX : ∀ i, IsSelfAdjoint (X i)) (i : ι) (v : H.E) :
    U (X i v) = Z i (U v) := by
  have hf : U.toLinearIsometry.toContinuousLinearMap * X i = L i :=
    ContinuousLinearMap.ext (h.source i)
  have hu : (U.toLinearIsometry.toContinuousLinearMap).adjoint =
      U.symm.toLinearIsometry.toContinuousLinearMap := U.adjoint_eq_symm
  have ha : X i * U.symm.toLinearIsometry.toContinuousLinearMap = (L i).adjoint := by
    simpa only [star_mul, (hX i).star_eq, ContinuousLinearMap.star_eq_adjoint, hu]
      using congrArg star hf
  have hv := DFunLike.congr_fun ha (U v)
  change X i (U.symm (U v)) = (L i).adjoint (U v) at hv
  apply U.symm.injective
  rw [U.symm_apply_apply, h.target]
  simpa only [U.symm_apply_apply] using hv

/-- An unchanged summand is fixed pointwise by the assembled fit. -/
theorem FittedUnitarySum.fixes_summand {X Z L : ι → Op H} {U : Unitary H H}
    (h : FittedUnitarySum X Z L U) {i : ι} (hi : L i = X i) (v : H.E) :
    U (X i v) = X i v := (h.source i v).trans (DFunLike.congr_fun hi v)

end QG.Scalar.Scattering
