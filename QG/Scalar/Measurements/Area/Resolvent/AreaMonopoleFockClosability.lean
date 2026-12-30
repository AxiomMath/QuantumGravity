import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockComplement

/-! Single-valuedness of the original scalar Fock vacuum-pair closure. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open private faceCoherentSpace from QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- The actual scalar coherent subspace of the original physical Fock carrier. -/
abbrev areaMonopoleFockSpace (B : FlatInverse e H I) (t : ℝ) : Submodule ℂ x.H.E :=
  faceCoherentSpace (fun u : AreaMonopoleOneBody B t => x.F.expVec (frameRep u))

private theorem weyl_columns_mem_factor (B : FlatInverse e H I) (t : ℝ)
    {A : Op x.H} (hA : A ∈ areaMonopoleOrdinaryWeylSpan B t) :
    A x.F.o ∈ areaMonopoleFockSpace B t ∧ A.adjoint x.F.o ∈ areaMonopoleFockSpace B t := by
  let M := areaMonopoleFockSpace B t
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨u, rfl⟩ := hA
    obtain ⟨hin, hout⟩ := areaMonopoleFockWeyl_columns B t u
    rw [show (unitaryOp (x.F.D (frameRep (u : AreaMonopoleOneBody B t)))).adjoint =
      unitaryOp (x.F.D (frameRep (u : AreaMonopoleOneBody B t))).symm from
      (x.F.D (frameRep (u : AreaMonopoleOneBody B t))).adjoint_eq_symm]
    change x.F.D (frameRep (u : AreaMonopoleOneBody B t)) x.F.o ∈ M ∧
      (x.F.D (frameRep (u : AreaMonopoleOneBody B t))).symm x.F.o ∈ M
    rw [hin, hout]
    exact ⟨M.smul_mem _ (areaMonopoleFockExp B t u).2,
      M.smul_mem _ (areaMonopoleFockExp B t (-(u : AreaMonopoleOneBody B t))).2⟩
  | zero => simp
  | add A G _ _ ha hg =>
    change (A + G) x.F.o ∈ M ∧ (star (A + G)) x.F.o ∈ M
    rw [star_add]
    exact ⟨M.add_mem ha.1 hg.1, M.add_mem ha.2 hg.2⟩
  | smul r A _ ha =>
    change (r • A) x.F.o ∈ M ∧ (star (r • A)) x.F.o ∈ M
    rw [star_smul]
    exact ⟨M.smul_mem r ha.1, M.smul_mem (star r) ha.2⟩

/-- The two components of every closed vacuum pair lie in the same scalar
coherent subspace of the original carrier. -/
theorem areaMonopoleOrdinaryWeylGraph_mem_factor (B : FlatInverse e H I) (t : ℝ)
    {a b : x.H.E} (h : (a, b) ∈ areaMonopoleOrdinaryWeylGraph B t) :
    a ∈ areaMonopoleFockSpace B t ∧ b ∈ areaMonopoleFockSpace B t := by
  let M := areaMonopoleFockSpace B t
  have hclosed : IsClosed (M : Set x.H.E) := Submodule.isClosed_topologicalClosure _
  have hsub : areaMonopoleVacuumColumns '' areaMonopoleOrdinaryWeylSpan B t ⊆
      (M : Set x.H.E) ×ˢ (M : Set x.H.E) := by
    rintro _ ⟨A, hA, rfl⟩
    exact weyl_columns_mem_factor B t hA
  exact closure_minimal hsub (hclosed.prod hclosed) h

/-- The two scalar Tomita columns satisfy the adjoint pairing against every
ordinary Weyl column of the modular-conjugate complementary space. -/
theorem areaMonopoleOrdinaryWeylGraph_complement_pair (B : FlatInverse e H I) (t : ℝ)
    {a b : x.H.E} (h : (a, b) ∈ areaMonopoleOrdinaryWeylGraph B t)
    (u : areaMonopolePhysicalLogitRealSpan B t) :
    let V := unitaryOp (areaMonopoleFockComplementWeyl B t u)
    ⟪V x.F.o, b⟫_ℂ = ⟪a, V.adjoint x.F.o⟫_ℂ := by
  let V := unitaryOp (areaMonopoleFockComplementWeyl B t u)
  let C : Set (x.H.E × x.H.E) := {p | ⟪V x.F.o, p.2⟫_ℂ = ⟪p.1, V.adjoint x.F.o⟫_ℂ}
  have hclosed : IsClosed C := isClosed_eq
    (continuous_const.inner continuous_snd) (continuous_fst.inner continuous_const)
  have hsub : areaMonopoleVacuumColumns '' generated (areaMonopoleOrdinaryWeyls B t) ⊆ C := by
    rintro _ ⟨T, hT, rfl⟩
    have hc := hT V (areaMonopoleFockComplementWeyl_mem B t u)
    change ⟪V x.F.o, T.adjoint x.F.o⟫_ℂ = ⟪T x.F.o, V.adjoint x.F.o⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      show T (V x.F.o) = V (T x.F.o) from DFunLike.congr_fun hc.eq x.F.o]
  rw [areaMonopoleOrdinaryWeylGraph_core] at h
  exact closure_minimal hsub hclosed h

/-- The original scalar Fock vacuum-pair closure is a single-valued relation
on the scalar Fock space. -/
theorem areaMonopoleOrdinaryWeylGraph_unique (B : FlatInverse e H I) (t : ℝ)
    {a b d : x.H.E} (hab : (a, b) ∈ areaMonopoleOrdinaryWeylGraph B t)
    (had : (a, d) ∈ areaMonopoleOrdinaryWeylGraph B t) : b = d := by
  let v : (areaMonopoleFock B t).E := ⟨b, (areaMonopoleOrdinaryWeylGraph_mem_factor B t hab).2⟩
  let w : (areaMonopoleFock B t).E := ⟨d, (areaMonopoleOrdinaryWeylGraph_mem_factor B t had).2⟩
  have he : v = w := by
    apply QG.Recognition.eqByTotal (areaMonopoleFockComplementColumn_total B t)
    intro u
    change ⟪(areaMonopoleFockComplementColumn B t u : x.H.E), b⟫_ℂ =
      ⟪(areaMonopoleFockComplementColumn B t u : x.H.E), d⟫_ℂ
    rw [areaMonopoleFockComplementColumn_coe B t u]
    exact (areaMonopoleOrdinaryWeylGraph_complement_pair B t hab u).trans
      (areaMonopoleOrdinaryWeylGraph_complement_pair B t had u).symm
  exact congrArg Subtype.val he

/-- Closability of the vacuum-pair graph for every operator in the actual
scalar double commutant. -/
theorem areaMonopoleScalarTomita_unique (B : FlatInverse e H I) (t : ℝ)
    {a b d : x.H.E}
    (hab : (a, b) ∈ closure (areaMonopoleVacuumColumns '' generated (areaMonopoleOrdinaryWeyls B t)))
    (had : (a, d) ∈ closure (areaMonopoleVacuumColumns '' generated (areaMonopoleOrdinaryWeyls B t))) :
    b = d := by
  rw [← areaMonopoleOrdinaryWeylGraph_core] at hab had
  exact areaMonopoleOrdinaryWeylGraph_unique B t hab had

end QG.Scalar.Laboratory
