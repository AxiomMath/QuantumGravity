import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockColumns

/-! The scalar ordinary Weyl core and the exact remaining paired approximation. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open scoped Topology

namespace QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- Ordinary Weyl operators of the closed scalar real displacement space. -/
def areaMonopoleOrdinaryWeyls (B : FlatInverse e H I) (t : ℝ) : ScalarModel.Algebra x.H :=
  range fun u : areaMonopolePhysicalLogitRealSpan B t =>
    unitaryOp (x.F.D (frameRep (u : AreaMonopoleOneBody B t)))

/-- Finite complex linear combinations of the ordinary scalar Weyls. -/
def areaMonopoleOrdinaryWeylSpan (B : FlatInverse e H I) (t : ℝ) : Submodule ℂ (Op x.H) :=
  Submodule.span ℂ (areaMonopoleOrdinaryWeyls B t)

/-- The pair used to define a vacuum Tomita graph on the original Fock carrier. -/
def areaMonopoleVacuumColumns (T : Op x.H) : x.H.E × x.H.E :=
  (T x.F.o, T.adjoint x.F.o)

/-- Closure of the ordinary Weyl vacuum pairs, in the norm of the product of
physical Fock spaces. -/
def areaMonopoleOrdinaryWeylGraph (B : FlatInverse e H I) (t : ℝ) : Set (x.H.E × x.H.E) :=
  closure (areaMonopoleVacuumColumns '' areaMonopoleOrdinaryWeylSpan B t)

private theorem weylSpan_mem_generated (B : FlatInverse e H I) (t : ℝ) {A : Op x.H}
    (hA : A ∈ areaMonopoleOrdinaryWeylSpan B t) : A ∈ generated (areaMonopoleOrdinaryWeyls B t) := by
  change A ∈ Submodule.span ℂ (areaMonopoleOrdinaryWeyls B t) at hA
  induction hA using Submodule.span_induction with
  | mem A hA =>
      intro T hT
      exact (hT A (Or.inl hA)).symm
  | zero =>
      intro T _
      exact Commute.zero_left T
  | add A D _ _ hA hD =>
      intro T hT
      exact (hA T hT).add_left (hD T hT)
  | smul r A _ hA =>
      intro T hT
      have h := (hA T hT).eq
      show (r • A) * T = T * (r • A)
      rw [smul_mul_assoc, mul_smul_comm, h]

/-- The Weyl span closure is contained in the closed scalar algebra vacuum
pair relation, before any approximation in the reverse direction. -/
theorem areaMonopoleOrdinaryWeylGraph_subset (B : FlatInverse e H I) (t : ℝ) :
    areaMonopoleOrdinaryWeylGraph B t ⊆
      closure (areaMonopoleVacuumColumns '' generated (areaMonopoleOrdinaryWeyls B t)) :=
  closure_mono (image_mono (fun _ hA => weylSpan_mem_generated B t hA))

/-- The exact paired density required to identify the two closures. A bounded
strong-star Weyl approximation supplies this condition by testing both
operator columns on the vacuum. -/
def AreaMonopolePairedWeylDensity (B : FlatInverse e H I) (t : ℝ) : Prop :=
  ∀ T ∈ generated (areaMonopoleOrdinaryWeyls B t), ∀ ε : ℝ, 0 < ε →
    ∃ A ∈ areaMonopoleOrdinaryWeylSpan B t,
      dist (areaMonopoleVacuumColumns T) (areaMonopoleVacuumColumns A) < ε

/-- Paired approximation is equivalent to the Weyl span being a graph core
for the ordinary scalar double-commutant vacuum pair closure. -/
theorem areaMonopoleOrdinaryWeylGraph_core_iff (B : FlatInverse e H I) (t : ℝ) :
    AreaMonopolePairedWeylDensity B t ↔
      areaMonopoleOrdinaryWeylGraph B t =
        closure (areaMonopoleVacuumColumns '' generated (areaMonopoleOrdinaryWeyls B t)) := by
  constructor
  · intro hd
    refine Subset.antisymm (areaMonopoleOrdinaryWeylGraph_subset B t) ?_
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨T, hT, rfl⟩
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨A, hA, h⟩ := hd T hT ε hε
    exact ⟨areaMonopoleVacuumColumns A, ⟨A, hA, rfl⟩, h⟩
  · intro he T hT ε hε
    have h : areaMonopoleVacuumColumns T ∈ areaMonopoleOrdinaryWeylGraph B t := by
      rw [he]
      exact subset_closure ⟨T, hT, rfl⟩
    obtain ⟨_, ⟨A, hA, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp h ε hε
    exact ⟨A, hA, hdist⟩

end QG.Scalar.Laboratory
