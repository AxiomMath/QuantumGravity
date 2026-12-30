import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFirstCopies
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingVacancyCopies
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingVacancyGeometry

/-! The complete old and late unilateral levels from the closed physical
head ranges and their exact unit-strip successors. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges
open scoped InnerProductSpace

namespace QG.Scalar.Binding.MovingPhysicalLevels

open BindingChainAssembly (lowNumber)
open BindingPhysicalLevels (SourceActions withHead)
open BindingPhysicalSource (SourceAtRadius)
open MovingVacancyCopies (CopyKey)
open MovingVacancyGeometry (oldStrip lateStrip recoilRadius)
open private range_projection_eq lowNumber_eq_zero_of_waves
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly

/-- The two complete chains use the same construction with different physical banks. -/
inductive Family where
  | old
  | late

def Family.key : Family → ℕ → ℕ → CopyKey
  | .old => .old
  | .late => .late

private theorem Family.key_injective (family : Family) :
    Function.Injective (fun a : ℕ × ℕ => family.key a.1 a.2) := by
  rintro ⟨j, d⟩ ⟨k, e⟩ h
  cases family <;> simp_all [Family.key]

variable {b : Radius} (p : Body.Calibration b) (family : Family)

private theorem Family.recoil (j d : ℕ) :
    let I := stripWindow ((family.key j d).strip (oldStrip p) lateStrip)
    I ×ˢ Metric.ball (0 : Space3) (recoilRadius j) ⊆ vacancyRegion I := by
  cases family
  · exact MovingVacancyGeometry.oldRecoil p j
  · exact MovingVacancyGeometry.lateRecoil j

variable {c : Constants} (x : Realized c)

/-- Each head is the exact orthogonal projection supplied by the physical
assignment. All source hypotheses concern its full range. -/
structure Heads (head : ℕ → Op x.H) : Prop where
  project : ∀ j, Body.project (head j)
  apart : Pairwise fun i j => head i * head j = 0
  positiveNumber : ∀ j, (head j).range ≤ BindingFixedSource.source x
  recoil : ∀ j (u : (head j).range),
    RowMomentum.cut x (Metric.ball 0 (recoilRadius j)) u.val = u.val
  momentum : ∀ j (U : Set Space3), MeasurableSet U →
    MapsTo (RowMomentum.cut x U) ((head j).range : Set x.H.E) (head j).range
  sign : ∀ j, MapsTo x.θ.boundary.symmetry.sign ((head j).range : Set x.H.E) (head j).range
  mate : ∀ j, MapsTo x.θ.boundary.symmetry.mate ((head j).range : Set x.H.E) (head j).range
  rotation : ∀ j (A : Lorentz), A.L (1, 0) = (1, 0) →
    MapsTo (x.F.boost A) ((head j).range : Set x.H.E) (head j).range

variable {x} (lower : ℕ → ℝ) {head : ℕ → Op x.H} (H : Heads x head)

/-- Every full head range is orthogonal to every successor bank of its chain. -/
def HeadVacancyOrthogonal (head : ℕ → Op x.H) : Prop :=
  ∀ i j d {v w : x.H.E}, v ∈ (head i).range →
    (MovingVacancyBanks.bank x (oldStrip p) lateStrip lower (family.key j d).patch).reads w →
    ⟪v, w⟫_ℂ = 0

/-- The source of each successor is the actual head range with the ambient Hilbert norm. -/
abbrev source (j : ℕ) : Hilbert :=
  RowTableSpectrum.closedSubmoduleHilbert (head j).range
    (show IsIdempotentElem (head j) from (H.project j).2).isClosed_range

private def onBall (j : ℕ) : SourceAtRadius (x := x) (recoilRadius j) where
  space := (head j).range
  positiveNumber := H.positiveNumber j
  recoil := H.recoil j
  momentum := H.momentum j
  sign := H.sign j
  mate := H.mate j
  rotation := H.rotation j

/-- Depth zero is inclusion of the full head, and each later depth embeds
the same space into its exact physical vacancy copy. -/
def embed : ℕ → ∀ j, (source H j).E →ₗᵢ[ℂ] x.H.E :=
  withHead (fun j => (head j).range.subtypeₗᵢ)
    (fun d j => MovingVacancyCopies.embedding (oldStrip p) lateStrip (family.key j d)
      (onBall H j) (family.recoil p j d))

private theorem embed_reads (j d : ℕ) (u : (source H j).E) :
    (MovingVacancyBanks.bank x (oldStrip p) lateStrip lower (family.key j d).patch).reads
      (embed p family H (d + 1) j u) :=
  MovingVacancyCopies.reads (oldStrip p) lateStrip (family.key j d)
    (onBall H j) (family.recoil p j d) lower u

private theorem heads_orthogonal {i j : ℕ} (hij : i ≠ j)
    (u : (source H i).E) (v : (source H j).E) : ⟪u.val, v.val⟫_ℂ = 0 := by
  obtain ⟨a, ha⟩ := u.property
  obtain ⟨b, hb⟩ := v.property
  rw [← show head i a = u.val from ha, ← show head j b = v.val from hb,
    ← (head i).adjoint_inner_right, show (head i).adjoint = head i from (H.project i).1.star_eq]
  change ⟪a, (head i * head j) b⟫_ℂ = 0
  rw [H.apart hij, zero_apply, inner_zero_right]

variable (hBank : HeadVacancyOrthogonal p family lower head)

include hBank in
private theorem orthogonal :
    OrthogonalFamily ℂ (fun a : ℕ × ℕ => (source H a.2).E)
      (fun a => embed p family H a.1 a.2) := by
  rintro ⟨d, i⟩ ⟨e, j⟩ hne u v
  cases d with
  | zero =>
    cases e with
    | zero => exact heads_orthogonal H (fun hij => hne (Prod.ext rfl hij)) u v
    | succ e => exact hBank i j e u.property (embed_reads p family lower H j e v)
  | succ d =>
    cases e with
    | zero =>
      exact inner_eq_zero_symm.mp (hBank j i d v.property (embed_reads p family lower H i d u))
    | succ e =>
      have hKey : (family.key i d).patch ≠ (family.key j e).patch := by
        intro h
        obtain ⟨hij, hde⟩ := Prod.mk.inj (family.key_injective (CopyKey.patch_injective h))
        exact hne (Prod.ext (congrArg Nat.succ hde) hij)
      exact VacancyPatchBanks.inner_eq_zero_of_apart x _ _
        (MovingVacancyBanks.apart x (oldStrip p) lateStrip lower hKey)
        (embed_reads p family lower H i d u) (embed_reads p family lower H j e v)

/-- The complete orthogonal levels, with genuine successors between the closed ranges. -/
def levels : ShiftLevels x.H ℕ :=
  BindingCopyShift.levels (embed p family H) (orthogonal p family lower H hBank)

private theorem level_range (d j : ℕ) :
    Set.range ((levels p family lower H hBank).level d j) = Set.range (embed p family H d j) :=
  congrArg (fun K : Submodule ℂ x.H.E => (K : Set x.H.E))
    (BindingCopyShift.rangeProjection_range (embed p family H) d j)

/-- The prescribed physical projection is literally the depth-zero level. -/
theorem head_eq (j : ℕ) : (levels p family lower H hBank).level 0 j = head j := by
  let A := levels p family lower H hBank
  apply range_projection_eq ⟨(A.projection 0 j).2, (A.projection 0 j).1⟩
    ⟨(H.project j).2, (H.project j).1⟩
  rw [level_range p family lower H hBank]
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact u.property
  · intro hv
    exact ⟨⟨v, hv⟩, rfl⟩

/-- Every projected vector at positive depth has the exact physical vacancy read. -/
theorem reads (j d : ℕ) (v : x.H.E) :
    (MovingVacancyBanks.bank x (oldStrip p) lateStrip lower (family.key j d).patch).reads
      ((levels p family lower H hBank).level (d + 1) j v) := by
  have hv : (levels p family lower H hBank).level (d + 1) j v ∈
      Set.range (embed p family H (d + 1) j) := by
    rw [← level_range p family lower H hBank]
    exact ⟨v, rfl⟩
  obtain ⟨u, hu⟩ := hv
  rw [← hu]
  exact embed_reads p family lower H j d u

private theorem common_action (T : x.H.E → x.H.E)
    (hT : ∀ j, MapsTo T ((head j).range : Set x.H.E) (head j).range)
    (hCopy : ∀ j d (u : (source H j).E),
      T (embed p family H (d + 1) j u) =
        embed p family H (d + 1) j ⟨T u.val, hT j u.property⟩) :
    ∃ R : ∀ j, (source H j).E → (source H j).E,
      ∀ d j u, T (embed p family H d j u) = embed p family H d j (R j u) := by
  refine ⟨fun j u => ⟨T u.val, hT j u.property⟩, ?_⟩
  intro d j u
  cases d with
  | zero => rfl
  | succ d => exact hCopy j d u

private theorem actions : SourceActions (embed p family H) where
  momentum U hU := by
    let W := (fun k : Space3 => (c.hbar / c.length) • k) ⁻¹' U
    have hW : MeasurableSet W := ((measurable_const (a := c.hbar / c.length)).smul measurable_id) hU
    rw [← BindingFirstCopies.momentum_cut_eq x U]
    apply common_action p family H (RowMomentum.cut x W) (fun j => H.momentum j W hW)
    intro j d u
    exact MovingVacancyCopies.momentum (oldStrip p) lateStrip (family.key j d)
      (onBall H j) (family.recoil p j d) hW u
  sign := common_action p family H x.θ.boundary.symmetry.sign H.sign fun j d u =>
    MovingVacancyCopies.sign (oldStrip p) lateStrip (family.key j d)
      (onBall H j) (family.recoil p j d) u
  mate := common_action p family H x.θ.boundary.symmetry.mate H.mate fun j d u =>
    MovingVacancyCopies.mate (oldStrip p) lateStrip (family.key j d)
      (onBall H j) (family.recoil p j d) u
  rotation A hA := common_action p family H (x.F.boost A) (fun j => H.rotation j A hA) fun j d u =>
    MovingVacancyCopies.rotation (oldStrip p) lateStrip (family.key j d)
      (onBall H j) (family.recoil p j d) A hA u

include lower in
private theorem embed_lowNumber (d j : ℕ) (u : (source H j).E) :
    lowNumber x (embed p family H d j u) = 0 := by
  cases d with
  | zero =>
    exact lowNumber_eq_zero_of_waves fun n hn =>
      BindingFixedSource.wave_zero x ⟨u.val, H.positiveNumber j u.property⟩ (by omega)
  | succ d =>
    exact BindingChainAssembly.vacancy_lowNumber_zero _ (embed_reads p family lower H j d u)

/-- Momentum, sign, mate and rest rotations intertwine the complete
chains. The physical vacuum is excluded at every level. -/
theorem physicalIntertwining : (levels p family lower H hBank).PhysicalIntertwining :=
  BindingPhysicalLevels.physicalIntertwining _ (orthogonal p family lower H hBank)
    (actions p family H) (embed_lowNumber p family lower H)

/-- Every level kills the whole zero-, one- and two-particle subspace. -/
theorem level_lowNumber_eq_zero (d j : ℕ) (v : x.H.E) :
    (levels p family lower H hBank).level d j (lowNumber x v) = 0 := by
  apply (BindingCopyShift.rangeProjection_eq_zero_iff (embed p family H) d j _).mpr
  intro u
  let L := lowNumber x
  have hAdj : L.adjoint = L := (x.F.number.symm _ measurableSet_Iic).star_eq
  change ⟪embed p family H d j u, L v⟫_ℂ = 0
  rw [← L.adjoint_inner_left, hAdj, show L (embed p family H d j u) = 0 from
    embed_lowNumber p family lower H d j u, inner_zero_left]

/-- A vector orthogonal to the full heads and to every read in the
successor banks is annihilated by all levels of the corresponding chain. -/
theorem level_eq_zero {v : x.H.E} (hHead : ∀ j, head j v = 0)
    (hVacancy : ∀ j d {w : x.H.E},
      (MovingVacancyBanks.bank x (oldStrip p) lateStrip lower (family.key j d).patch).reads w →
      ⟪w, v⟫_ℂ = 0) (d j : ℕ) :
    (levels p family lower H hBank).level d j v = 0 := by
  cases d with
  | zero => rw [head_eq p family lower H hBank, hHead]
  | succ d =>
    apply (BindingCopyShift.rangeProjection_eq_zero_iff (embed p family H) (d + 1) j v).mpr
    intro u
    exact hVacancy j d (embed_reads p family lower H j d u)

end QG.Scalar.Binding.MovingPhysicalLevels
