import QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingCopyShift
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedSource
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation
import QG.Boson.Vacuum

/-! Construct the physical shift levels from Hilbert-space copies of the
canonical first rows and assigned strips. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges (stripWindow)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.BindingPhysicalLevels

open BindingChainAssembly (stripProjection lowNumber)
open private project_row from QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedCompression
open private fixedProjection from QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadBins
open private strip_project strip_below_fixed lowNumber_eq_zero_of_waves
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly
open private vacancyInverse_rest vacancyFock_boost_inverse_coherent
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b} {j : ℕ}
  (G : FixedCompression.Inputs p x j)

/-- The first-chain source is the actual fixed row with its inherited norm. -/
abbrev firstSource (m : ℕ) : Hilbert :=
  RowTableSpectrum.closedSubmoduleHilbert (G.fixedRow m).range
    (show IsIdempotentElem (G.fixedRow m) from (project_row G m).2).isClosed_range

/-- The assigned-chain source is the entire compressed strip in the fixed row. -/
abbrev assignedSource (a : ℕ × ℕ) : Hilbert :=
  RowTableSpectrum.closedSubmoduleHilbert (stripProjection G a.1 a.2).range
    (strip_project (G := G) a.1 a.2).isIdempotentElem.isClosed_range

/-- The first head embeds the fixed row by its inclusion. -/
def firstHead (m : ℕ) : (firstSource G m).E →ₗᵢ[ℂ] x.H.E :=
  (G.fixedRow m).range.subtypeₗᵢ

/-- The assigned head is the supplied head operator restricted to the strip. -/
def assignedHead (head : Op x.H) (headNorm : ∀ v, ‖head v‖ = ‖G.fixed v‖)
    (a : ℕ × ℕ) : (assignedSource G a).E →ₗᵢ[ℂ] x.H.E where
  toLinearMap := head.toLinearMap.comp (stripProjection G a.1 a.2).range.subtype
  norm_map' u := by
    have hf : G.fixed * stripProjection G a.1 a.2 = stripProjection G a.1 a.2 := by
      have hFixed := (fixedProjection G).isSelfAdjoint.star_eq
      have hStrip := (strip_project (G := G) a.1 a.2).isSelfAdjoint.star_eq
      simpa only [star_mul, hFixed, hStrip] using
        congrArg star (strip_below_fixed (G := G) a.1 a.2)
    obtain ⟨v, hv⟩ := u.property
    change ‖head u.val‖ = ‖u.val‖
    rw [headNorm, ← hv]
    exact congrArg norm (DFunLike.congr_fun hf v)

/-- Prepend a canonical head to the physical successor copies. -/
def withHead {ι : Type} {source : ι → Hilbert}
    (head : ∀ i, (source i).E →ₗᵢ[ℂ] x.H.E)
    (next : ℕ → ∀ i, (source i).E →ₗᵢ[ℂ] x.H.E) :
    ℕ → ∀ i, (source i).E →ₗᵢ[ℂ] x.H.E
  | 0 => head
  | d + 1 => next d

section LocalActions

variable {ι : Type} {source : ι → Hilbert}
  (embed : ℕ → ∀ i, (source i).E →ₗᵢ[ℂ] x.H.E)

/-- Each physical transformation has a single action on each source, shared
by the head and all successor copies. The equality is on the embedded vectors. -/
structure SourceActions : Prop where
  momentum : ∀ U : Set Space3, MeasurableSet U →
    ∃ R : ∀ i, (source i).E → (source i).E, ∀ d i u,
      x.F.charge.P (Prod.snd ⁻¹' U) (embed d i u) = embed d i (R i u)
  sign : ∃ R : ∀ i, (source i).E → (source i).E, ∀ d i u,
    x.θ.boundary.symmetry.sign (embed d i u) = embed d i (R i u)
  mate : ∃ R : ∀ i, (source i).E → (source i).E, ∀ d i u,
    x.θ.boundary.symmetry.mate (embed d i u) = embed d i (R i u)
  rotation : ∀ A : Lorentz, A.L (1, 0) = (1, 0) →
    ∃ R : ∀ i, (source i).E → (source i).E, ∀ d i u,
      x.F.boost A (embed d i u) = embed d i (R i u)

private theorem sign_involutive {H : Hilbert} {hbar : ℝ} {F : Fock H hbar}
    (M : Symmetries F) : Function.Involutive M.sign := by
  have h : unitaryOp M.sign * unitaryOp M.sign = 1 := by
    apply ContinuousLinearMap.ext_on F.total
    rintro _ ⟨a, ha, rfl⟩
    change M.sign (M.sign (F.expVec a)) = F.expVec a
    rw [M.onSign a ha, M.onSign _ (QG.Boson.sign_valid ha), QG.Boson.sign_involutive]
  exact DFunLike.congr_fun h

private theorem boost_right_inverse {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) (A : Lorentz)
    (v : H.E) : F.boost A (F.boost (QG.Boson.inverseBoost A) v) = v := by
  have h : unitaryOp (F.boost A) * unitaryOp (F.boost (QG.Boson.inverseBoost A)) = 1 := by
    apply ContinuousLinearMap.ext_on F.total
    rintro _ ⟨a, ha, rfl⟩
    change F.boost A (F.boost (QG.Boson.inverseBoost A) (F.expVec a)) = F.expVec a
    rw [F.helicity _ a ha, vacancyFock_boost_inverse_coherent F A a ha]
  exact DFunLike.congr_fun h v

private theorem source_onto (T S : x.H.E → x.H.E)
    (R Q : ∀ i, (source i).E → (source i).E)
    (hT : ∀ i u, T (embed 0 i u) = embed 0 i (R i u))
    (hS : ∀ i u, S (embed 0 i u) = embed 0 i (Q i u))
    (inv : Function.RightInverse S T) (i : ι) : Function.Surjective (R i) := by
  intro u
  refine ⟨Q i u, (embed 0 i).injective ?_⟩
  rw [← hT, ← hS, inv]

private theorem lowNumber_vacuum : lowNumber x x.F.o = x.F.o := by
  apply (RowTableSpectrum.sectors x).ext
  intro n
  change x.F.wave n (lowNumber x x.F.o) =ᵐ[volume] x.F.wave n x.F.o
  have hc := x.F.count (Iic (2 : ℝ)) measurableSet_Iic n x.F.o
  by_cases hn : (n : ℝ) ∈ Iic (2 : ℝ)
  · filter_upwards [hc] with k hk
    simpa only [lowNumber, ite_eq_left hn] using hk
  · have hn₀ : n ≠ 0 := fun h => hn (by simp [h])
    filter_upwards [hc, QG.Boson.vacuum_positive x.F hn₀] with k hk hv
    simpa only [lowNumber, ite_eq_right hn, hv, Pi.zero_apply] using hk

/-- The closed copy ranges and their successors intertwine the physical
actions. The vacuum condition follows from the ordinary low-number cut. -/
theorem physicalIntertwining
    (orthogonal : OrthogonalFamily ℂ (fun a : ℕ × ι => (source a.2).E)
      (fun a => embed a.1 a.2))
    (action : SourceActions embed)
    (hLow : ∀ d i u, lowNumber x (embed d i u) = 0) :
    (BindingCopyShift.levels embed orthogonal).PhysicalIntertwining := by
  constructor
  · intro d i
    apply (BindingCopyShift.rangeProjection_eq_zero_iff embed d i x.F.o).mpr
    intro u
    let L := lowNumber x
    have hAdj : L.adjoint = L := (x.F.number.symm _ measurableSet_Iic).star_eq
    rw [← lowNumber_vacuum (x := x)]
    change ⟪embed d i u, L x.F.o⟫_ℂ = 0
    rw [← L.adjoint_inner_left, hAdj, show L (embed d i u) = 0 from hLow d i u, inner_zero_left]
  · intro U hU
    obtain ⟨R, hR⟩ := action.momentum U hU
    exact BindingCopyShift.localIntertwining_of_selfAdjoint embed orthogonal _
      (x.F.charge.symm _ (measurable_snd hU)) R hR
  · obtain ⟨R, hR⟩ := action.sign
    let M := x.θ.boundary.symmetry
    exact BindingCopyShift.localIntertwining_of_unitary embed orthogonal M.sign R
      (source_onto embed M.sign M.sign R R (hR 0) (hR 0) (sign_involutive M)) hR
  · obtain ⟨R, hR⟩ := action.mate
    let M := x.θ.boundary.symmetry
    exact BindingCopyShift.localIntertwining_of_mate embed orthogonal M R
      (source_onto embed M.mate M.mate R R (hR 0) (hR 0) M.involutive) hR
  · intro A hA
    obtain ⟨R, hR⟩ := action.rotation A hA
    obtain ⟨Q, hQ⟩ := action.rotation (QG.Boson.inverseBoost A) (vacancyInverse_rest A hA)
    exact BindingCopyShift.localIntertwining_of_unitary embed orthogonal (x.F.boost A) R
      (source_onto embed (x.F.boost A) (x.F.boost (QG.Boson.inverseBoost A))
        R Q (hR 0) (hQ 0) (boost_right_inverse x.F A)) hR

private theorem level_range
    (orthogonal : OrthogonalFamily ℂ (fun a : ℕ × ι => (source a.2).E)
      (fun a => embed a.1 a.2)) (d : ℕ) (i : ι) :
    Set.range ((BindingCopyShift.levels embed orthogonal).level d i) = Set.range (embed d i) :=
  congrArg (fun K : Submodule ℂ x.H.E => (K : Set x.H.E))
    (BindingCopyShift.rangeProjection_range embed d i)

end LocalActions

/-- Data of the physical successor copies and their exact patchwise reads.
The two depth-zero copies are constructed from the fixed projections and head. -/
structure Data where
  head : Op x.H
  headNorm : ∀ v, ‖head v‖ = ‖G.fixed v‖
  firstNext : ℕ → ∀ m, (firstSource G m).E →ₗᵢ[ℂ] x.H.E
  assignedNext : ℕ → ∀ a, (assignedSource G a).E →ₗᵢ[ℂ] x.H.E
  firstOrthogonal : OrthogonalFamily ℂ (fun a : ℕ × ℕ => (firstSource G a.2).E)
    (fun a => withHead (firstHead G) firstNext a.1 a.2)
  assignedOrthogonal : OrthogonalFamily ℂ (fun a : ℕ × (ℕ × ℕ) => (assignedSource G a.2).E)
    (fun a => withHead (assignedHead G head headNorm) assignedNext a.1 a.2)
  firstActions : SourceActions (withHead (firstHead G) firstNext)
  assignedActions : SourceActions (withHead (assignedHead G head headNorm) assignedNext)
  firstReads : ∀ m d (u : (firstSource G m).E),
    ∃ a : ℕ → x.H.E, HasSum a (firstNext d m u) ∧ ∀ k,
      (vacancyFramePatch x (stripWindow (BindingHeadSupport.firstStrip m))
        (BindingVacancyBanks.firstLabel ((m, d), k))).reads (a k)
  assignedReads : ∀ m i d (u : (assignedSource G (m, i)).E),
    ∃ a : Fin (BindingMesh.count i) × ℕ → x.H.E,
      HasSum a (withHead (assignedHead G head headNorm) assignedNext d (m, i) u) ∧ ∀ k,
        (vacancyFramePatch x (stripWindow i)
          (BindingVacancyBanks.assignedLabel ((i, m, d), BindingVacancyBanks.assignedSlot i k))).reads (a k)

variable {G} (D : Data G)

/-- The first chain's isometric embedding at every depth. -/
abbrev firstEmbed := withHead (firstHead G) D.firstNext

/-- The assigned chain's isometric embedding at every depth. -/
abbrev assignedEmbed := withHead (assignedHead G D.head D.headNorm) D.assignedNext

/-- The unilateral levels on the actual orthogonal first copies. -/
def firstLevels : ShiftLevels x.H ℕ :=
  BindingCopyShift.levels (firstEmbed D) D.firstOrthogonal

/-- The unilateral levels on the actual orthogonal assigned copies. -/
def assignedLevels : ShiftLevels x.H (ℕ × ℕ) :=
  BindingCopyShift.levels (assignedEmbed D) D.assignedOrthogonal

private theorem first_low (d m : ℕ) (u : (firstSource G m).E) :
    lowNumber x (firstEmbed D d m u) = 0 := by
  cases d with
  | zero =>
    obtain ⟨v, hv⟩ := u.property
    change lowNumber x u.val = 0
    rw [← hv]
    let w : BindingFixedSource.source x := ⟨G.fixedRow m v, BindingFixedSource.fixedRow_mem G m v⟩
    exact lowNumber_eq_zero_of_waves (fun n hn => BindingFixedSource.wave_zero x w (by omega))
  | succ d =>
    obtain ⟨a, ha, hreads⟩ := D.firstReads m d u
    exact BindingChainAssembly.vacancy_lowNumber_zero _ (BindingVacancyBanks.first_reads_hasSum x m d ha hreads)

private theorem assigned_low (d : ℕ) (a : ℕ × ℕ) (u : (assignedSource G a).E) :
    lowNumber x (assignedEmbed D d a u) = 0 := by
  obtain ⟨m, i⟩ := a
  obtain ⟨a, ha, hreads⟩ := D.assignedReads m i d u
  exact BindingChainAssembly.vacancy_lowNumber_zero _ (BindingVacancyBanks.assigned_reads_hasSum x i m d ha hreads)

/-- The complete chain assembly data with canonical heads, local physical
intertwining, and exact patchwise norm sums on the constructed copy ranges. -/
def inputs : BindingChainAssembly.Inputs G where
  head := D.head
  headNorm := D.headNorm
  first := firstLevels D
  assigned := assignedLevels D
  firstIntertwining :=
    physicalIntertwining (firstEmbed D) D.firstOrthogonal D.firstActions (first_low D)
  assignedIntertwining :=
    physicalIntertwining (assignedEmbed D) D.assignedOrthogonal D.assignedActions (assigned_low D)
  firstHeadRange m := by
    rw [show Set.range ((firstLevels D).level 0 m) = Set.range (firstEmbed D 0 m) from
      level_range _ D.firstOrthogonal 0 m]
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      exact u.property
    · rintro ⟨u, rfl⟩
      exact ⟨⟨G.fixedRow m u, ⟨u, rfl⟩⟩, rfl⟩
  assignedHeadRange m i := by
    rw [show Set.range ((assignedLevels D).level 0 (m, i)) = Set.range (assignedEmbed D 0 (m, i)) from
      level_range _ D.assignedOrthogonal 0 (m, i)]
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨w, hw⟩ := u.property
      exact ⟨w, congrArg D.head hw⟩
    · rintro ⟨u, rfl⟩
      exact ⟨⟨stripProjection G m i u, ⟨u, rfl⟩⟩, rfl⟩
  firstCopies m d v hv := by
    rw [show Set.range ((firstLevels D).level (d + 1) m) = Set.range (firstEmbed D (d + 1) m) from
      level_range _ D.firstOrthogonal (d + 1) m] at hv
    obtain ⟨u, rfl⟩ := hv
    exact D.firstReads m d u
  assignedCopies m i d v hv := by
    rw [show Set.range ((assignedLevels D).level d (m, i)) = Set.range (assignedEmbed D d (m, i)) from
      level_range _ D.assignedOrthogonal d (m, i)] at hv
    obtain ⟨u, rfl⟩ := hv
    exact D.assignedReads m i d u

end QG.Scalar.Binding.BindingPhysicalLevels
