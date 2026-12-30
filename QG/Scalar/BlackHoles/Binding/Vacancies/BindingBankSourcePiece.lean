import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFrameBankInsert
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBasis
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBallRotation
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate

/-! A physical source piece embedded into one planned vacancy bank, with the
actual Fock symmetries and spectral reads. -/

noncomputable section

open Set QG.ScalarModel QG.Canonical.BindingRanges
open scoped InnerProductSpace
open QG.Scalar.Binding.BindingFrameBankInsert (Plan)
open QG.Scalar.Binding.BindingInternalRotation (representation representation_continuous)
open private BindingFrameBankInsert.Plan.real_slot_reads
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFrameBankInsert

namespace QG.Scalar.Binding.BindingBankSourcePiece

/-- Source conditions for one plan and one fixed scalar sign. The subspace
is taken in the actual Fock Hilbert space, with the physical momentum cut. -/
structure Inputs {c : Constants} (x : Realized c) (P : Plan BindingSourceBasis.index)
    (Q : Submodule ℂ x.H.E) where
  positiveParticles : Q ≤ BindingFixedSource.source x
  ball : ∀ v : Q, RowMomentum.cut x (Metric.ball 0 P.radius) v.val = v.val
  mate : MapsTo x.θ.boundary.symmetry.mate (Q : Set x.H.E) Q
  momentum : ∀ {U : Set Space3}, MeasurableSet U → MapsTo (RowMomentum.cut x U) (Q : Set x.H.E) Q
  rotation : ∀ (A : Lorentz), A.L (1, 0) = (1, 0) → MapsTo (x.F.boost A) (Q : Set x.H.E) Q
  sign : ∀ v : Q, x.θ.boundary.symmetry.sign v.val = P.parity • v.val

namespace Inputs

variable {c : Constants} {x : Realized c} {P : Plan BindingSourceBasis.index}
    {Q : Submodule ℂ x.H.E} (I : Inputs x P Q)

/-- The actual mate on the source of the insertion. -/
def sourceMate : Q ≃ₛₗᵢ[starRingEnd ℂ] Q :=
  BindingSourceMate.restrict x Q I.mate

/-- The recoil embedding followed by the countable Haar coefficient lift. -/
def coefficients : Q →ₗᵢ[ℂ]
    lp (fun _ : BindingSourceBasis.index => VacancyMomentumFrameL2 P.radius) 2 :=
  (bindingHaarScalarLift representation representation_continuous BindingSourceBasis.basis).comp
    (BindingSourceBall.sourceOnBall x P.radius Q I.positiveParticles I.ball)

/-- Real, isometric insertion of the full source piece into its vacancy bank. -/
def embedding : Q →ₗᵢ[ℂ] x.H.E :=
  P.insert x I.sourceMate I.coefficients

/-- One slot of the normalized sum, including its physical mate side. -/
def patchPiece (v : Q) (k : BindingSourceBasis.index) : x.H.E :=
  bindingRealWeight •
    (P.side x k (I.coefficients v k) + P.reflected x k (I.coefficients (I.sourceMate v) k))

theorem patch_hasSum (v : Q) : HasSum (I.patchPiece v) (I.embedding v) :=
  P.insert_hasSum x I.sourceMate I.coefficients v

theorem patch_reads (v : Q) (k : BindingSourceBasis.index) :
    (vacancyFramePatch x P.window (P.label k)).reads (I.patchPiece v k) :=
  BindingFrameBankInsert.Plan.real_slot_reads P x k (I.coefficients v k) (I.coefficients (I.sourceMate v) k)

theorem reads (V : Vacancy x P.window)
    (hV : ∀ k v, (vacancyFramePatch x P.window (P.label k)).reads v → V.reads v) (v : Q) :
    V.reads (I.embedding v) :=
  P.insert_reads x I.sourceMate I.coefficients V hV v

/-- Distinct physical labels give orthogonal source images, including for
overlapping energy windows and the same parity. -/
theorem orthogonal_of_labels {P' : Plan BindingSourceBasis.index} {Q' : Submodule ℂ x.H.E}
    (I' : Inputs x P' Q') (h : ∀ k l, P.label k ≠ P'.label l) (v : Q) (w : Q') :
    ⟪I.embedding v, I'.embedding w⟫_ℂ = 0 :=
  P.insert_orthogonal_of_labels x I.sourceMate I.coefficients P' I'.sourceMate I'.coefficients h v w

/-- The positive and negative physical momentum laws hold on every
measurable mask, with no coefficient-dependent phases. -/
private theorem coefficients_cut {U : Set Space3} (hU : MeasurableSet U) (v : Q)
    (k : BindingSourceBasis.index) :
    I.coefficients ⟨RowMomentum.cut x U v.val, I.momentum hU v.property⟩ k =
      vacancyMomentumFrameCut hU (I.coefficients v k) := by
  let F := BindingSourceBall.sourceOnBall x P.radius Q I.positiveParticles I.ball
  change bindingHaarScalarLift representation representation_continuous BindingSourceBasis.basis
      (F ⟨RowMomentum.cut x U v.val, I.momentum hU v.property⟩) k =
    vacancyMomentumFrameCut hU
      (bindingHaarScalarLift representation representation_continuous BindingSourceBasis.basis (F v) k)
  rw [BindingSourceBall.sourceOnBall_cut x P.radius Q I.positiveParticles I.ball hU v _ rfl]
  exact bindingHaarScalarLift_momentumCut representation representation_continuous
    BindingSourceBasis.basis hU (F v) k

theorem momentumCut {U : Set Space3} (hU : MeasurableSet U) (v : Q) :
    RowMomentum.cut x U (I.embedding v) =
      I.embedding ⟨RowMomentum.cut x U v.val, I.momentum hU v.property⟩ :=
  P.insert_momentumCut x I.sourceMate I.coefficients hU
    (fun w => ⟨RowMomentum.cut x U w.val, I.momentum hU w.property⟩)
    (fun w => ⟨RowMomentum.cut x ((fun q : Space3 => -q) ⁻¹' U) w.val,
      I.momentum (measurable_neg hU) w.property⟩)
    (BindingSourceMate.restrict_momentumCut x Q I.mate hU (I.momentum hU))
    (fun k w => I.coefficients_cut hU w k)
    (fun k w => I.coefficients_cut (measurable_neg hU) w k) v

private theorem coefficients_rotation (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (v : Q)
    (k : BindingSourceBasis.index) :
    I.coefficients ⟨x.F.boost A v.val, I.rotation A hA v.property⟩ k =
      vacancyMomentumFrameCoefficientRotation (vacancyLorentzRotation A hA) (I.coefficients v k) := by
  let F := BindingSourceBall.sourceOnBall x P.radius Q I.positiveParticles I.ball
  change bindingHaarScalarLift representation representation_continuous BindingSourceBasis.basis
      (F ⟨x.F.boost A v.val, I.rotation A hA v.property⟩) k =
    vacancyMomentumFrameCoefficientRotation (vacancyLorentzRotation A hA)
      (bindingHaarScalarLift representation representation_continuous BindingSourceBasis.basis (F v) k)
  rw [BindingSourceBallRotation.sourceOnBall_boost x P.radius Q I.positiveParticles I.ball A hA v _ rfl]
  exact bindingHaarScalarLift_rotation representation representation_continuous
    BindingSourceBasis.basis (vacancyLorentzRotation A hA) (F v) k

theorem embedding_rotation (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (v : Q) :
    x.F.boost A (I.embedding v) =
      I.embedding ⟨x.F.boost A v.val, I.rotation A hA v.property⟩ :=
  P.insert_rotation x I.sourceMate I.coefficients A hA
    (fun w => ⟨x.F.boost A w.val, I.rotation A hA w.property⟩)
    (BindingSourceMate.restrict_rotation x Q I.mate A hA (I.rotation A hA))
    (fun k w => I.coefficients_rotation A hA w k) v

theorem embedding_mate (v : Q) :
    x.θ.boundary.symmetry.mate (I.embedding v) = I.embedding (I.sourceMate v) :=
  P.insert_mate x I.sourceMate I.coefficients
    (BindingSourceMate.restrict_involutive x Q I.mate) v

theorem embedding_sign (v : Q) :
    x.θ.boundary.symmetry.sign (I.embedding v) = P.parity • I.embedding v :=
  P.insert_sign x I.sourceMate I.coefficients v

include I in
theorem sign_mapsTo : MapsTo x.θ.boundary.symmetry.sign (Q : Set x.H.E) Q := by
  intro v hv
  rw [I.sign ⟨v, hv⟩]
  exact Q.smul_mem P.parity hv

theorem sign_intertwines (v : Q) :
    x.θ.boundary.symmetry.sign (I.embedding v) =
      I.embedding ⟨x.θ.boundary.symmetry.sign v.val, I.sign_mapsTo v.property⟩ := by
  have h : (⟨x.θ.boundary.symmetry.sign v.val, I.sign_mapsTo v.property⟩ : Q) = P.parity • v :=
    Subtype.ext (I.sign v)
  calc
    _ = P.parity • I.embedding v := I.embedding_sign v
    _ = I.embedding (P.parity • v) := (I.embedding.map_smul P.parity v).symm
    _ = _ := congrArg I.embedding h.symm

theorem energyWindow {U : Set ℝ} (hU : MeasurableSet U) (hContains : P.bin ⊆ U) (v : Q) :
    x.F.energy.P ((fun e : ℝ => (c.length / c.hbar) * e) ⁻¹' U) (I.embedding v) = I.embedding v :=
  P.insert_energyWindow x I.sourceMate I.coefficients hU hContains v

theorem energyBin (v : Q) :
    x.F.energy.P ((fun e : ℝ => (c.length / c.hbar) * e) ⁻¹' P.bin) (I.embedding v) = I.embedding v :=
  P.insert_energyBin x I.sourceMate I.coefficients v

end Inputs

end QG.Scalar.Binding.BindingBankSourcePiece
