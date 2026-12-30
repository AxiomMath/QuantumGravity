import QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedSpectrumAssembly
import QG.Scalar.Scattering.UpperClock.Operators.UpperJointTrialSpectrum

/-! Joint energy and momentum resolutions on the actual orthogonal trial rows. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering

open QG.Scalar.Binding
open FixedSpectrumAssembly (restrictOp restrictOp_apply restrictOp_projection)
open BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_operator boundedSpectrum_commutes)

variable {H : Hilbert} (D : FixedRowHilbertSum H)

variable {X : Type} [MeasurableSpace X] (P : Spectral H X) (i : Option ℕ)
  (hP : ∀ B, MeasurableSet B → Commute (D.projection i) (P.P B))

private def rowEvent (B : Set X) : Op (D.block i) :=
  if hB : MeasurableSet B then restrictOp D (P.P B) i (hP B hB) else 0

private theorem rowEvent_apply {B : Set X} (hB : MeasurableSet B) (v : (D.block i).E) :
    (rowEvent D P i hP B v).val = P.P B v.val := by
  rw [rowEvent, dite_eq_left hB]
  rfl

private def rowPVM : PVM (D.block i) X where
  P := rowEvent D P i hP
  unit := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    rw [rowEvent_apply _ _ _ _ MeasurableSet.univ, P.unit]
    rfl
  symm B hB := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro v w
    change ⟪(rowEvent D P i hP B v).val, w.val⟫_ℂ =
      ⟪v.val, (rowEvent D P i hP B w).val⟫_ℂ
    rw [rowEvent_apply _ _ _ _ hB, rowEvent_apply _ _ _ _ hB]
    exact (P.symm B hB).isSymmetric v.val w.val
  inter B C hB hC := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    change (rowEvent D P i hP (B ∩ C) v).val =
      (rowEvent D P i hP B (rowEvent D P i hP C v)).val
    rw [rowEvent_apply _ _ _ _ (hB.inter hC), rowEvent_apply _ _ _ _ hB,
      rowEvent_apply _ _ _ _ hC, P.inter B C hB hC]
    rfl
  add B hB hd v := by
    have hs := P.add B hB hd v.val
    change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, P.P (B n) v.val)
      atTop (𝓝 (P.P (⋃ n, B n) v.val)) at hs
    change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, rowEvent D P i hP (B n) v)
      atTop (𝓝 (rowEvent D P i hP (⋃ n, B n) v))
    apply tendsto_subtype_rng.mpr
    simpa only [Submodule.coe_sum, rowEvent_apply _ _ _ _ (hB _),
      rowEvent_apply _ _ _ _ (MeasurableSet.iUnion hB)] using hs
  law v := P.law v.val
  finite v := P.finite v.val
  mass v B hB := by
    change (P.law v.val).real B = ‖(rowEvent D P i hP B v).val‖ ^ 2
    rw [rowEvent_apply _ _ _ _ hB, P.mass _ _ hB]

/-- The restriction of a spectral resolution to a reducing row. -/
def trialRowResolution : Spectral (D.block i) X := (rowPVM D P i hP).spectral

theorem trialRowResolution_cut {B : Set X} (hB : MeasurableSet B) :
    (trialRowResolution D P i hP).P B = restrictOp D (P.P B) i (hP B hB) := by
  change rowEvent D P i hP B = _
  rw [rowEvent, dite_eq_left hB]

private theorem spectralProjection (B : Set X) (hB : MeasurableSet B) :
    IsStarProjection (P.P B) := by
  refine ⟨?_, P.symm B hB⟩
  change P.P B * P.P B = P.P B
  rw [← P.inter B B hB hB, Set.inter_self]

/-- On a reducing row the bounded energy and spatial events admit a joint
resolution. A common reducing projection on the row also reduces every
joint event. -/
theorem exists_trialRowJoint (M : Spectral H Space3) (i : Option ℕ)
    (hM : ∀ B, MeasurableSet B → Commute (D.projection i) (M.P B))
    (T : Op (D.block i)) (hT : IsSelfAdjoint T)
    (hTM : ∀ B (hB : MeasurableSet B), Commute T (restrictOp D (M.P B) i (hM B hB))) :
    ∃ J : Spectral (D.block i) Four,
      (∀ U, MeasurableSet U → J.P (Prod.fst ⁻¹' U) = (boundedSpectrum T hT).P U) ∧
      (∀ B (hB : MeasurableSet B), J.P (Prod.snd ⁻¹' B) = restrictOp D (M.P B) i (hM B hB)) ∧
      (∀ Q : Op (D.block i), IsStarProjection Q → Commute T Q →
        (∀ B (hB : MeasurableSet B), Commute Q (restrictOp D (M.P B) i (hM B hB))) →
        ∀ B, MeasurableSet B → Commute Q (J.P B)) := by
  let Mᵢ := trialRowResolution D M i hM
  have hEM (U : Set ℝ) (B : Set Space3) (hU : MeasurableSet U) (hB : MeasurableSet B) :
      Commute ((boundedSpectrum T hT).P U) (Mᵢ.P B) := by
    rw [trialRowResolution_cut _ _ _ _ hB]
    exact boundedSpectrum_commutes T hT _ (restrictOp_projection D _ (spectralProjection M B hB) i
      (hM B hB)) (hTM B hB) hU
  obtain ⟨J, hJE, hJM, hReduce⟩ :=
    exists_boundedEnergy_spatialJoint (boundedSpectrum T hT) T hT
      (boundedSpectrum_operator T hT) Mᵢ hEM
  refine ⟨J, hJE, fun B hB => (hJM B hB).trans (trialRowResolution_cut D M i hM hB), ?_⟩
  intro Q hQ hTQ hQM B hB
  exact hReduce Q hQ (fun U hU => (boundedSpectrum_commutes T hT Q hQ hTQ hU).symm)
    (fun U hU => by rw [trialRowResolution_cut D M i hM hU]; exact hQM U hU) B hB

end QG.Scalar.Scattering
