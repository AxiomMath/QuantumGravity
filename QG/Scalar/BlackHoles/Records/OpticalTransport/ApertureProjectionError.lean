import QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureEigen
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! The rejected part of a wave at the actual threshold aperture is
controlled by its pre-projection aperture defect. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Records

open Module.End ScalarModel ScalarModel.BH ScalarModel.BH.Driven

private theorem norm_restrict_complement_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} (hTc : IsCompactOperator T)
    (hT : T.IsPositive) (V : Submodule ℂ E) (hInv : ∀ v ∈ Vᗮ, T v ∈ Vᗮ)
    {r : ℝ} (hr : 0 < r) (hFull : ∀ v (s : ℝ), r ≤ s → T v = (s : ℂ) • v → v ∈ V) :
    ‖T.restrict hInv‖ ≤ r := by
  let S := T.restrict hInv
  change ‖S‖ ≤ r
  by_cases hSpace : Subsingleton Vᗮ
  · refine S.opNorm_le_bound hr.le fun v => ?_
    rw [hSpace.elim (S v) 0]
    simpa only [_root_.norm_zero] using mul_nonneg hr.le (norm_nonneg v)
  · let : Nontrivial Vᗮ := not_subsingleton_iff_nontrivial.mp hSpace
    have hSp : S.IsPositive := by
      rw [ContinuousLinearMap.isPositive_iff_complex] at hT ⊢
      intro v
      exact hT v.val
    by_contra! hn
    have hSpec := spectrum.algebraMap_mem ℂ
      (CStarAlgebra.norm_mem_spectrum_of_nonneg S (ContinuousLinearMap.nonneg_iff_isPositive.mpr hSp))
    have hSc : IsCompactOperator S := hTc.restrict' hInv
    have hEig := (hSc.hasEigenvalue_iff_mem_spectrum
      (Complex.ofReal_ne_zero.mpr (hr.trans hn).ne')).mpr hSpec
    obtain ⟨v, hv⟩ := hEig.exists_hasEigenvector
    have he : T (v : E) = (‖S‖ : ℂ) • (v : E) := congrArg Subtype.val hv.apply_eq_smul
    have hV := hFull v ‖S‖ hn.le he
    have hzero : (v : E) = 0 := Submodule.disjoint_def.mp V.orthogonal_disjoint _ hV v.property
    exact hv.2 (Subtype.ext hzero)

/-- The spatial projection onto a finite list of radial waves. -/
def apertureSpanProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {n : ℕ} (e : Fin n → E) : E →L[ℂ] E := by
  let : FiniteDimensional ℂ (Submodule.span ℂ (Set.range e)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
  exact (Submodule.span ℂ (Set.range e)).starProjection

private theorem thresholdProjection_error {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} (hTc : IsCompactOperator T)
    (hT : T.IsPositive) {n : ℕ} (e : Fin n → E)
    (hEig : ∀ j, ∃ s : ℝ, T (e j) = (s : ℂ) • e j)
    {r : ℝ} (hr : 0 < r)
    (hFull : ∀ v (s : ℝ), r ≤ s → T v = (s : ℂ) • v → v ∈ Submodule.span ℂ (Set.range e))
    (v : E) :
    (1 - r) * ‖v - apertureSpanProjection e v‖ ≤ ‖v - T v‖ := by
  let V := Submodule.span ℂ (Set.range e)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
  change (1 - r) * ‖v - V.starProjection v‖ ≤ _
  have hV : ∀ v ∈ V, T v ∈ V := by
    intro w hw
    refine Submodule.span_induction (p := fun z _ => T z ∈ V) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, rfl⟩
      obtain ⟨s, hs⟩ := hEig j
      exact hs.symm ▸ V.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
    · rw [map_zero]
      exact V.zero_mem
    · intro a b _ _ ha hb
      rw [map_add]
      exact V.add_mem ha hb
    · intro a b _ hb
      rw [map_smul]
      exact V.smul_mem a hb
  have hO : ∀ v ∈ Vᗮ, T v ∈ Vᗮ := by
    intro y hy
    rw [Submodule.mem_orthogonal] at hy ⊢
    intro w hw
    exact (hT.isSymmetric w y).symm.trans (hy _ (hV w hw))
  have hNorm := norm_restrict_complement_le hTc hT V hO hr hFull
  let w := Vᗮ.starProjection v
  have hW : w = v - V.starProjection v := V.starProjection_orthogonal_val v
  have hTw : ‖T w‖ ≤ r * ‖w‖ := by
    let y : Vᗮ := ⟨w, Vᗮ.starProjection_apply_mem v⟩
    exact ((T.restrict hO).le_opNorm y).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg y))
  have hProj : Vᗮ.starProjection (v - T v) = w - T w := by
    have hz : Vᗮ.starProjection (T (V.starProjection v)) = 0 := by
      apply Submodule.starProjection_orthogonal_apply_eq_zero
      exact hV _ (V.starProjection_apply_mem v)
    have ht : Vᗮ.starProjection (T w) = T w :=
      Submodule.starProjection_eq_self_iff.mpr (hO _ (Vᗮ.starProjection_apply_mem v))
    have hsum : T v = T (V.starProjection v) + T w := by
      rw [← map_add, hW]
      congr 1
      abel
    rw [map_sub, hsum, map_add, hz, ht, zero_add]
  have hBound := Vᗮ.norm_starProjection_apply_le (v - T v)
  rw [hProj] at hBound
  rw [← hW]
  have ht := norm_sub_le_norm_sub_add_norm_sub w (T w) 0
  simp only [sub_zero] at ht
  linarith

local notation "WaveL2" => (ℝ →₂[volume] ℂ)

/-- The canonical finite aperture retains any near-fixed packet with at
most twice its aperture defect in radial Lebesgue L². This estimate also
holds when the retained subspace is empty. -/
theorem aperture_eigenfamily_with_projection_error {d : Mesh} {R : ℝ} (a : Aperture d R) :
    ∃ (n : ℕ) (e : Fin n → WaveL2),
      Orthonormal ℂ e ∧
      (∀ j, ∃ r ≥ (1 : ℝ) / 2, apertureOperator a (e j) = r • e j) ∧
      (∀ (v : WaveL2) (r : ℝ), (1 : ℝ) / 2 ≤ r → apertureOperator a v = r • v →
        v ∈ Submodule.span ℂ (Set.range e)) ∧
      ∀ v, ‖v - apertureSpanProjection e v‖ ≤
        2 * ‖v - apertureOperator a v‖ := by
  obtain ⟨n, e, hOrtho, hEig, hFull⟩ := aperture_eigenfamily a
  refine ⟨n, e, hOrtho, hEig, hFull, ?_⟩
  intro v
  have hT : (apertureOperator a).IsPositive := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mp
    change 0 ≤ star (apertureSpatialRestriction a) * apertureSpatialRestriction a
    exact star_mul_self_nonneg _
  have h := thresholdProjection_error (apertureOperator_isCompactOperator a) hT e
    (fun j => by
      obtain ⟨r, _, hr⟩ := hEig j
      exact ⟨r, by rwa [← algebraMap_smul ℂ r] at hr⟩)
    (by norm_num : (0 : ℝ) < 1 / 2)
    (fun f r hr hf => hFull f r hr (by rwa [← algebraMap_smul ℂ r])) v
  linarith

end QG.Scalar.Records
