import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPolarization
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Bounded coefficients for the transverse and radial tensor contractions. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission
open scoped Classical

set_option autoImplicit false

set_option maxHeartbeats 4000000

private abbrev TensorEntries := Axis → Axis → ℂ

private def symmetricTraceFree : Submodule ℂ TensorEntries where
  carrier := {H | (∀ i j, H i j = H j i) ∧ (∑ i : Axis, H i i) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro H G ⟨hSym, hTrace⟩ ⟨gSym, gTrace⟩
    exact ⟨fun i j => by simp only [Pi.add_apply, hSym i j, gSym i j],
      by simp only [Pi.add_apply, Finset.sum_add_distrib, hTrace, gTrace, add_zero]⟩
  smul_mem' := by
    rintro z H ⟨hSym, hTrace⟩
    exact ⟨fun i j => by simp only [Pi.smul_apply, hSym i j],
      by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hTrace, mul_zero]⟩

private def tensorEntry (i j : Axis) : TensorEntries →ₗ[ℂ] ℂ :=
  (LinearMap.proj (R := ℂ) (φ := fun _ : Axis => ℂ) j).comp
    (LinearMap.proj (R := ℂ) (φ := fun _ : Axis => Axis → ℂ) i)

private def tensorContractions (y p : Space3) : TensorEntries →ₗ[ℂ] ((Axis → ℂ) × ℂ) :=
  (LinearMap.pi (fun k => ∑ i : Axis, (p i : ℂ) • tensorEntry i k)).prod
    (∑ i : Axis, ∑ j : Axis, ((y i : ℂ) * (y j : ℂ)) • tensorEntry i j)

private theorem boundedComplexExtension {V X : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (T : V →ₗ[ℂ] X) (F : V →ₗ[ℂ] ℂ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ H, ‖F H‖ ≤ C * ‖T H‖) :
    ∃ G : X →L[ℂ] ℂ, ‖G‖ ≤ C ∧ ∀ H, G (T H) = F H := by
  obtain ⟨R, hR⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have hRight (z : T.range) : T (R z) = z :=
    congrArg Subtype.val (LinearMap.congr_fun hR z)
  let onImage := F.comp R
  have hImage (z : T.range) : ‖onImage z‖ ≤ C * ‖z‖ := by
    change ‖F (R z)‖ ≤ C * ‖(z : X)‖
    rw [← hRight z]
    exact h _
  obtain ⟨G, hG, hNorm⟩ := exists_extension_norm_eq T.range (onImage.mkContinuous C hImage)
  refine ⟨G, hNorm.trans_le (LinearMap.mkContinuous_norm_le _ hC hImage), fun H => ?_⟩
  refine (hG (T.rangeRestrict H)).trans ?_
  change F (R (T.rangeRestrict H)) = F H
  have hZero := h (R (T.rangeRestrict H) - H)
  rw [map_sub, map_sub, hRight, show (T.rangeRestrict H).val = T H from rfl,
    sub_self, norm_zero, mul_zero] at hZero
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hZero)

/-- After multiplication by the small parameter, the residual is a
uniformly bounded linear combination of the two contractions. -/
theorem pilotGrazingPolarizationCoefficients {R α : ℝ} (hR : 1 ≤ R) (hα : 0 < α) :
    ∃ C ≥ (1:ℝ), ∀ {w : ℝ}, 0 < w → w ≤ 1 → ∀ y p : Space3,
    ‖y‖ ≤ R → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → α*w ≤ ‖grazingCross y p‖^2 →
    ∃ L : Axis → Axis → ℂ, (∀ i j, ‖L i j‖ ≤ C) ∧
    ∀ i j : Axis, ∃ (a : Axis → ℂ) (b : ℂ), (∀ k, ‖a k‖ ≤ C) ∧ ‖b‖ ≤ C ∧
    ∀ H : Axis → Axis → ℂ,
      (∀ i j, H i j = H j i) → (∑ i : Axis, H i i) = 0 →
      (w:ℂ) * H i j - pilotGrazingOddSymbol y p i j * (∑ u : Axis, ∑ d : Axis, L u d * H u d) =
        (∑ k : Axis, a k * (∑ i : Axis, (p i : ℂ) * H i k)) +
        b * (∑ i : Axis, ∑ j : Axis, (y i : ℂ) * (y j : ℂ) * H i j) := by
  obtain ⟨C, hC, polarization⟩ := pilotGrazingPolarization hR hα
  refine ⟨C, hC, ?_⟩
  intro w hw hw₁ y p hy hp hp₂ hCross
  obtain ⟨L₀, hL₀, residualBound⟩ := polarization hw hw₁ y p hy hp hp₂ hCross
  let L (i j : Axis) := (w : ℂ) * L₀ i j
  have hL (i j : Axis) : ‖L i j‖ ≤ C := by
    calc
      ‖L i j‖ = w * ‖L₀ i j‖ := by
        change ‖(w:ℂ) * L₀ i j‖ = w * ‖L₀ i j‖
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw.le]
      _ ≤ w * (C/w) := mul_le_mul_of_nonneg_left (hL₀ i j) hw.le
      _ = C := by rw [mul_comm, div_mul_cancel₀ _ hw.ne']
  refine ⟨L, hL, ?_⟩
  intro i j
  let T := (tensorContractions y p).comp symmetricTraceFree.subtype
  let F : symmetricTraceFree →ₗ[ℂ] ℂ :=
    (((w:ℂ) • tensorEntry i j) - pilotGrazingOddSymbol y p i j •
      (∑ u : Axis, ∑ d : Axis, L u d • tensorEntry u d)).comp symmetricTraceFree.subtype
  have hT (H : symmetricTraceFree) :
      T H = ((fun k : Axis => ∑ u : Axis, (p u : ℂ) * H.val u k),
        ∑ u : Axis, ∑ d : Axis, (y u : ℂ) * (y d : ℂ) * H.val u d) := by
    apply Prod.ext
    · funext k
      simp only [T, tensorContractions, LinearMap.comp_apply, LinearMap.prod_apply,
        Function.prod_apply, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        tensorEntry, LinearMap.proj_apply, Submodule.subtype_apply, smul_eq_mul]
    · simp only [T, tensorContractions, LinearMap.comp_apply, LinearMap.prod_apply,
        Function.prod_apply, LinearMap.sum_apply, LinearMap.smul_apply, tensorEntry,
        LinearMap.proj_apply, Submodule.subtype_apply, smul_eq_mul]
  have hF (H : symmetricTraceFree) :
      F H = (w:ℂ) * H.val i j - pilotGrazingOddSymbol y p i j *
        (∑ u : Axis, ∑ d : Axis, L u d * H.val u d) := by
    simp only [F, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, tensorEntry, LinearMap.proj_apply, Submodule.subtype_apply, smul_eq_mul]
  have hBound (H : symmetricTraceFree) : ‖F H‖ ≤ C * ‖T H‖ := by
    obtain ⟨hSym, hTrace⟩ := H.property
    have hTrans (k : Axis) : ‖∑ u : Axis, (p u : ℂ) * H.val u k‖ ≤ ‖T H‖ := by
      simpa only [hT] using (norm_le_pi_norm (T H).1 k).trans (norm_fst_le (T H))
    have hRad : ‖∑ u : Axis, ∑ d : Axis, (y u : ℂ) * (y d : ℂ) * H.val u d‖ ≤ ‖T H‖ := by
      simpa only [hT] using norm_snd_le (T H)
    have hSum : (∑ u : Axis, ∑ d : Axis, L u d * H.val u d) =
        (w:ℂ) * (∑ u : Axis, ∑ d : Axis, L₀ u d * H.val u d) := by
      simp only [L, Finset.mul_sum, mul_assoc]
    calc
      ‖F H‖ = w * ‖H.val i j - pilotGrazingOddSymbol y p i j *
          (∑ u : Axis, ∑ d : Axis, L₀ u d * H.val u d)‖ := by
        have hScaled : F H = (w:ℂ) * (H.val i j - pilotGrazingOddSymbol y p i j *
            (∑ u : Axis, ∑ d : Axis, L₀ u d * H.val u d)) := by
          rw [hF, hSum]
          ring
        rw [hScaled, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw.le]
      _ ≤ w * (C/w * ‖T H‖) := mul_le_mul_of_nonneg_left
        (residualBound H.val (norm_nonneg _) hSym hTrace hTrans hRad i j) hw.le
      _ = C * ‖T H‖ := by rw [← mul_assoc, mul_comm w, div_mul_cancel₀ _ hw.ne']
  obtain ⟨G, hG, hExtend⟩ := boundedComplexExtension T F (zero_le_one.trans hC) hBound
  let transverse (k : Axis) : (Axis → ℂ) × ℂ := (Pi.single k 1, 0)
  let radial : (Axis → ℂ) × ℂ := (0, 1)
  have hTransverse (k : Axis) : ‖transverse k‖ = 1 := by
    simp [transverse, Prod.norm_def, Pi.norm_single]
  have hRadial : ‖radial‖ = 1 := by simp [radial, Prod.norm_def]
  refine ⟨fun k => G (transverse k), G radial, fun k => ?_, ?_, ?_⟩
  · exact ((G.le_opNorm _).trans_eq (by rw [hTransverse, mul_one])).trans hG
  · exact ((G.le_opNorm _).trans_eq (by rw [hRadial, mul_one])).trans hG
  · intro H hSym hTrace
    let HH : symmetricTraceFree := ⟨H, hSym, hTrace⟩
    let u := (T HH).1
    let v := (T HH).2
    have hExpand : (∑ k : Axis, u k • transverse k) = (u, (0:ℂ)) := by
      apply Prod.ext
      · simp only [Prod.fst_sum, Prod.smul_fst, transverse, ← Pi.single_smul', smul_eq_mul,
          mul_one, Finset.univ_sum_single]
      · simp [transverse, Prod.snd_sum]
    have hRadialScale : v • radial = (0, v) := by simp [radial]
    have hBasis : G (T HH) = (∑ k : Axis, G (transverse k) * u k) + G radial * v := by
      calc
        G (T HH) = G ((u, (0:ℂ)) + (0, v)) := by simp [u, v]
        _ = G (u, (0:ℂ)) + G (0, v) := map_add _ _ _
        _ = _ := by
          rw [← hExpand, ← hRadialScale, map_sum]
          simp only [map_smul, smul_eq_mul, mul_comm]
    have hF' := (hF HH).symm.trans ((hExtend HH).symm.trans hBasis)
    simpa only [HH, u, v, hT] using hF'

end QG.Scalar.Measurements.Stations
