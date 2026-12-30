import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPolarizationCoefficients
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingContractions
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingModulate
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingOddTensor

/-! Frozen symbol division with a uniform compact family of Schwartz remainders. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Metric Set QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission
open scoped SchwartzMap

set_option autoImplicit false

private abbrev CoefficientAperture := ℂ × 𝓢(Space3, ℂ)

private def scaleAperture (v : CoefficientAperture) : 𝓢(Space3, ℂ) := v.1 • v.2

private theorem continuous_scaleAperture : Continuous scaleAperture :=
  continuous_fst.smul continuous_snd

private theorem frozenCoordinates {l : ℝ} (hl : l ≠ 0) (y X : Space3) :
    l • (y + l⁻¹ • X - y) = X := by
  rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hl, one_smul]

/-- Freeze the contractions when the scaled radial residual lies in a compact family. -/
theorem pilotGrazingFrozenDivisionError {U E : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) (hE : IsCompact E)
    {R α : ℝ} (hR : 1 ≤ R) (hα : 0 < α) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∀ l : ℝ, 1 ≤ l →
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → ∀ y p : Space3,
    ‖y‖ ≤ R → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → α*w ≤ ‖grazingCross y p‖^2 →
    ∀ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) →
    let G := fun i j => pilotGrazingModulate l y p (H i j)
    (∀ i j, G i j = G j i) → (∀ x, (∑ i : Axis, G i i x) = 0) →
    (∀ j x, (∑ i : Axis, grazingD i (G i j) x) = 0) →
    (∃ h ∈ E, ∀ X : Space3, let x := y + l⁻¹ • X
      (l:ℂ) * (∑ i : Axis, ∑ j : Axis, (x i:ℂ)*(x j:ℂ)*H i j X) = h X) →
    ∃ f ∈ V, ∀ i j : Axis, ∃ g ∈ V, ∀ X,
      (w:ℂ)*H i j X = pilotGrazingOddSymbol y p i j * f X + (l:ℂ)⁻¹*g X := by
  obtain ⟨C, _, hPolar⟩ := pilotGrazingPolarizationCoefficients hR hα
  obtain ⟨W, hW, hContractions⟩ := pilotGrazingContractionsError hU hE R
  let B := closedBall (0 : ℂ) C
  let K := univ.pi (fun _ : Axis => univ.pi (fun _ : Axis => B ×ˢ U))
  let M := univ.pi (fun _ : Axis => B ×ˢ W) ×ˢ (B ×ˢ W)
  let F (v : Axis → Axis → CoefficientAperture) :=
    ∑ i : Axis, ∑ j : Axis, scaleAperture (v i j)
  let G (v : (Axis → CoefficientAperture) × CoefficientAperture) :=
    (∑ k : Axis, scaleAperture (v.1 k)) + scaleAperture v.2
  have hB := isCompact_closedBall (0 : ℂ) C
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => hB.prod hU))
  have hM : IsCompact M := (isCompact_univ_pi (fun _ => hB.prod hW)).prod (hB.prod hW)
  have hF : Continuous F :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_scaleAperture.comp ((continuous_apply j).comp (continuous_apply i))
  have hG : Continuous G :=
    (continuous_finsetSum _ fun k _ =>
      continuous_scaleAperture.comp ((continuous_apply k).comp continuous_fst)).add
        (continuous_scaleAperture.comp continuous_snd)
  refine ⟨F '' K ∪ G '' M, (hK.image hF).union (hM.image hG), ?_⟩
  intro l hl w hw hw₁ y p hy hp hp₂ hCross H hH packet hSymm hTr hD hRad
  have hl₀ : l ≠ 0 := (zero_lt_one.trans_le hl).ne'
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl₀
  have hCarrier (x : Space3) : grazingCarrierPhase (l^2 • p) (x-y) ≠ 0 :=
    Complex.exp_ne_zero _
  have hSym (X : Space3) (i j : Axis) : H i j X = H j i X := by
    have h := congrFun (hSymm i j) (y + l⁻¹ • X)
    exact mul_left_cancel₀ (hCarrier _) (by simpa only [packet, pilotGrazingModulate, frozenCoordinates hl₀] using h)
  have hTrace (X : Space3) : (∑ i : Axis, H i i X) = 0 := by
    have h := hTr (y + l⁻¹ • X)
    simp only [packet, pilotGrazingModulate, frozenCoordinates hl₀, ← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left (hCarrier _)
  have hDiv (j : Axis) (X : Space3) :
      (∑ i : Axis, ((l:ℂ)^2 * Complex.I * (p i:ℂ) * H i j X +
        (l:ℂ) * grazingD i (H i j) X)) = 0 := by
    have h := hD j (y + l⁻¹ • X)
    simp only [packet, pilotGrazingModulate_partial, frozenCoordinates hl₀, ← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left (hCarrier _)
  obtain ⟨hTransverse, q, hq, hQ⟩ := hContractions l hl y p hy H hH hDiv hRad
  choose P hP hEval using hTransverse
  obtain ⟨L, hL, hCoeff⟩ := hPolar hw hw₁ y p hy hp hp₂ hCross
  let f := F (fun i j => (L i j, H i j))
  refine ⟨f, Or.inl ⟨_, fun i _ j _ => ⟨mem_closedBall_zero_iff.mpr (hL i j), hH i j⟩, rfl⟩, ?_⟩
  intro i j
  obtain ⟨a, b, ha, hb, hSplit⟩ := hCoeff i j
  let g := G (fun k => (a k, P k), (b, q))
  have hg : g ∈ G '' M := ⟨_, ⟨fun k _ => ⟨mem_closedBall_zero_iff.mpr (ha k), hP k⟩,
    ⟨mem_closedBall_zero_iff.mpr hb, hq⟩⟩, rfl⟩
  refine ⟨g, Or.inr hg, fun X => ?_⟩
  have hfEval : f X = ∑ u : Axis, ∑ d : Axis, L u d * H u d X := by
    simp only [f, F, scaleAperture, sum_apply, smul_apply, smul_eq_mul]
  have hCancel (z t : ℂ) : (l:ℂ)⁻¹ * (z * ((l:ℂ) * t)) = z * t := by
    calc
      _ = ((l:ℂ)⁻¹ * (l:ℂ)) * (z * t) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hlC, one_mul]
  have hgEval : (l:ℂ)⁻¹ * g X =
      (∑ k : Axis, a k * (∑ u : Axis, (p u : ℂ) * H u k X)) +
        b * (∑ u : Axis, ∑ d : Axis, (y u : ℂ) * (y d : ℂ) * H u d X) := by
    simp only [g, G, scaleAperture, add_apply, sum_apply, smul_apply, smul_eq_mul, hEval, hQ,
      mul_add, Finset.mul_sum, hCancel]
  rw [hfEval, hgEval]
  have h := hSplit (fun u d => H u d X) (hSym X) (hTrace X)
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- For a modulated odd tensor, freeze the two contractions at the packet centre. -/
theorem pilotGrazingFrozenDivision {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U)
    {R α : ℝ} (hR : 1 ≤ R) (hα : 0 < α) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∀ l : ℝ, 1 ≤ l →
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → ∀ y p : Space3,
    ‖y‖ ≤ R → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → α*w ≤ ‖grazingCross y p‖^2 →
    ∀ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) →
    PilotGrazingOddTensor (fun i j => pilotGrazingModulate l y p (H i j)) →
    ∃ f ∈ V, ∀ i j : Axis, ∃ g ∈ V, ∀ X,
      (w:ℂ)*H i j X = pilotGrazingOddSymbol y p i j * f X + (l:ℂ)⁻¹*g X := by
  obtain ⟨V, hV, h⟩ :=
    pilotGrazingFrozenDivisionError hU (isCompact_singleton (x := (0 : 𝓢(Space3, ℂ)))) hR hα
  refine ⟨V, hV, ?_⟩
  intro l hl w hw hw₁ y p hy hp hp₂ hCross H hH hOdd
  refine h l hl hw hw₁ y p hy hp hp₂ hCross H hH hOdd.symm hOdd.trace hOdd.div
    ⟨0, mem_singleton _, fun X => ?_⟩
  let x := y + l⁻¹ • X
  have hAt : l • (x-y) = X := frozenCoordinates (zero_lt_one.trans_le hl).ne' y X
  have hRad := hOdd.radial x
  simp only [pilotGrazingModulate, hAt,
    mul_left_comm _ (grazingCarrierPhase (l^2 • p) (x-y)), ← Finset.mul_sum] at hRad
  have hZero := (mul_eq_zero.mp hRad).resolve_left (Complex.exp_ne_zero _)
  change (l : ℂ) * (∑ i : Axis, ∑ j : Axis, (x i : ℂ) * (x j : ℂ) * H i j X) = (0 : ℂ)
  rw [hZero, mul_zero]

end QG.Scalar.Measurements.Stations
