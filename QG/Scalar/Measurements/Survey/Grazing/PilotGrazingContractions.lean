import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSchwartzFourier

/-! Compact Schwartz families for the rescaled divergence and radial contractions. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Metric Set QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission
open scoped SchwartzMap

set_option autoImplicit false

/-- Bound the frozen contractions when the scaled radial residual lies in a compact family. -/
theorem pilotGrazingContractionsError {U E : Set 𝓢(Space3, ℂ)}
    (hU : IsCompact U) (hE : IsCompact E) (R : ℝ) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∀ l : ℝ, 1 ≤ l →
    ∀ y p : Space3, ‖y‖ ≤ R → ∀ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) →
    (∀ j (X : Space3), (∑ i : Axis, ((l:ℂ)^2 * Complex.I * (p i:ℂ) * H i j X +
      (l:ℂ) * grazingD i (H i j) X)) = 0) →
    (∃ h ∈ E, ∀ X : Space3, let x := y + l⁻¹ • X
      (l:ℂ) * (∑ i : Axis, ∑ j : Axis, (x i:ℂ)*(x j:ℂ)*H i j X) = h X) →
    (∀ j, ∃ f ∈ V, ∀ X, f X = (l:ℂ) * (∑ i : Axis, (p i:ℂ)*H i j X)) ∧
    ∃ g ∈ V, ∀ X, g X = (l:ℂ) * (∑ i : Axis, ∑ j : Axis, (y i:ℂ)*(y j:ℂ)*H i j X) := by
  let S : Set (Axis → 𝓢(Space3, ℂ)) := univ.pi (fun _ => U)
  let T : Set (Axis → Axis → 𝓢(Space3, ℂ)) := univ.pi (fun _ => S)
  let F (u : Axis → 𝓢(Space3, ℂ)) := Complex.I • ∑ i : Axis, grazingSchwartzD i (u i)
  let G (v : Space3 × ℝ × (Axis → Axis → 𝓢(Space3, ℂ))) :=
    -(∑ i : Axis, ∑ j : Axis,
      ((v.1 i : ℂ) • grazingSchwartzX j (v.2.2 i j) +
      (v.1 j : ℂ) • grazingSchwartzX i (v.2.2 i j) +
      (v.2.1 : ℂ) • grazingSchwartzX i (grazingSchwartzX j (v.2.2 i j))))
  have hS : IsCompact S := isCompact_univ_pi (fun _ => hU)
  have hT : IsCompact T := isCompact_univ_pi (fun _ => hS)
  have hF : Continuous F := by
    dsimp only [F]
    refine (continuous_finsetSum _ fun i _ => ?_).const_smul Complex.I
    exact (LineDeriv.continuous_lineDerivOp (axis i)).comp (continuous_apply i)
  have hG : Continuous G := by
    dsimp only [G]
    refine (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_).neg
    have hEntry : Continuous fun v : Space3 × ℝ × (Axis → Axis → 𝓢(Space3, ℂ)) => v.2.2 i j :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_snd.snd)
    have hY (k : Axis) :
        Continuous fun v : Space3 × ℝ × (Axis → Axis → 𝓢(Space3, ℂ)) => (v.1 k : ℂ) :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj k)).continuous.comp continuous_fst
    have hScale :
        Continuous fun v : Space3 × ℝ × (Axis → Axis → 𝓢(Space3, ℂ)) => (v.2.1 : ℂ) :=
      Complex.continuous_ofReal.comp continuous_snd.fst
    have hi := (grazingSchwartzX i).continuous.comp hEntry
    have hj := (grazingSchwartzX j).continuous.comp hEntry
    exact (((hY i).smul hj).add ((hY j).smul hi)).add
      (hScale.smul ((grazingSchwartzX i).continuous.comp hj))
  let K := closedBall (0 : Space3) R ×ˢ (Icc (0 : ℝ) 1 ×ˢ T)
  have hK : IsCompact K := (isCompact_closedBall (0 : Space3) R).prod (isCompact_Icc.prod hT)
  let radial (v : (Space3 × ℝ × (Axis → Axis → 𝓢(Space3, ℂ))) × 𝓢(Space3, ℂ)) :=
    v.2 + G v.1
  have hRadial : Continuous radial := continuous_snd.add (hG.comp continuous_fst)
  refine ⟨F '' S ∪ radial '' (K ×ˢ E), (hS.image hF).union ((hK.prod hE).image hRadial), ?_⟩
  intro l hl y p hy H hH hDiv hRad
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl₀.ne'
  constructor
  · intro j
    refine ⟨F (fun i => H i j), Or.inl ⟨fun i => H i j, fun i _ => hH i j, rfl⟩, ?_⟩
    intro X
    let P := ∑ i : Axis, (p i : ℂ) * H i j X
    let D := ∑ i : Axis, grazingD i (H i j) X
    have hZero : (l : ℂ) * (Complex.I * ((l : ℂ) * P) + D) = 0 := by
      calc
        _ = (l : ℂ)^2 * Complex.I * P + (l : ℂ) * D := by ring
        _ = _ := by
          simpa only [P, D, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc] using hDiv j X
    have hEq := (mul_eq_zero.mp hZero).resolve_left hlC
    simp only [F, smul_apply, sum_apply, smul_eq_mul, grazingSchwartzD_apply]
    change Complex.I * D = (l : ℂ) * P
    rw [eq_neg_of_add_eq_zero_right hEq, mul_neg, ← mul_assoc, ← pow_two, Complex.I_sq]
    simp
  · obtain ⟨e, he, hRad⟩ := hRad
    have hMem : (y, l⁻¹, H) ∈ K :=
      ⟨mem_closedBall_zero_iff.mpr hy,
        ⟨⟨inv_nonneg.mpr hl₀.le, inv_le_one_of_one_le₀ hl⟩, fun i _ j _ => hH i j⟩⟩
    have hData : ((y, l⁻¹, H), e) ∈ K ×ˢ E := ⟨hMem, he⟩
    refine ⟨radial ((y, l⁻¹, H), e), Or.inr ⟨((y, l⁻¹, H), e), hData, rfl⟩, ?_⟩
    intro X
    let Q := ∑ i : Axis, ∑ j : Axis, (y i : ℂ) * (y j : ℂ) * H i j X
    let A := ∑ i : Axis, ∑ j : Axis,
      ((y i : ℂ) * ((X j : ℂ) * H i j X) +
      (y j : ℂ) * ((X i : ℂ) * H i j X) +
      (l : ℂ)⁻¹ * ((X i : ℂ) * ((X j : ℂ) * H i j X)))
    have hExpand : (l : ℂ) * (Q + (l : ℂ)⁻¹ * A) = e X := by
      have h := hRad X
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_inv] at h
      rw [← h]
      congr 1
      dsimp only [Q, A]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hlC, one_mul] at hExpand
    simp only [radial, G, neg_apply, sum_apply, add_apply, smul_apply, smul_eq_mul,
      grazingSchwartzX_apply, grazingCoordinate, Complex.ofReal_inv]
    change e X + -A = (l : ℂ) * Q
    rw [← hExpand]
    ring

theorem pilotGrazingContractions {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) (R : ℝ) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∀ l : ℝ, 1 ≤ l →
    ∀ y p : Space3, ‖y‖ ≤ R → ∀ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) →
    (∀ j (X : Space3), (∑ i : Axis, ((l:ℂ)^2 * Complex.I * (p i:ℂ) * H i j X +
      (l:ℂ) * grazingD i (H i j) X)) = 0) →
    (∀ X : Space3, let x := y + l⁻¹ • X
       (∑ i : Axis, ∑ j : Axis, (x i:ℂ)*(x j:ℂ)*H i j X) = 0) →
    (∀ j, ∃ f ∈ V, ∀ X, f X = (l:ℂ) * (∑ i : Axis, (p i:ℂ)*H i j X)) ∧
    ∃ g ∈ V, ∀ X, g X = (l:ℂ) * (∑ i : Axis, ∑ j : Axis, (y i:ℂ)*(y j:ℂ)*H i j X) := by
  obtain ⟨V, hV, h⟩ :=
    pilotGrazingContractionsError hU (isCompact_singleton (x := (0 : 𝓢(Space3, ℂ)))) R
  refine ⟨V, hV, ?_⟩
  intro l hl y p hy H hH hDiv hRad
  refine h l hl y p hy H hH hDiv ⟨0, mem_singleton _, fun X => ?_⟩
  simp only [hRad X, mul_zero, zero_apply]

end QG.Scalar.Measurements.Stations
