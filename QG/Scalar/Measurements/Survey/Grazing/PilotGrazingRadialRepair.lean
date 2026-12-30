import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingDivisionStep

/-! Repair the radial contraction of a screened grazing packet. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Metric Set QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff SchwartzMap

set_option autoImplicit false
set_option maxHeartbeats 2000000

open private grazingDivisionStepFromFrozen grazingDivisionRemainder_eq
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingDivisionStep
open private frozenCoordinates from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFrozenDivision

private abbrev RepairEnvelope := 𝓢(Space3, ℂ)

private def repairContraction (x : Space3) : (Axis → Axis → ℂ) →ₗ[ℂ] ℂ where
  toFun M := ∑ i : Axis, ∑ j : Axis, (x i : ℂ) * (x j : ℂ) * M i j
  map_add' A B := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

private theorem repairContraction_modulate {l : ℝ} (hl : l ≠ 0) (y p : Space3)
    (H : Axis → Axis → RepairEnvelope) (X : Space3) :
    let x := y + l⁻¹ • X
    repairContraction x (fun i j => pilotGrazingModulate l y p (H i j) x) =
      grazingCarrierPhase (l^2 • p) (x-y) * repairContraction x (fun i j => H i j X) := by
  intro x
  simp only [pilotGrazingModulate, x, frozenCoordinates hl]
  exact map_smul (repairContraction (y + l⁻¹ • X)) _ _

private theorem repairRemainder_constraints {l w : ℝ} {F P G : Axis → Axis → Space3 → ℂ}
    (hSmooth : ∀ i j, ContDiff ℝ ∞ (F i j)) (hSym : ∀ i j, F i j = F j i)
    (hTrace : ∀ x, (∑ i : Axis, F i i x) = 0)
    (hDiv : ∀ j x, (∑ i : Axis, grazingD i (F i j) x) = 0)
    (hP : PilotGrazingOddTensor P)
    (hEq : (fun i j x => (l:ℂ) * ((w:ℂ) * F i j x - P i j x)) = G) :
    (∀ i j, G i j = G j i) ∧ (∀ x, (∑ i : Axis, G i i x) = 0) ∧
      (∀ j x, (∑ i : Axis, grazingD i (G i j) x) = 0) := by
  rw [← hEq]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [hSym i j, hP.symm i j]
  · intro x
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, hTrace, hP.trace, mul_zero, sub_zero]
  · intro j x
    have hD (i : Axis) :
        grazingD i (fun z => (l:ℂ) * ((w:ℂ) * F i j z - P i j z)) x =
          (l:ℂ) * ((w:ℂ) * grazingD i (F i j) x - grazingD i (P i j) x) := by
      have hW : ContDiff ℝ ∞ (fun z => (w:ℂ) * F i j z) := contDiff_const.mul (hSmooth i j)
      rw [grazingD_mul i contDiff_const (hW.sub (hP.smooth i j)),
        grazingD_sub i hW (hP.smooth i j), grazingD_mul i contDiff_const (hSmooth i j)]
      simp only [grazingD_const, mul_zero, add_zero]
    simp only [hD, ← Finset.mul_sum, Finset.sum_sub_distrib, hDiv, hP.div, mul_zero, sub_zero]

private theorem repairCompactScale {E : Set RepairEnvelope} (hE : IsCompact E) (A : ℝ) :
    ∃ E' : Set RepairEnvelope, IsCompact E' ∧
    ∀ b : ℂ, ‖b‖ ≤ A → ∀ e ∈ E, b • e ∈ E' := by
  let scale (v : ℂ × RepairEnvelope) : RepairEnvelope := v.1 • v.2
  have hScale : Continuous scale := continuous_fst.smul continuous_snd
  let D := closedBall (0 : ℂ) A
  have hD : IsCompact D := isCompact_closedBall _ _
  refine ⟨scale '' (D ×ˢ E), (hD.prod hE).image hScale, ?_⟩
  intro b hb e he
  exact ⟨(b,e), ⟨mem_closedBall_zero_iff.mpr hb, he⟩, rfl⟩

private theorem repairZero (l : ℝ) (y p : Space3) {U : Set RepairEnvelope}
    (H : Axis → Axis → RepairEnvelope) (hH : ∀ i j, H i j ∈ U) :
    ∃ H' W : Axis → Axis → RepairEnvelope,
      (∀ i j, H' i j ∈ insert 0 U ∧ W i j ∈ insert 0 U) ∧
      PilotGrazingOddTensor (fun i j => pilotGrazingModulate l y p (H' i j)) ∧
      ∀ i j, H i j - H' i j = W i j := by
  refine ⟨fun _ _ => 0, H, fun i j => ⟨mem_insert _ _, mem_insert_of_mem _ (hH i j)⟩, ?_, ?_⟩
  · have hZero : PilotGrazingOddTensor (fun (_ _ : Axis) (_ : Space3) => (0 : ℂ)) := by
      refine ⟨fun _ _ => contDiff_const, ?_, ?_, ?_, ?_⟩ <;> simp only [grazingD_const,
        Finset.sum_const_zero, mul_zero, implies_true]
    have hModZero : pilotGrazingModulate l y p 0 = fun _ => 0 := by
      funext x
      simp only [pilotGrazingModulate, zero_apply, mul_zero]
    simpa only [hModZero] using hZero
  · intro i j
    exact sub_zero _

private theorem radialRepair_scaled {U E : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) (hE : IsCompact E)
    {R α : ℝ} (hR : 1 ≤ R) (hα : 0 < α) (n : ℕ) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∀ l : ℝ, 1 ≤ l →
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 1 ≤ l*w → ∀ y p : Space3,
    ‖y‖ ≤ R → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → α*w ≤ ‖grazingCross y p‖^2 →
    ∀ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) →
    let G := fun i j => pilotGrazingModulate l y p (H i j)
    (∀ i j, G i j = G j i) → (∀ x, (∑ i : Axis, G i i x) = 0) →
    (∀ j x, (∑ i : Axis, grazingD i (G i j) x) = 0) →
    (∃ h ∈ E, ∀ X : Space3, let x := y + l⁻¹ • X
      ((l:ℂ)*(w:ℂ))^n * (w:ℂ)⁻¹ * (∑ i : Axis, ∑ j : Axis, (x i:ℂ)*(x j:ℂ)*H i j X) = h X) →
    ∃ H' W : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H' i j ∈ V ∧ W i j ∈ V) ∧
    PilotGrazingOddTensor (fun i j => pilotGrazingModulate l y p (H' i j)) ∧
    ∀ i j, H i j - H' i j = (((l:ℂ)*(w:ℂ))⁻¹)^n • W i j := by
  induction n generalizing U E with
  | zero =>
    refine ⟨insert 0 U, hU.insert _, ?_⟩
    intro l _ w _ _ _ y p _ _ _ _ H hH packet _ _ _ _
    simpa only [pow_zero, one_smul] using repairZero l y p H hH
  | succ n ih =>
    let D := closedBall (0 : ℂ) 1
    let scale (v : ℂ × RepairEnvelope) : RepairEnvelope := v.1 • v.2
    have hScale : Continuous scale := continuous_fst.smul continuous_snd
    have hD := isCompact_closedBall (0 : ℂ) 1
    obtain ⟨E', hE', hScaleE⟩ := repairCompactScale hE 1
    obtain ⟨A, hA, freeze⟩ := pilotGrazingFrozenDivisionError hU hE' hR hα
    obtain ⟨B, hB, step⟩ := grazingDivisionStepFromFrozen hA R
    obtain ⟨C, hC, repair⟩ := ih hB hE
    let sub (v : RepairEnvelope × (ℂ × RepairEnvelope)) : RepairEnvelope :=
      v.1 - scale v.2
    have hSub : Continuous sub := continuous_fst.sub (hScale.comp continuous_snd)
    refine ⟨sub '' (U ×ˢ (D ×ˢ C)) ∪ C, ((hU.prod (hD.prod hC)).image hSub).union hC, ?_⟩
    intro l hl w hw hw₁ hlw y p hy hp hp₂ hCross H hH packet hSym hTrace hDiv hErr
    obtain ⟨e, he, hErr⟩ := hErr
    have hl₀ : 0 < l := zero_lt_one.trans_le hl
    have hlc : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl₀.ne'
    have hwc : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
    let R₀ (T : Axis → Axis → RepairEnvelope) (X : Space3) :=
      repairContraction (y + l⁻¹ • X) (fun i j => T i j X)
    change ∀ X, ((l:ℂ)*(w:ℂ))^(n+1) * (w:ℂ)⁻¹ * R₀ H X = e X at hErr
    let t : ℂ := ((l:ℂ)*(w:ℂ))⁻¹
    have ht : ‖t‖ ≤ 1 := by
      rw [show t = ((l*w:ℝ):ℂ)⁻¹ by simp [t], norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (mul_pos hl₀ hw).le]
      exact inv_le_one_of_one_le₀ hlw
    let a : ℂ := t^n
    have ha : ‖a‖ ≤ 1 := by
      rw [show a = t^n from rfl, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) ht
    have hFreeze : ∃ e' ∈ E', ∀ X, (l:ℂ) * R₀ H X = e' X := by
      refine ⟨a • e, hScaleE a ha e he, fun X => ?_⟩
      have haCancel : a * ((l:ℂ)*(w:ℂ))^n = 1 := by
        dsimp only [a, t]
        rw [← mul_pow, inv_mul_cancel₀ (mul_ne_zero hlc hwc), one_pow]
      have hScaleWeight : ((l:ℂ)*(w:ℂ))^(n+1) * (w:ℂ)⁻¹ = ((l:ℂ)*(w:ℂ))^n * (l:ℂ) := by
        rw [pow_succ]
        calc
          _ = ((l:ℂ)*(w:ℂ))^n * ((l:ℂ) * ((w:ℂ) * (w:ℂ)⁻¹)) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hwc, mul_one]
      calc
        _ = (a * ((l:ℂ)*(w:ℂ))^n) * ((l:ℂ) * R₀ H X) := by rw [haCancel, one_mul]
        _ = a * (((l:ℂ)*(w:ℂ))^(n+1) * (w:ℂ)⁻¹ * R₀ H X) := by rw [hScaleWeight]; ring
        _ = _ := by rw [hErr, smul_apply, smul_eq_mul]
    obtain ⟨f, hf, hMain⟩ := freeze l hl hw hw₁ y p hy hp hp₂ hCross H hH
      hSym hTrace hDiv hFreeze
    obtain ⟨_, G, hG, hStep⟩ := step l hl w y p hy hp₂ H f hf hMain
    let P := fun i j => grazingPolynomialTensor i j
      (pilotGrazingModulate l y p (((l:ℂ)⁻¹ ^ 6) • f))
    let T := fun i j => pilotGrazingModulate l y p (G i j)
    have hP : PilotGrazingOddTensor P :=
      pilotGrazingOddTensor (pilotGrazingModulate_smooth ..)
    have hEq : (fun i j x => (l:ℂ) * ((w:ℂ) * packet i j x - P i j x)) = T :=
      grazingDivisionRemainder_eq hl hStep
    obtain ⟨hSymG, hTraceG, hDivG⟩ := repairRemainder_constraints
      (fun i j => pilotGrazingModulate_smooth l y p (H i j)) hSym hTrace hDiv hP hEq
    have hRadG (X : Space3) : R₀ G X = ((l:ℂ)*(w:ℂ)) * R₀ H X := by
      let x := y + l⁻¹ • X
      let phase := grazingCarrierPhase (l^2 • p) (x-y)
      have hPhase : phase ≠ 0 := Complex.exp_ne_zero _
      have hP0 : repairContraction x (fun i j => P i j x) = 0 := hP.radial x
      apply mul_left_cancel₀ hPhase
      calc
        _ = repairContraction x (fun i j => T i j x) :=
          (repairContraction_modulate hl₀.ne' y p G X).symm
        _ = repairContraction x ((l:ℂ) • ((w:ℂ) • (fun i j => packet i j x) -
            (fun i j => P i j x))) := by rw [← hEq]; rfl
        _ = _ := by
          simp only [map_smul, map_sub, hP0, sub_zero, smul_eq_mul]
          have hCarrier : repairContraction x (fun i j => packet i j x) = phase * R₀ H X :=
            repairContraction_modulate hl₀.ne' y p H X
          rw [hCarrier]
          ring
    have hNext : ∃ e' ∈ E, ∀ X, ((l:ℂ)*(w:ℂ))^n * (w:ℂ)⁻¹ * R₀ G X = e' X := by
      refine ⟨e, he, fun X => ?_⟩
      calc
        _ = ((l:ℂ)*(w:ℂ))^(n+1) * (w:ℂ)⁻¹ * R₀ H X := by rw [hRadG, pow_succ]; ring
        _ = e X := hErr X
    obtain ⟨G', W, hMem, hOdd, hDiff⟩ := repair l hl hw hw₁ hlw y p hy hp hp₂ hCross G hG
      hSymG hTraceG hDivG hNext
    have htD : t^(n+1) ∈ D := by
      rw [mem_closedBall_zero_iff, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) ht
    let H' := fun i j => H i j - t^(n+1) • W i j
    refine ⟨H', W, fun i j => ?_, ?_, fun i j => ?_⟩
    · exact ⟨Or.inl ⟨(H i j, (t^(n+1), W i j)), ⟨hH i j, htD, (hMem i j).2⟩, rfl⟩,
        Or.inr (hMem i j).2⟩
    · have hwt : (w:ℂ)*t = (l:ℂ)⁻¹ := by
        rw [show t = ((l:ℂ)*(w:ℂ))⁻¹ from rfl, mul_inv_rev, ← mul_assoc,
          mul_inv_cancel₀ hwc, one_mul]
      have hMod : (fun i j => pilotGrazingModulate l y p (H' i j)) =
          fun i j x => (w:ℂ)⁻¹ * P i j x - (-t) * pilotGrazingModulate l y p (G' i j) x := by
        funext i j x
        have hRest : T i j x - pilotGrazingModulate l y p (G' i j) x =
            t^n * pilotGrazingModulate l y p (W i j) x := by
          have h := congrArg (fun v : RepairEnvelope => v (l • (x-y))) (hDiff i j)
          simp only [sub_apply, smul_apply, smul_eq_mul] at h
          simp only [T, pilotGrazingModulate, ← mul_sub, h]
          ring
        have hLeft : pilotGrazingModulate l y p (H' i j) x =
            packet i j x - t^(n+1) * pilotGrazingModulate l y p (W i j) x := by
          simp only [H', packet, pilotGrazingModulate, sub_apply, smul_apply, smul_eq_mul]
          ring
        rw [hLeft]
        apply mul_left_cancel₀ hwc
        calc
          _ = (w:ℂ) * packet i j x -
              ((w:ℂ) * t) * (t^n * pilotGrazingModulate l y p (W i j) x) := by
            rw [pow_succ]
            ring
          _ = P i j x + (l:ℂ)⁻¹ * T i j x -
              (l:ℂ)⁻¹ * (T i j x - pilotGrazingModulate l y p (G' i j) x) := by
            rw [show (w:ℂ) * packet i j x = P i j x + (l:ℂ)⁻¹ * T i j x from hStep i j x,
              hwt, ← hRest]
          _ = P i j x + (l:ℂ)⁻¹ * pilotGrazingModulate l y p (G' i j) x := by ring
          _ = _ := by
            rw [mul_sub, ← mul_assoc (w:ℂ) (w:ℂ)⁻¹, mul_inv_cancel₀ hwc, one_mul, ← hwt]
            ring
      rw [hMod]
      exact (hP.mul (w:ℂ)⁻¹).sub (hOdd.mul (-t))
    · exact sub_sub_cancel _ _

/-- Repair the radial contraction with a compact error on the grazing scale. -/
theorem pilotGrazingRadialRepair {U E : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) (hE : IsCompact E)
    {R α : ℝ} (hR : 1 ≤ R) (hα : 0 < α) (n : ℕ) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∀ l : ℝ, 1 ≤ l →
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 1 ≤ l*w → ∀ y p : Space3,
    ‖y‖ ≤ R → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → α*w ≤ ‖grazingCross y p‖^2 →
    ∀ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) →
    let G := fun i j => pilotGrazingModulate l y p (H i j)
    (∀ i j, G i j = G j i) → (∀ x, (∑ i : Axis, G i i x) = 0) →
    (∀ j x, (∑ i : Axis, grazingD i (G i j) x) = 0) →
    (∃ h ∈ E, ∀ X : Space3, let x := y + l⁻¹ • X
      (l:ℂ)^n * (∑ i : Axis, ∑ j : Axis, (x i:ℂ)*(x j:ℂ)*H i j X) = h X) →
    ∃ H' W : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H' i j ∈ V ∧ W i j ∈ V) ∧
    PilotGrazingOddTensor (fun i j => pilotGrazingModulate l y p (H' i j)) ∧
    ∀ i j, H i j - H' i j = (((l:ℂ)*(w:ℂ))⁻¹)^n • W i j := by
  cases n with
  | zero =>
    refine ⟨insert 0 U, hU.insert _, ?_⟩
    intro l _ w _ _ _ y p _ _ _ _ H hH packet _ _ _ _
    simpa only [pow_zero, one_smul] using repairZero l y p H hH
  | succ n =>
    obtain ⟨E', hE', hScale⟩ := repairCompactScale hE 1
    obtain ⟨V, hV, repair⟩ := radialRepair_scaled hU hE' hR hα (n+1)
    refine ⟨V, hV, ?_⟩
    intro l hl w hw hw₁ hlw y p hy hp hp₂ hCross H hH packet hSym hTrace hDiv hErr
    apply repair l hl hw hw₁ hlw y p hy hp hp₂ hCross H hH hSym hTrace hDiv
    obtain ⟨e, he, hErr⟩ := hErr
    let b : ℂ := (w:ℂ)^n
    have hb : ‖b‖ ≤ 1 := by
      rw [show b = (w:ℂ)^n from rfl, norm_pow, Complex.norm_real, Real.norm_of_nonneg hw.le]
      exact pow_le_one₀ hw.le hw₁
    refine ⟨b • e, hScale b hb e he, fun X => ?_⟩
    have hwc : (w:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
    have hFactor : ((l:ℂ)*(w:ℂ))^(n+1) * (w:ℂ)⁻¹ = b * (l:ℂ)^(n+1) := by
      rw [mul_pow, pow_succ (w:ℂ)]
      calc
        _ = (b * (l:ℂ)^(n+1)) * ((w:ℂ) * (w:ℂ)⁻¹) := by dsimp only [b]; ring
        _ = _ := by rw [mul_inv_cancel₀ hwc, mul_one]
    dsimp only
    rw [hFactor, mul_assoc, hErr X, smul_apply, smul_eq_mul]

/-- At the sharp station scale, amplification by `t^(4*k+32)` supports `k` repair steps. -/
theorem pilotGrazingRepairAt {U E : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) (hE : IsCompact E)
    {R α B : ℝ} (hR : 1 ≤ R) (hα : 0 < α) (hB : 1 ≤ B) (k : ℕ) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∀ {t : ℝ}, 1 ≤ t →
    ∀ (N : ℕ), (N:ℝ) = t^32 → ∀ {l : ℝ}, t^36 ≤ l → l ≤ B*t^36 →
    ∀ y p : Space3, ‖y‖ ≤ R → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    α*(N:ℝ)⁻¹ ≤ ‖grazingCross y p‖^2 →
    ∀ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) →
    let G := fun i j => pilotGrazingModulate l y p (H i j)
    (∀ i j, G i j = G j i) → (∀ x, (∑ i : Axis, G i i x) = 0) →
    (∀ j x, (∑ i : Axis, grazingD i (G i j) x) = 0) →
    (∃ h ∈ E, ∀ X : Space3, let x := y + l⁻¹ • X
      (t:ℂ)^(4*k+32) * (∑ i : Axis, ∑ j : Axis, (x i:ℂ)*(x j:ℂ)*H i j X) = h X) →
    ∃ H' W : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H' i j ∈ V ∧ W i j ∈ V) ∧
    PilotGrazingOddTensor (fun i j => pilotGrazingModulate l y p (H' i j)) ∧
    ∀ i j, H i j - H' i j = (((l:ℂ)*((N:ℝ)⁻¹:ℂ))⁻¹)^k • W i j := by
  obtain ⟨E', hE', hScale⟩ := repairCompactScale hE (B^k)
  obtain ⟨V, hV, repair⟩ := radialRepair_scaled hU hE' hR hα k
  refine ⟨V, hV, ?_⟩
  intro t ht N hN l hl hUpper y p hy hp hp₂ hCross H hH packet hSym hTrace hDiv hErr
  let w := (N:ℝ)⁻¹
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hN₀ : 0 < (N:ℝ) := by rw [hN]; exact pow_pos ht₀ _
  have hN₁ : 1 ≤ (N:ℝ) := by rw [hN]; exact one_le_pow₀ ht
  have hl₁ : 1 ≤ l := (one_le_pow₀ ht).trans hl
  have hl₀ : 0 < l := zero_lt_one.trans_le hl₁
  have hw : 0 < w := inv_pos.mpr hN₀
  have hw₁ : w ≤ 1 := inv_le_one_of_one_le₀ hN₁
  have hlw : 1 ≤ l*w := by
    change 1 ≤ l*(N:ℝ)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ hN₀, one_mul, hN]
    exact (pow_le_pow_right₀ ht (by decide : 32 ≤ 36)).trans hl
  have hRatio : l*w ≤ B*t^4 := by
    change l*(N:ℝ)⁻¹ ≤ B*t^4
    rw [← div_eq_mul_inv, div_le_iff₀ hN₀, hN, mul_assoc, ← pow_add]
    exact hUpper
  have hBound : (l*w)^k * (N:ℝ) ≤ B^k * t^(4*k+32) := by
    calc
      _ ≤ (B*t^4)^k * t^32 := by
        exact mul_le_mul
          (pow_le_pow_left₀ (mul_nonneg hl₀.le hw.le) hRatio _) hN.le hN₀.le
          (pow_nonneg (mul_nonneg (zero_le_one.trans hB) (pow_nonneg ht₀.le _)) _)
      _ = _ := by rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
  let b : ℝ := ((l*w)^k * (N:ℝ)) / t^(4*k+32)
  have hb : ‖(b:ℂ)‖ ≤ B^k := by
    have hb₀ : 0 ≤ b := by dsimp only [b]; positivity
    rw [Complex.norm_real, Real.norm_of_nonneg hb₀]
    exact (div_le_iff₀ (pow_pos ht₀ _)).mpr hBound
  have hCast : (b:ℂ) * (t:ℂ)^(4*k+32) = ((l:ℂ)*(w:ℂ))^k * (w:ℂ)⁻¹ := by
    have hReal : b*t^(4*k+32) = (l*w)^k * w⁻¹ := by
      dsimp only [b, w]
      rw [inv_inv, div_mul_cancel₀ _ (pow_ne_zero _ ht₀.ne')]
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv] using
      congrArg Complex.ofReal hReal
  have hInput : ∃ e' ∈ E', ∀ X : Space3, let x := y + l⁻¹ • X
      ((l:ℂ)*(w:ℂ))^k * (w:ℂ)⁻¹ *
        (∑ i : Axis, ∑ j : Axis, (x i:ℂ)*(x j:ℂ)*H i j X) = e' X := by
    obtain ⟨e, he, hErr⟩ := hErr
    refine ⟨(b:ℂ) • e, hScale _ hb e he, fun X => ?_⟩
    dsimp only
    rw [← hCast, mul_assoc, hErr X, smul_apply, smul_eq_mul]
  obtain ⟨H', W, hMem, hOdd, hDiff⟩ :=
    repair l hl₁ hw hw₁ hlw y p hy hp hp₂ hCross H hH hSym hTrace hDiv hInput
  refine ⟨H', W, hMem, hOdd, fun i j => ?_⟩
  have hwCast : (w:ℂ) = ((N:ℝ)⁻¹:ℂ) := Complex.ofReal_inv _
  have hCoeff : (((l:ℂ)*(w:ℂ))⁻¹)^k = (((l:ℂ)*((N:ℝ)⁻¹:ℂ))⁻¹)^k := by
    rw [hwCast]
  rw [← hCoeff]
  exact hDiff i j

/-- At the sharp station scale, the normalized radial contraction supports 93 repair steps. -/
theorem pilotGrazingSharpRepair {U E : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) (hE : IsCompact E)
    {R α B : ℝ} (hR : 1 ≤ R) (hα : 0 < α) (hB : 1 ≤ B) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∀ {t : ℝ}, 1 ≤ t →
    ∀ (N : ℕ), (N:ℝ) = t^32 → ∀ {l : ℝ}, t^36 ≤ l → l ≤ B*t^36 →
    ∀ y p : Space3, ‖y‖ ≤ R → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    α*(N:ℝ)⁻¹ ≤ ‖grazingCross y p‖^2 →
    ∀ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) →
    let G := fun i j => pilotGrazingModulate l y p (H i j)
    (∀ i j, G i j = G j i) → (∀ x, (∑ i : Axis, G i i x) = 0) →
    (∀ j x, (∑ i : Axis, grazingD i (G i j) x) = 0) →
    (∃ h ∈ E, ∀ X : Space3, let x := y + l⁻¹ • X
      (t:ℂ)^404 * (∑ i : Axis, ∑ j : Axis, (x i:ℂ)*(x j:ℂ)*H i j X) = h X) →
    ∃ H' W : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H' i j ∈ V ∧ W i j ∈ V) ∧
    PilotGrazingOddTensor (fun i j => pilotGrazingModulate l y p (H' i j)) ∧
    ∀ i j, H i j - H' i j = (((l:ℂ)*((N:ℝ)⁻¹:ℂ))⁻¹)^93 • W i j :=
  pilotGrazingRepairAt hU hE hR hα hB 93

end QG.Scalar.Measurements.Stations
