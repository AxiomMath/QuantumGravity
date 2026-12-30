import QG.Scalar.Scattering.LateTime.Angles.LateAxisRotation
import QG.Scalar.Scattering.LateTime.Angles.LateAxisSpin
import QG.Scalar.Scattering.LateTime.Angles.LateShellMap
import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleOrientation
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalPairInvariantAngle
import QG.Scalar.Scattering.SoftLimits.Packets.SoftRecoil
import QG.Canonical.ActiveBands

/-! A moving-axis chart on outgoing quartic pairs. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel QG.Scalar.Binding Boson Canonical.LogMass Canonical.ActiveBands

open private spatialRotationLorentz from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleOrientation
open private timelike_pair_leg_ne_zero from QG.Scalar.Scattering.SoftLimits.Packets.SoftRecoil
open private lateShellMap_pi from QG.Scalar.Scattering.LateTime.Angles.LateShellMap

private theorem lateAxisChart_pair {p : Shell 2} (hp : total p = (1, 0)) :
    p 1 = -p 0 ∧ ∀ l, ‖p l‖ = 1 / 2 := by
  have hSpace : p 0 + p 1 = 0 := by
    simpa only [total, Fin.sum_univ_two, Prod.snd_add, nullVec] using congrArg Prod.snd hp
  have hEnergy : ‖p 0‖ + ‖p 1‖ = 1 := by
    simpa only [total, Fin.sum_univ_two, Prod.fst_add, nullVec] using congrArg Prod.fst hp
  have hOpp := eq_neg_of_add_eq_zero_right hSpace
  have hHalf : ‖p 0‖ = 1 / 2 := by rw [hOpp, norm_neg] at hEnergy; linarith
  refine ⟨hOpp, fun l => ?_⟩
  fin_cases l
  · exact hHalf
  · change ‖p 1‖ = 1 / 2
    rwa [hOpp, norm_neg]

private def lateAxisChart_axis : Shell 2 →L[ℝ] Space3 :=
  (2 : ℝ) • ContinuousLinearMap.proj (0 : Fin 2)

private theorem lateAxisChart_axis_norm : ‖lateAxisChart_axis‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun p => ?_)
  change ‖(2 : ℝ) • p 0‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm p 0) (by norm_num)

private theorem lateAxisChart_axis_unit {p : Shell 2} (hp : total p = (1, 0)) :
    ‖lateAxisChart_axis p‖ = 1 := by
  change ‖(2 : ℝ) • p 0‖ = 1
  rw [norm_smul, (lateAxisChart_pair hp).2 0]
  norm_num

/-- Simultaneously rotating both unit rest pairs preserves exclusion of the two poles. -/
theorem late_axis_poles (R : VacancyRotation) {p q : Shell 2} (hp : total p = (1, 0))
    (hq : total q = (1, 0)) (ho : OffPairPoles 2 2 p q) :
    OffPairPoles 2 2 (R.val ∘ p) (R.val ∘ q) := by
  let L := spatialRotationLorentz R
  have h : momentumMap L = R.val := rfl
  have hpFuture : total p ∈ futureCone := by rw [hp]; exact unitOccupationTotal_future
  intro i j
  unfold pairDistance
  have hθ := pairCos_momentumMap_smul L zero_lt_one p q hpFuture (hp.trans hq.symm) i j
  rw [one_smul, one_smul, h] at hθ
  rw [hθ]
  exact ho i j

/-- A local rotation carrying the base rest shape to the varying rest shape, with
uniform polynomial bounds on rotated incident legs and inverse spin coefficients. -/
theorem late_axis_chart :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ q₀ : Shell 2,
      total q₀ ∈ futureCone → (total q₀).1 ≤ 1 → δ ≤ invariantMass (total q₀) →
      ∃ R : Shell 2 → VacancyRotation, ∃ V ∈ 𝓝 q₀, ∀ q ∈ V,
        total q ∈ futureCone → (total q).1 ≤ 1 → δ ≤ invariantMass (total q) →
        (R q).val ∘ restShape q₀ = restShape q ∧
        ∀ p : Shell 2, total p = (1, 0) →
          (let f := fun z => (R z).val ∘ p
           ContDiffAt ℝ 1 f q ∧ ‖fderiv ℝ f q‖ ≤ C / δ ^ b) ∧
          ∀ i j, (let g := fun z => lateAxisSpin (R z) p i j
                  ContDiffAt ℝ 1 g q ∧ ‖g q‖ ≤ C / δ ^ b ∧ ‖fderiv ℝ g q‖ ≤ C / δ ^ b) := by
  obtain ⟨K, hK, hRot⟩ := late_axis_rotation
  obtain ⟨J, hJ, hSpin⟩ := late_axis_spin K hK
  obtain ⟨b, B, hB, hShape⟩ := late_shape_map_jet 2
  let A := max K J
  let C := max J (A * (2 * B))
  have hA : 0 ≤ A := hK.trans (le_max_left _ _)
  have hC : 0 ≤ C := hJ.trans (le_max_left _ _)
  refine ⟨b, C, hC, ?_⟩
  intro δ hδ q₀ hP₀ hE₀ hm₀
  let v : Shell 2 → Space3 := lateAxisChart_axis ∘ restShape
  have hBase := total_restShape q₀ hP₀
  have hv₀ : ‖v q₀‖ = 1 := lateAxisChart_axis_unit hBase
  obtain ⟨S, hS⟩ := hRot (v q₀) hv₀
  let V : Set (Shell 2) := {q | ‖v q - v q₀‖ < 1 / 2}
  have hVdiff (q : Shell 2) (hP : total q ∈ futureCone) (hE : (total q).1 ≤ 1)
      (hm : δ ≤ invariantMass (total q)) :
      ContDiffAt ℝ 1 v q ∧ ‖fderiv ℝ v q‖ ≤ 2 * B / δ ^ b := by
    obtain ⟨hs, hs'⟩ := hShape δ hδ q hP hE hm (timelike_pair_leg_ne_zero q hP)
    refine ⟨lateAxisChart_axis.contDiff.contDiffAt.comp q hs, ?_⟩
    change ‖fderiv ℝ (lateAxisChart_axis ∘ restShape) q‖ ≤ _
    rw [(lateAxisChart_axis.hasFDerivAt.comp q (hs.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    calc
      _ ≤ ‖lateAxisChart_axis‖ * ‖fderiv ℝ restShape q‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * (B / δ ^ b) := mul_le_mul lateAxisChart_axis_norm hs' (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hV : V ∈ 𝓝 q₀ := by
    have hNear := (hVdiff q₀ hP₀ hE₀ hm₀).1.continuousAt.eventually
      (Metric.ball_mem_nhds (v q₀) (by norm_num : (0 : ℝ) < 1 / 2))
    change ∀ᶠ q in 𝓝 q₀, ‖v q - v q₀‖ < (1 : ℝ) / 2
    simpa only [Metric.mem_ball, dist_eq_norm] using hNear
  refine ⟨S ∘ v, V, hV, fun q hq hP hE hm => ?_⟩
  have hCur := total_restShape q hP
  obtain ⟨hMap, hAction⟩ := hS (v q) hq
  have hZero : (S (v q)).val (restShape q₀ 0) = restShape q 0 := by
    have he := hMap (lateAxisChart_axis_unit hCur)
    change (S (v q)).val ((2 : ℝ) • restShape q₀ 0) = (2 : ℝ) • restShape q 0 at he
    rw [map_smul] at he
    exact smul_right_injective Space3 (by norm_num : (2 : ℝ) ≠ 0) he
  constructor
  · funext l
    fin_cases l
    · exact hZero
    · change (S (v q)).val (restShape q₀ 1) = restShape q 1
      rw [(lateAxisChart_pair hBase).1, (lateAxisChart_pair hCur).1, map_neg, hZero]
  · obtain ⟨hv, hv'⟩ := hVdiff q hP hE hm
    have hCompose {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {f : Space3 → E} (hf : ContDiffAt ℝ 1 f (v q)) (hf' : ‖fderiv ℝ f (v q)‖ ≤ A) :
        ContDiffAt ℝ 1 (f ∘ v) q ∧ ‖fderiv ℝ (f ∘ v) q‖ ≤ C / δ ^ b := by
      refine ⟨hf.comp q hv, ?_⟩
      rw [((hf.differentiableAt one_ne_zero).hasFDerivAt.comp q
        (hv.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
      calc
        _ ≤ ‖fderiv ℝ f (v q)‖ * ‖fderiv ℝ v q‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ A * (2 * B / δ ^ b) := mul_le_mul hf' hv' (norm_nonneg _) hA
        _ = (A * (2 * B)) / δ ^ b := by ring
        _ ≤ C / δ ^ b := div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hδ.1.le _)
    intro p hp
    have hpHalf := (lateAxisChart_pair hp).2
    constructor
    · apply lateShellMap_pi (div_nonneg hC (pow_nonneg hδ.1.le _))
      intro l
      have hl : ‖p l‖ ≤ 1 := by rw [hpHalf l]; norm_num
      have h := hAction (p l) hl
      exact hCompose h.1 (h.2.2.1.trans (le_max_left _ _))
    · intro i j
      obtain ⟨hs, hs₀, hs₁⟩ := hSpin S (v q) hAction p hpHalf i j
      obtain ⟨hd, hd'⟩ := hCompose hs (hs₁.trans (le_max_right _ _))
      refine ⟨hd, hs₀.trans ?_, hd'⟩
      exact (le_div_iff₀ (pow_pos hδ.1 _)).mpr
        ((mul_le_of_le_one_right hJ (pow_le_one₀ hδ.1.le hδ.2)).trans (le_max_left _ _))

end QG.Scalar.Scattering
