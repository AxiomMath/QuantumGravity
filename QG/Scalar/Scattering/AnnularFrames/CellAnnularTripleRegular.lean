import QG.Scalar.Scattering.AnnularFrames.CellAnnularTriplePatchMeasure
import QG.Scalar.Scattering.Collision.Occupation.MarkedRestPermutation

/-! Energy ties and collinear triples have zero physical rest measure. -/

noncomputable section
open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel

open private tripleLastLegDomain_iff from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleMeasure
open private tripleFrameLegs from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleFrame
open private vacancyFrameResidual from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame
open private rotationIdentity from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit

private theorem restTriplePerm (σ : Equiv.Perm (Fin 3)) :
    MeasurePreserving (fun q : Shell 3 => q ∘ σ)
      (occupationRestMeasure 1) (occupationRestMeasure 1) := by
  have hm := (Boson.shell_perm_preserving σ).measurable
  refine ⟨hm, ?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF hm]
  exact lintegral_occupationRestMeasure_comp_perm σ hF

private def triplePairMeasure : Measure (Space3 × Angle) :=
  (occupationLegMeasure.restrict tripleLastLegDomain).prod phaseTwo

private theorem ae_tripleLastLeg_norm_ne (r : ℝ) :
    ∀ᵐ k ∂occupationLegMeasure, ‖k‖ ≠ r := by
  have h : ∀ᵐ k ∂(volume : Measure Space3), ‖k‖ ≠ r := by
    rw [ae_iff]
    simp only [not_not]
    rw [show {k : Space3 | ‖k‖ = r} = Metric.sphere 0 r by
      ext k
      simp only [mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]]
    exact (volume : Measure Space3).addHaar_sphere 0 r
  exact (withDensity_absolutelyContinuous (volume : Measure Space3) _).ae_le h

private theorem ae_tripleLastLeg_nonzero : ∀ᵐ k ∂occupationLegMeasure, k ≠ (0 : Space3) := by
  simpa only [norm_ne_zero_iff] using ae_tripleLastLeg_norm_ne 0

theorem ae_tripleLeg_norm_ne (i : Fin 3) (r : ℝ) :
    ∀ᵐ q ∂occupationRestMeasure 1, ‖q i‖ ≠ r := by
  have hlast : ∀ᵐ q ∂occupationRestMeasure 1, ‖q 2‖ ≠ r := by
    have hm : MeasurableSet {q : Shell 3 | ‖q 2‖ ≠ r} :=
      (measurableSet_eq_fun (continuous_apply (2 : Fin 3)).norm.measurable measurable_const).compl
    rw [← measurePreserving_triplePairCoordinates.map_eq,
      ae_map_iff measurable_triplePairCoordinates.aemeasurable hm]
    change ∀ᵐ z ∂triplePairMeasure, ‖z.1‖ ≠ r
    exact Measure.quasiMeasurePreserving_fst.ae
      ((ae_tripleLastLeg_norm_ne r).filter_mono (ae_mono Measure.restrict_le_self))
  filter_upwards [(restTriplePerm (Equiv.swap 2 i)).quasiMeasurePreserving.ae hlast] with q hq
  simpa only [Function.comp_apply, Equiv.swap_apply_left] using hq

theorem tripleLengthMarginal_nullSingleton (S : Set (Shell 3)) :
    NullSingletonClass (Measure.map (fun q : Shell 3 => fun i : Fin 3 => ‖q i‖)
      ((occupationRestMeasure 1).restrict S)) := by
  constructor
  intro d
  rw [Measure.map_apply (Measurable.of_eval fun i => (continuous_apply i).norm.measurable)
    (measurableSet_singleton d)]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [(ae_tripleLeg_norm_ne 0 (d 0)).filter_mono (ae_mono Measure.restrict_le_self)]
    with q hq h
  exact hq (congrFun (Set.mem_singleton_iff.mp h) 0)

theorem ae_tripleLeg_bounds :
    ∀ᵐ q ∂occupationRestMeasure 1, ∀ i : Fin 3, 0 < ‖q i‖ ∧ ‖q i‖ < 1/2 := by
  have hlast : ∀ᵐ q ∂occupationRestMeasure 1, 0 < ‖q 2‖ ∧ ‖q 2‖ < 1/2 := by
    have hS : MeasurableSet {q : Shell 3 | 0 < ‖q 2‖ ∧ ‖q 2‖ < 1/2} :=
      (measurableSet_lt measurable_const ((continuous_apply (2 : Fin 3)).norm.measurable)).inter
        (measurableSet_lt ((continuous_apply (2 : Fin 3)).norm.measurable) measurable_const)
    rw [← measurePreserving_triplePairCoordinates.map_eq,
      ae_map_iff measurable_triplePairCoordinates.aemeasurable hS]
    change ∀ᵐ z ∂triplePairMeasure, 0 < ‖z.1‖ ∧ ‖z.1‖ < 1/2
    have hleg : ∀ᵐ k ∂occupationLegMeasure.restrict tripleLastLegDomain,
        0 < ‖k‖ ∧ ‖k‖ < 1/2 := by
      filter_upwards [ae_tripleLastLeg_nonzero.filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem (μ := occupationLegMeasure) isOpen_tripleLastLegDomain.measurableSet]
        with k hk hdom
      exact ⟨norm_pos_iff.mpr hk, hdom⟩
    exact Measure.quasiMeasurePreserving_fst.ae hleg
  apply ae_all_iff.mpr
  intro i
  filter_upwards [(restTriplePerm (Equiv.swap 2 i)).quasiMeasurePreserving.ae hlast] with q hq
  simpa only [Function.comp_apply, Equiv.swap_apply_left] using hq

private theorem triplePairEnergy_difference (z : Space3 × Angle) (hz : z.1 ∈ tripleLastLegDomain) :
    ‖triplePairCoordinates z 1‖ - ‖triplePairCoordinates z 0‖ = ⟪z.1, z.2.val⟫_ℝ := by
  let P : Four := (1, 0) - nullVec z.1
  let m := invariantMass P
  have hP : P ∈ futureCone := (tripleLastLegDomain_iff z.1).mpr hz
  have hm : 0 < m := invariantMass_pos_of_future P hP
  change ‖(boostTo P (nullVec ((-m/2) • z.2.val))).2‖ -
      ‖(boostTo P (nullVec ((m/2) • z.2.val))).2‖ = _
  rw [neg_div]
  rw [← boostTo_null_energy P hP, ← boostTo_null_energy P hP]
  change (P.1 * ‖-(m/2) • z.2.val‖ + ⟪P.2, -(m/2) • z.2.val⟫_ℝ) / m -
      (P.1 * ‖(m/2) • z.2.val‖ + ⟪P.2, (m/2) • z.2.val⟫_ℝ) / m = _
  rw [norm_smul, norm_smul, norm_neg, real_inner_smul_right, real_inner_smul_right]
  change (_ + -(m/2) * ⟪(0 : Space3) - z.1, z.2.val⟫_ℝ) / m -
      (_ + m/2 * ⟪(0 : Space3) - z.1, z.2.val⟫_ℝ) / m = _
  rw [zero_sub, inner_neg_left]
  field_simp [hm.ne']
  ring

private theorem ae_triplePair_nonOrthogonal :
    ∀ᵐ z ∂triplePairMeasure, ⟪z.1, z.2.val⟫_ℝ ≠ 0 := by
  let ν := occupationLegMeasure.restrict tripleLastLegDomain
  let _ : IsFiniteMeasure phaseTwo := by
    unfold phaseTwo solid
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hswap : ∀ᵐ z ∂phaseTwo.prod ν, ⟪z.2, z.1.val⟫_ℝ ≠ 0 := by
    have hcont : Continuous (fun z : Angle × Space3 => ⟪z.2, z.1.val⟫_ℝ) := by fun_prop
    apply (Measure.ae_prod_iff_ae_ae
      (isClosed_eq hcont continuous_const).isOpen_compl.measurableSet).mpr
    apply ae_of_all _
    intro a
    let L := (innerSL ℝ a.val).toLinearMap
    have ha : ‖a.val‖ = 1 := mem_sphere_zero_iff_norm.mp a.property
    have hproper : L.ker ≠ ⊤ := by
      intro htop
      have hzero : ⟪a.val, a.val⟫_ℝ = 0 := LinearMap.mem_ker.mp
        (show a.val ∈ L.ker by rw [htop]; trivial)
      rw [real_inner_self_eq_norm_sq, ha] at hzero
      norm_num at hzero
    have hnull : ∀ᵐ k ∂(volume : Measure Space3), k ∉ L.ker := by
      rw [ae_iff]
      simp only [not_not]
      exact Measure.addHaar_submodule volume L.ker hproper
    have hac : ν ≪ (volume : Measure Space3) :=
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
        (withDensity_absolutelyContinuous _ _)
    filter_upwards [hac.ae_le hnull] with k hk
    intro he
    exact hk (LinearMap.mem_ker.mpr ((real_inner_comm _ _).trans he))
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hswap

theorem ae_tripleLeg_distinct :
    ∀ᵐ q ∂occupationRestMeasure 1, Injective (fun i : Fin 3 => ‖q i‖) := by
  have h01 : ∀ᵐ q ∂occupationRestMeasure 1, ‖q 0‖ ≠ ‖q 1‖ := by
    have hS : MeasurableSet {q : Shell 3 | ‖q 0‖ ≠ ‖q 1‖} :=
      (isClosed_eq (continuous_apply (0 : Fin 3)).norm
        (continuous_apply (1 : Fin 3)).norm).isOpen_compl.measurableSet
    rw [← measurePreserving_triplePairCoordinates.map_eq,
      ae_map_iff measurable_triplePairCoordinates.aemeasurable hS]
    have hdom := Measure.quasiMeasurePreserving_fst (ν := phaseTwo).ae
      (ae_restrict_mem (μ := occupationLegMeasure) isOpen_tripleLastLegDomain.measurableSet)
    filter_upwards [ae_triplePair_nonOrthogonal, hdom] with z horth hz
    intro he
    apply horth
    rw [← triplePairEnergy_difference z hz, he, sub_self]
  filter_upwards [h01, (restTriplePerm (Equiv.swap 1 2)).quasiMeasurePreserving.ae h01,
    (restTriplePerm (Equiv.swap 0 2)).quasiMeasurePreserving.ae h01] with q h01 h02 h21
  change ‖q (Equiv.swap 1 2 0)‖ ≠ ‖q (Equiv.swap 1 2 1)‖ at h02
  change ‖q (Equiv.swap 0 2 0)‖ ≠ ‖q (Equiv.swap 0 2 1)‖ at h21
  rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
    Equiv.swap_apply_left] at h02
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0)
    (by decide : (1 : Fin 3) ≠ 2)] at h21
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (h01 hij).elim
    | exact (h01 hij.symm).elim
    | exact (h02 hij).elim
    | exact (h02 hij.symm).elim
    | exact (h21 hij).elim
    | exact (h21 hij.symm).elim

private theorem tripleResidual_ne_zero_of_bounds (q : Shell 3) (ht : total q = (1, 0))
    (h : ∀ i : Fin 3, ‖q i‖ < 1/2) :
    vacancyFrameResidual (q 0) (q 1) ≠ 0 := by
  have hsum : q 0 + q 1 + q 2 = 0 := by
    simpa [total, nullVec, Fin.sum_univ_three, add_assoc] using congrArg Prod.snd ht
  have henergy : ‖q 0‖ + ‖q 1‖ + ‖q 2‖ = 1 := by
    simpa [total, nullVec, Fin.sum_univ_three, add_assoc] using congrArg Prod.fst ht
  intro hres
  let t := ⟪NormedSpace.normalize (q 0), q 1⟫_ℝ * ‖q 0‖⁻¹
  have h₁ : q 1 = t • q 0 := by
    exact (sub_eq_zero.mp hres).trans (smul_smul _ _ _)
  have h₂ : q 2 = (-(1 + t)) • q 0 := by
    rw [eq_neg_of_add_eq_zero_right hsum, h₁, neg_smul, add_smul, one_smul]
  rw [h₁, h₂, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg] at henergy
  have hb₀ := h 0
  have hb₁ := h 1
  have hb₂ := h 2
  rw [h₁, norm_smul, Real.norm_eq_abs] at hb₁
  rw [h₂, norm_smul, Real.norm_eq_abs, abs_neg] at hb₂
  rcases le_total 0 t with ht₀ | ht₀
  · rw [abs_of_nonneg ht₀] at henergy
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 + t)] at henergy hb₂
    nlinarith
  · rw [abs_of_nonpos ht₀] at henergy
    rcases le_total 0 (1 + t) with ht₁ | ht₁
    · rw [abs_of_nonneg ht₁] at henergy
      nlinarith
    · rw [abs_of_nonpos ht₁] at henergy
      rw [abs_of_nonpos ht₀] at hb₁
      nlinarith

theorem ae_tripleFrameDomain :
    ∀ᵐ q ∂occupationRestMeasure 1, q ∈ tripleFrameDomain := by
  filter_upwards [ae_tripleLeg_bounds, ae_tripleLeg_distinct, ae_occupationRestMeasure_total 1]
    with q hb hd ht
  let σ := tripleSort q
  refine ⟨hd, norm_pos_iff.mp (hb (σ 0)).1, ?_⟩
  exact tripleResidual_ne_zero_of_bounds (q ∘ σ)
    ((total_perm σ q).trans ht) (fun i => (hb (σ i)).2)

private theorem tripleSortedCut_pos {A B : Set (Shell 3)} (hA : 0 < occupationRestMeasure 1 A)
    (hB : ∀ᵐ q ∂occupationRestMeasure 1, q ∈ A → q ∘ tripleSort q ∈ B) :
    0 < occupationRestMeasure 1 B := by
  classical
  apply pos_iff_ne_zero.mpr
  intro hz
  have hz' : ∀ᵐ q ∂occupationRestMeasure 1, q ∉ B :=
    measure_eq_zero_iff_ae_notMem.mp hz
  have hout : ∀ᵐ q ∂occupationRestMeasure 1, ∀ σ : Equiv.Perm (Fin 3), q ∘ σ ∉ B := by
    apply ae_all_iff.mpr
    intro σ
    exact (restTriplePerm σ).quasiMeasurePreserving.ae
      (p := fun q : Shell 3 => q ∉ B) hz'
  have hnull : ∀ᵐ q ∂occupationRestMeasure 1, q ∉ A := by
    filter_upwards [hout, hB] with q hq hb ha
    exact hq _ (hb ha)
  exact hA.ne' (measure_eq_zero_iff_ae_notMem.mpr hnull)

theorem occupationRestMeasure_balancedSorted_regular_pos :
    0 < occupationRestMeasure 1 (tripleFrameDomain ∩ balancedSortedTriplePatch) := by
  apply tripleSortedCut_pos occupationRestMeasure_balancedTripleRestSupport_pos
  filter_upwards [ae_tripleFrameDomain] with q hq hbal
  exact ⟨tripleFrameDomain_rotate_perm hq rotationIdentity (tripleSort q), hbal⟩

theorem occupationRestMeasure_complementSorted_regular_pos :
    0 < occupationRestMeasure 1
      (tripleFrameDomain ∩ {q : Shell 3 | StrictMono (fun i => ‖q i‖)} ∩
        balancedSortedTriplePatchᶜ) := by
  apply tripleSortedCut_pos occupationRestMeasure_balancedTripleRestSupport_compl_pos
  filter_upwards [ae_tripleFrameDomain] with q hq hout
  exact ⟨⟨tripleFrameDomain_rotate_perm hq rotationIdentity (tripleSort q), tripleSort_strict hq.1⟩, hout⟩

end QG.Scalar.Scattering.AnnularFrame
