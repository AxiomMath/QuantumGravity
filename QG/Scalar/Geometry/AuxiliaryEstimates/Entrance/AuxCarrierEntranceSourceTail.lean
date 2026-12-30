import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFreeAnnular
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Separate value and flux bounds for the unscaled physical Newton equation. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry.Dirichlet

open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private CylinderInitialSlice.newton_flux_regular from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCriticalEquation
open private vacuumFlux_contDiff_one from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedEquation
open private valueCoefficientAt fluxCoefficientAt exists_value_and_flux_bounds from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceLoadBound
open private slotValueMap densityValuePerturbation_split slotValueMap_norm_le_of_bounds from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedLoad
open private jetRateEntry_expand from QG.Scalar.Geometry.Dirichlet.RateContraction
open private entry_scaleRates from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedEquation

theorem exists_newtonSources_size_le (c : Constants) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (Z : ValueCoordinates) (D : DensityRates) {U : ℝ},
      0 ≤ U → ‖Z‖ < δ → (∀ i, ‖D.entry i‖ ≤ U) → ∀ j k,
      ‖valueSource c (perturbValues Z) D D j‖ ≤ C * U ^ 2 ∧
      ‖fluxSource c (perturbValues Z) D (j,k)‖ ≤ C * (‖Z‖ * U) := by
  obtain ⟨δ,K,hδ,hK,hBound⟩ := exists_value_and_flux_bounds c
  let N : ℝ := Fintype.card RateIndex ^ 2
  let M : ℝ := ∑ l : (AuxiliarySlot × Axis) × RateIndex, ‖rateGradientEntry l.1 l.2‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨δ, N * (1 + 2 * M) * K, hδ, by positivity, ?_⟩
  intro Z D U hU hZ hD j k
  obtain ⟨hV,hF⟩ := hBound Z hZ
  have hMle (l : AuxiliarySlot × Axis) (i : RateIndex) : ‖rateGradientEntry l i‖ ≤ M :=
    Finset.single_le_sum (f := fun p => ‖rateGradientEntry p.1 p.2‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (l,i))
  have hValue (i l : RateIndex) :
      ‖valueCoefficientAt c (j,i,l) Z * D.entry i * D.entry l‖ ≤ ((1 + 2 * M) * K) * U ^ 2 := by
    rw [norm_mul, norm_mul]
    calc
      _ ≤ K * U * U := mul_le_mul (mul_le_mul (hV (j,i,l)) (hD i) (norm_nonneg _) hK)
        (hD l) (norm_nonneg _) (by positivity)
      _ = K * U ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK (by linarith)) (sq_nonneg _)
  have hRate (i l : RateIndex) :
      ‖rateGradientEntry (j,k) i * D.entry l + D.entry i * rateGradientEntry (j,k) l‖ ≤ 2 * M * U := by
    have h₁ := mul_le_mul (hMle (j,k) i) (hD l) (norm_nonneg _) hM
    have h₂ := mul_le_mul (hD i) (hMle (j,k) l) (norm_nonneg _) hU
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have hFlux (i l : RateIndex) :
      ‖fluxCoefficientAt c (i,l) Z *
        (rateGradientEntry (j,k) i * D.entry l + D.entry i * rateGradientEntry (j,k) l)‖ ≤
        ((1 + 2 * M) * K) * (‖Z‖ * U) := by
    rw [norm_mul]
    calc
      _ ≤ (K * ‖Z‖) * (2 * M * U) :=
        mul_le_mul (hF (i,l)).2.1 (hRate i l) (norm_nonneg _) (by positivity)
      _ = (2 * M * K) * (‖Z‖ * U) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hK) (by positivity)
  have sum_bound (f : RateIndex → RateIndex → ℝ) (L : ℝ) (hL : ∀ i l, ‖f i l‖ ≤ L) :
      ‖∑ i, ∑ l, f i l‖ ≤ N * L := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun l _ => hL i l)).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
    ring
  constructor
  · change ‖∑ i, ∑ l, valueCoefficientAt c (j,i,l) Z * D.entry i * D.entry l‖ ≤ _
    exact (sum_bound _ _ hValue).trans_eq (by ring)
  · change ‖∑ i, ∑ l, fluxCoefficientAt c (i,l) Z *
      (rateGradientEntry (j,k) i * D.entry l + D.entry i * rateGradientEntry (j,k) l)‖ ≤ _
    exact (sum_bound _ _ hFlux).trans_eq (by ring)

/-- The original physical value and divergence sources have different
pointwise tails. The rates use one more power of radius than the values.
All costs in this statement may depend on the fixed carrier, frequency
and phase, and are uniform over the spatial end. -/
theorem CarrierEntranceSlice.newtonSource_decay_of_decay
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    {R A : ℝ} (hR : 1 ≤ R) (hA : 0 ≤ A)
    (hEnd : ∀ (x : Space3), R ≤ ‖x‖ → ∀ j,
      ‖auxiliarySlot (a t) j x‖ ≤ A * ‖x‖ ^ (-1 / 2 : ℝ) ∧
        ∀ i, ‖partialD (auxiliarySlot (a t) j) i x‖ ≤ A * ‖x‖ ^ (-3 / 2 : ℝ)) :
    ∃ T C : ℝ, R ≤ T ∧ 0 ≤ C ∧ ∀ (x : Space3), T ≤ ‖x‖ →
      let H := baseDensityValues c (E.amplitude t) (a t) x
      let D := baseDensityRates c (E.amplitude t) (a t) x
      ∀ j k, ‖valueSource c H D D j‖ ≤ C * ‖x‖ ^ (-3 : ℝ) ∧
        ‖fluxSource c H D (j,k)‖ ≤ C * (‖x‖ ^ 2)⁻¹ ∧
        ‖valueSource c H D D j‖ ≤ C * (∑ i : RateIndex, ‖D.entry i‖) ^ 2 := by
  obtain ⟨δ,K,hδ,hK,hSource⟩ := exists_newtonSources_size_le c
  obtain ⟨F,hF,hFree⟩ := E.rapid_dilatedFree hu (η := 1) zero_lt_one 1
  let M : ℝ := ∑ i : RateIndex, ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  let V := F + ‖slotValueMap‖ * A
  let U := F + M * A
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hVan : Tendsto (fun r : ℝ => V * r ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := V)).mul
      (tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num))
    simpa only [mul_zero, neg_div] using ht
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp (hVan.eventually (gt_mem_nhds hδ))
  refine ⟨max R T₀, K * (1 + U ^ 2 + V * U), le_max_left _ _, by positivity, ?_⟩
  intro x hx
  dsimp only
  let r := ‖x‖
  let z := r⁻¹ • x
  have hrR : R ≤ r := (le_max_left _ _).trans hx
  have hr₁ : 1 ≤ r := hR.trans hrR
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hz : ‖z‖ = 1 := by
    rw [show z = r⁻¹ • x from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hxz : r • z = x := by dsimp only [z]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  obtain ⟨_,_,hFZ,_,hFD,_⟩ := hFree t r z hr hz.ge
  dsimp only at hFZ hFD
  rw [pow_one, hxz] at hFZ
  simp only [pow_one, hxz, entry_scaleRates, norm_mul, Real.norm_of_nonneg hr.le] at hFD
  let H := baseDensityValues c (E.amplitude t) (a t) x
  let D := baseDensityRates c (E.amplitude t) (a t) x
  let Z := densityValuePerturbation H
  have hFZ' : ‖densityValuePerturbation (baseDensityValues c (E.amplitude t) 0 x)‖ ≤
      F * r ^ (-1 / 2 : ℝ) := by
    calc
      _ ≤ F / r := (le_div_iff₀ hr).2 (by simpa only [mul_comm] using hFZ)
      _ ≤ _ := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁ (by norm_num)) hF
  have hFD' (i : RateIndex) : ‖(baseDensityRates c (E.amplitude t) 0 x).entry i‖ ≤
      F * r ^ (-3 / 2 : ℝ) := by
    calc
      _ ≤ F / r ^ 2 := (le_div_iff₀ (sq_pos_of_pos hr)).2 (by nlinarith only [hFD i])
      _ ≤ _ := by
        rw [div_eq_mul_inv, ← Real.rpow_two r, ← Real.rpow_neg hr.le]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁ (by norm_num)) hF
  have hZ : ‖Z‖ ≤ V * r ^ (-1 / 2 : ℝ) := by
    have hs := slotValueMap_norm_le_of_bounds (A * r ^ (-1 / 2 : ℝ)) (by positivity)
      (fun j => auxiliarySlot (a t) j x) (fun j => (hEnd x hrR j).1)
    dsimp only [Z, H, V]
    rw [densityValuePerturbation_split]
    exact (norm_add_le _ _).trans ((add_le_add hFZ' hs).trans_eq (by ring))
  have hZR : ‖Z‖ < δ := hZ.trans_lt (hT₀ r ((le_max_right _ _).trans hx))
  have ha (l : AuxiliarySlot) : ContDiff ℝ 1 (auxiliarySlot (a t) l) :=
    ((E.slice t).regular _ (auxiliarySlot_mem _ l)).1.of_le (by decide)
  have hD (i : RateIndex) : ‖D.entry i‖ ≤ U * r ^ (-3 / 2 : ℝ) := by
    have he := baseDensityRates_add_aux (E.slice t).smooth
      (fun f hf => by obtain ⟨l,rfl⟩ := mem_auxFields_iff.mp hf; exact ha l) (c := c) x
    dsimp only [D]
    rw [he, DensityRates.entry_shiftBy, one_mul, jetRateEntry_expand]
    have hs : ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖ ≤ M :=
      Finset.single_le_sum (f := fun i => ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have hb : ‖∑ l : AuxiliarySlot × Axis,
          partialD (auxiliarySlot (a t) l.1) l.2 x * rateGradientEntry l i‖ ≤
        (A * r ^ (-3 / 2 : ℝ)) * M := by
      refine (norm_sum_le _ _).trans ?_
      have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ A * r ^ (-3 / 2 : ℝ) by positivity)
      rw [Finset.mul_sum] at hmul
      exact (Finset.sum_le_sum fun l _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hEnd x hrR l.1).2 l.2) (norm_nonneg _)).trans hmul
    exact (norm_add_le _ _).trans ((add_le_add (hFD' i) hb).trans_eq (by dsimp [U]; ring))
  intro j k
  have h := hSource Z D (U := U * r ^ (-3 / 2 : ℝ)) (by positivity) hZR hD j k
  rw [show perturbValues Z = H from perturbValues_densityValuePerturbation H] at h
  have hCost₁ : U ^ 2 ≤ 1 + U ^ 2 + V * U :=
    (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (mul_nonneg hV hU))
  have hCost₂ : V * U ≤ 1 + U ^ 2 + V * U :=
    le_add_of_nonneg_left (by positivity)
  have hCost₃ : 1 ≤ 1 + U ^ 2 + V * U :=
    (le_add_of_nonneg_right (sq_nonneg U)).trans (le_add_of_nonneg_right (mul_nonneg hV hU))
  refine ⟨?_, ?_, ?_⟩
  · refine h.1.trans ?_
    have hpow : (r ^ (-3 / 2 : ℝ)) ^ 2 = r ^ (-3 : ℝ) := by
      rw [pow_two, ← Real.rpow_add hr]
      congr 1
      norm_num
    rw [mul_pow, hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCost₁ hK)
      (Real.rpow_nonneg hr.le _)
  · refine h.2.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hZ (show 0 ≤ U * r ^ (-3 / 2 : ℝ) by positivity)) hK).trans ?_)
    rw [show K * ((V * r ^ (-1 / 2 : ℝ)) * (U * r ^ (-3 / 2 : ℝ))) =
        K * (V * U) * (r ^ (-1 / 2 : ℝ) * r ^ (-3 / 2 : ℝ)) by ring,
      ← Real.rpow_add hr, show (-1 / 2 : ℝ) + (-3 / 2) = -2 by norm_num,
      Real.rpow_neg hr.le, Real.rpow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCost₂ hK)
      (inv_nonneg.mpr (sq_nonneg _))
  · let w := ∑ i : RateIndex, ‖D.entry i‖
    have hw : 0 ≤ w := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hwb (i : RateIndex) : ‖D.entry i‖ ≤ w :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have hv := (hSource Z D hw hZR hwb j k).1
    rw [show perturbValues Z = H from perturbValues_densityValuePerturbation H] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK hCost₃) (sq_nonneg _))

/-- A continuous flux with an exterior inverse-square bound has a global
inverse-square majorant almost everywhere for spatial Lebesgue measure. -/
theorem exists_ae_inverse_square_majorant {f : Function3} (hf : Continuous f) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hExterior : ∀ x : Space3, R ≤ ‖x‖ → ‖f x‖ ≤ C * (‖x‖ ^ 2)⁻¹) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᵐ x ∂volume, ‖f x‖ ≤ D * (‖x‖ ^ 2)⁻¹ := by
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : Space3) R).bddAbove_image hf.norm.continuousOn
  have hD₀ : 0 ≤ D := (norm_nonneg (f 0)).trans
    (hD ⟨0, mem_closedBall_self (zero_le_one.trans hR), rfl⟩)
  refine ⟨C + D * R ^ 2, by positivity, ?_⟩
  have hne : ∀ᵐ x : Space3 ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hne] with x hx
  by_cases hfR : R ≤ ‖x‖
  · exact (hExterior x hfR).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  · have hxR : ‖x‖ ≤ R := (lt_of_not_ge hfR).le
    have hl : ‖f x‖ ≤ D := hD ⟨x, mem_closedBall_zero_iff.mpr hxR, rfl⟩
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mpr
    exact (mul_le_mul hl (pow_le_pow_left₀ (norm_nonneg x) hxR 2) (sq_nonneg _) hD₀).trans
      (le_add_of_nonneg_left hC)

/-- The nonlinear flux is continuously differentiable on the original
slice. This is the exact flux appearing in its physical equation. -/
theorem CarrierEntranceSlice.newtonFlux_contDiff
    {c : Constants} {Q : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (t : ℝ) (j : AuxiliarySlot) (i : Axis) :
    ContDiff ℝ 1 (fun x => fluxSource c (baseDensityValues c (E.amplitude t) (a t) x)
      (baseDensityRates c (E.amplitude t) (a t) x) (j,i)) := by
  have ha (l : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot (a t) l) :=
    ((E.slice t).regular _ (auxiliarySlot_mem _ l)).1.of_le (by decide)
  have h := (CylinderInitialSlice.newton_flux_regular (E.slice t) j).2 i
  have hSub := h.sub (vacuumFlux_contDiff_one ha c j i)
  convert hSub using 1
  funext x
  exact (add_sub_cancel_left _ _).symm

/-- Integrability of the actual value source uses the physical spatial
Lebesgue L² rate prices and compact regularity. Its exterior pointwise
cubic bound alone would permit a logarithmically divergent mass. -/
theorem CarrierEntranceSlice.newtonValue_integrable_of_rateBound
    {c : Constants} {Q : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (t : ℝ)
    {T C : ℝ} (hL2 : ∀ i : RateIndex, MemLp
      (fun x => (baseDensityRates c (E.amplitude t) (a t) x).entry i) 2 volume)
    (j : AuxiliarySlot)
    (hExterior : ∀ (x : Space3), T ≤ ‖x‖ →
      let H := baseDensityValues c (E.amplitude t) (a t) x
      let D := baseDensityRates c (E.amplitude t) (a t) x
      ‖valueSource c H D D j‖ ≤ C * (∑ i : RateIndex, ‖D.entry i‖) ^ 2) :
    Integrable (fun x => valueSource c (baseDensityValues c (E.amplitude t) (a t) x)
      (baseDensityRates c (E.amplitude t) (a t) x) (baseDensityRates c (E.amplitude t) (a t) x) j) := by
  let f : Function3 := fun x => valueSource c (baseDensityValues c (E.amplitude t) (a t) x)
    (baseDensityRates c (E.amplitude t) (a t) x) (baseDensityRates c (E.amplitude t) (a t) x) j
  let w : Function3 := fun x => ∑ i : RateIndex, ‖(baseDensityRates c (E.amplitude t) (a t) x).entry i‖
  have hf : Continuous f := (CylinderInitialSlice.newton_flux_regular (E.slice t) j).1
  have hw : MemLp w 2 volume := memLp_finsetSum
    (f := fun i x => ‖(baseDensityRates c (E.amplitude t) (a t) x).entry i‖)
    Finset.univ (fun i _ => (hL2 i).norm)
  have hMaj : Integrable (fun x => C * w x ^ 2) :=
    ((memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mp hw).const_mul C
  change Integrable f
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : Space3) T), integrableOn_union]
  refine ⟨hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _), ?_⟩
  apply hMaj.integrableOn.mono' hf.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
  exact hExterior x (le_of_lt (not_le.mp (fun h => hx (mem_closedBall_zero_iff.mpr h))))

/-- The two actual sources meet the respective Green-kernel estimates.
The result is for one fixed phase, with a common spatial radius and
value-source constant for all slots. The global a.e. flux constants may
depend on the flux component. -/
theorem CarrierEntranceSlice.newtonSources_of_decay
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    {R A : ℝ} (hR : 1 ≤ R) (hA : 0 ≤ A)
    (hEnd : ∀ (x : Space3), R ≤ ‖x‖ → ∀ j,
      ‖auxiliarySlot (a t) j x‖ ≤ A * ‖x‖ ^ (-1 / 2 : ℝ) ∧
        ∀ i, ‖partialD (auxiliarySlot (a t) j) i x‖ ≤ A * ‖x‖ ^ (-3 / 2 : ℝ))
    (hL2 : ∀ i : RateIndex, MemLp
      (fun x => (baseDensityRates c (E.amplitude t) (a t) x).entry i) 2 volume) :
    let H := baseDensityValues c (E.amplitude t) (a t)
    let D := baseDensityRates c (E.amplitude t) (a t)
    ∃ T C : ℝ, 1 ≤ T ∧ 0 ≤ C ∧ ∀ j,
      let f := fun x => valueSource c (H x) (D x) (D x) j
      Integrable f ∧ (∀ x : Space3, T ≤ ‖x‖ → ‖f x‖ ≤ C / ‖x‖ ^ 3) ∧
        ∀ k : Axis, let g := fun x => fluxSource c (H x) (D x) (j,k)
          Measurable g ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂volume, ‖g x‖ ≤ M * (‖x‖ ^ 2)⁻¹ := by
  obtain ⟨T,C,hT,hC,hTail⟩ := E.newtonSource_decay_of_decay hu t hR hA hEnd
  have hT₁ := hR.trans hT
  refine ⟨T,C,hT₁,hC,fun j => ?_⟩
  refine ⟨E.newtonValue_integrable_of_rateBound t hL2 j (fun x hx => (hTail x hx j 0).2.2),
    fun x hx => ?_, fun k => ?_⟩
  · have h := (hTail x hx j 0).1
    rwa [Real.rpow_neg (norm_nonneg x), Real.rpow_ofNat, ← div_eq_mul_inv] at h
  · have hc := (E.newtonFlux_contDiff t j k).continuous
    exact ⟨hc.measurable, exists_ae_inverse_square_majorant hc hC hT₁
      (fun x hx => (hTail x hx j k).2.1)⟩

end QG.Scalar.Geometry.AuxiliaryPrice
