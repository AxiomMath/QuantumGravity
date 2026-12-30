import QG.Scalar.Fields.Probes.Moments.ResponseHighSlope
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs
import Mathlib.Analysis.Calculus.MeanValue

/-! Laboratory graph bounds and the two-sided second-variation test on the
low incoming energy band of the exact physical response. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- A comoving input on (E le L) lies in every fixed laboratory
energy graph after dilation, with a bound independent of (L). -/
theorem response_lowBand_scaling {H : Hilbert} (c : Constants) (S : Sectors H)
    {L q : ℝ} (hL : 0 < L) (hq : 0 ≤ q) {v : H.E}
    (hE : ∀ᵐ e ∂(S.fock c.hbar).energy.law v, e ≤ L) :
    (S.fock c.hbar).energy.graphBound q (S.scaling L v) (2 ^ q * ‖v‖) := by
  let F := S.fock c.hbar
  let U := S.scaling L
  let A := F.charge
  let m (a : Four) := L⁻¹ * a.1
  have hm : Measurable m := by unfold m; fun_prop
  have hMap : ∀ u : H.E, F.energy.law (U u) = (marginal A hm).spectral.law u := by
    intro u
    change (A.law (U u)).map Prod.fst = (A.law u).map m
    have ht := scaled_charge_law c S hL (U u)
    change (A.law (U u)).map (fun a => L • a) = A.law (U.symm (U u)) at ht
    rw [U.symm_apply_apply] at ht
    rw [← ht, Measure.map_map hm (by fun_prop)]
    congr 1
    funext a
    change a.1 = L⁻¹ * (L * a.1)
    rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
  have hE' : ∀ᵐ a ∂A.law v, a.1 ≤ L := by
    change ∀ᵐ e ∂(A.law v).map Prod.fst, e ≤ L at hE
    exact (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_le measurable_id measurable_const)).mp hE
  have hPos : ∀ᵐ a ∂A.law v, 0 ≤ a.1 := by
    have h := positiveAE (freeOrbit F c.quantum).positive v
    change ∀ᵐ e ∂(A.law v).map Prod.fst, 0 ≤ e at h
    exact (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_le measurable_const measurable_id)).mp h
  obtain ⟨y, hy, hyn⟩ := graphOfDomination ((powerMeas q).comp hm) bbOne.1
    (graphOne A v) (by positivity : (0 : ℝ) ≤ 2 ^ q)
    (by
      filter_upwards [hE', hPos] with a ha hpa
      have hLo : 0 ≤ m a := mul_nonneg (inv_nonneg.mpr hL.le) hpa
      have hHi : m a ≤ 1 := by
        dsimp [m]
        rw [inv_mul_eq_div, div_le_iff₀ hL, one_mul]
        exact ha
      simpa only [Function.comp_apply, powerSymbol, Complex.norm_real, Pi.one_apply,
        norm_one, mul_one, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + m a) _)]
        using Real.rpow_le_rpow (by positivity : 0 ≤ 1 + m a) (by linarith : 1 + m a ≤ 2) hq)
  refine ⟨U y, (transferGraph hMap (powerMeas q) v y).mp
    ((marginalGraph A hm (powerMeas q) v y).mpr hy), ?_⟩
  rwa [U.norm_map]

/-- For the actual comoving identification in the response word, a low
incoming free-energy band gives uniform graphs of the registered physical
energy if the separately installed spectral identification has graph
control. The estimate is on `x.F.scaling L v` itself. -/
theorem response_lowBand_physical_scaling (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (hMap : GraphControl x.F.energy x.energyMap) :
    ∀ p ≥ (0 : ℝ), ∃ C > (0 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ v : x.H.E,
      (∀ᵐ e ∂x.F.energy.law v, e ≤ L) →
      x.D.energy.graphBound p (x.F.scaling L v) (C * ‖v‖) := by
  intro p hp
  obtain ⟨q, C, hq, hC, hBounds⟩ := hMap p hp
  refine ⟨C * 2 ^ q, by positivity, fun {L} hL v hLow => ?_⟩
  have hLab : x.F.energy.graphBound q (x.F.scaling L v) (2 ^ q * ‖v‖) := by
    rw [hF] at hLow ⊢
    exact response_lowBand_scaling c S hL hq hLow
  obtain ⟨z, hz, hzn⟩ := hLab
  obtain ⟨y, hy, hyn⟩ := hBounds ⟨_, hz.choose⟩
  rw [hz.choose_spec] at hyn
  refine ⟨x.energyMap.symm y, ?_, ?_⟩
  · apply (transportPower (sharpReturn_energy_transport x) p _ _).mpr
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hy
  · rw [x.energyMap.symm.norm_map, mul_assoc]
    exact hyn.trans (mul_le_mul_of_nonneg_left hzn hC.le)

/-- A signed registered wait preserves the physical graph and its exact
norm. A loss of this domain through a marked word must be controlled at
the kicks or probes. -/
theorem response_physical_wait_power_graph (x : Realized c) (t p : ℝ)
    {v z : x.H.E} (hz : Graph (x.D.energy.power p) v z) :
    Graph (x.D.energy.power p) (x.wait t v) (x.wait t z) ∧
      ‖x.wait t z‖ = ‖z‖ := by
  refine ⟨?_, (x.wait t).norm_map z⟩
  rw [Realized.wait, x.D.wait, x.D.wait]
  exact boundedPreserves (powerMeas p) (forwardBB c.hbar t) hz

private theorem response_centered_second_bound
    {F : ℝ → ℂ} {d k : ℂ} {b ε : ℝ} (hb : b ≠ 0)
    (h₀ : HasDerivAt F d 0)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ F (b * t))
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z : ℂ,
      HasDerivAt (deriv F) z (b * t) ∧ ‖z - 2 * k‖ ≤ ε) :
    ‖(b ^ 2)⁻¹ • (F b - F 0 - b • d) - k‖ ≤ ε := by
  let G (t : ℝ) := F (b * t) - F 0 - (b * t) • d - (b * t) ^ 2 • k
  let P (t : ℝ) := b • (deriv F (b * t) - d - (2 * (b * t)) • k)
  have hLin (t : ℝ) : HasDerivAt (fun s : ℝ => b * s) b t := by
    simpa using (hasDerivAt_id t).const_mul b
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt G (P t) t := by
    have dF := ((h₁ t ht).hasDerivAt).scomp t (hLin t)
    have d1 := (hLin t).smul_const d
    have d2 := ((hLin t).pow 2).smul_const k
    convert ((dF.sub_const (F 0)).sub d1).sub d2 using 1
    all_goals
      try funext r
      simp [P, G, ← algebraMap_smul ℂ]
      <;> ring
  have hP₀ : P 0 = 0 := by simp [P, h₀.deriv]
  have hP (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖P t‖ ≤ b ^ 2 * ε * t := by
    have hPderiv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        HasDerivAt P ((b ^ 2) • ((deriv (deriv F) (b*s)) - 2 * k)) s := by
      obtain ⟨z, hz, _⟩ := h₂ s hs
      have dZ := hz.scomp s (hLin s)
      have dL := (((hLin s).const_mul 2).smul_const k)
      rw [hz.deriv]
      convert (((dZ.sub_const d).sub dL).const_smul b) using 1
      all_goals
        try funext r
        simp [P, ← algebraMap_smul ℂ]
        <;> ring
    have hBound (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
        ‖(b ^ 2) • (deriv (deriv F) (b*s) - 2 * k)‖ ≤ b ^ 2 * ε := by
      obtain ⟨z, hz, hε⟩ := h₂ s (Ico_subset_Icc_self hs)
      rw [hz.deriv, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left hε (sq_nonneg _)
    have hh := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => (hPderiv s hs).hasDerivWithinAt) hBound t ht
    simpa only [hP₀, sub_zero] using hh
  have hE : 0 ≤ ε := by
    obtain ⟨z, _, hz⟩ := h₂ 0 (by norm_num)
    exact (norm_nonneg _).trans hz
  have hB : ‖G 1‖ ≤ b ^ 2 * ε := by
    have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun s hs => (hD s hs).hasDerivWithinAt)
      (fun s hs => (hP s (Ico_subset_Icc_self hs)).trans
        (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hE) hs.2.le))
    simpa [G] using hh
  have hG : (b ^ 2)⁻¹ • G 1 = (b ^ 2)⁻¹ • (F b - F 0 - b • d) - k := by
    simp only [G, mul_one, smul_sub, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hb), one_smul]
  rw [← hG, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  exact (mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr (sq_nonneg _))).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hb), one_mul])

/-- A bound on the centered second form of the exact registered physical
word over the signed segment between zero and the tested strength gives
the corresponding unamplified residual estimate. All input graph weights
and any low-band restriction enter through the comparison bound. -/
theorem response_residual_of_centered_second_form
    (w : Field x) (e : Canonical.Background x) (s : TestsAtMarks)
    (D : ℝ → x.H.E → x.H.E) {L b ε : ℝ} (hb : b ≠ 0) (hD : SlopeAt w s L (D L))
    (a v : x.H.E) (hv : v ∈ (x.F.energy.power (23/15)).domain)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (fun r => ⟪a, quantumResponse w s L r v⟫_ℂ) (b * t))
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z : ℂ,
      HasDerivAt (deriv (fun r => ⟪a, quantumResponse w s L r v⟫_ℂ)) z (b * t) ∧
      ‖z - (iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2) * (2 * ⟪a,v⟫_ℂ)‖ ≤ ε) :
    ‖⟪a, Canonical.residual w e s D L b v⟫_ℂ‖ ≤ ε := by
  let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
  have h₀ : HasDerivAt (fun r => ⟪a, quantumResponse w s L r v⟫_ℂ) ⟪a,D L v⟫_ℂ 0 :=
    ((innerSL ℂ a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hD v hv)
  have hh := response_centered_second_bound (k := k * ⟪a,v⟫_ℂ) hb h₀ h₁ (by
    intro t ht
    obtain ⟨z, hz, hε⟩ := h₂ t ht
    exact ⟨z, hz, by simpa only [k, mul_left_comm (2 : ℂ)] using hε⟩)
  have hReal (r : ℝ) (y : x.H.E) : ⟪a, r • y⟫_ℂ = r • ⟪a,y⟫_ℂ :=
    map_smul ((innerSL ℂ a).restrictScalars ℝ) r y
  simpa only [Canonical.residual, inner_sub_right, hReal, inner_smul_right, k]
    using hh

end QG.Scalar.Fields
