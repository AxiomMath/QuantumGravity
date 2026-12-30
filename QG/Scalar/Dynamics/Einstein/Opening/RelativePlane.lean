import QG.Scalar.Integration.Experiments.RegisteredCommonChart
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRadialCharge

/-! The divided opening energy on the restricted Einstein chart. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Witness Boson Fields QG.Approximation QG.Geometry

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "X₀" => D.final F p o
local notation "W" => D.field F p o
local notation "E" => D.background F p o

/-- The selected entrance gives a quadratic lower bound on the whole
restricted chart, uniformly over the finite label planes. -/
theorem opening_energy_floor {a : Label} (ha : smallData D.s a) :
    freeEnergy a / 2 ≤ (X₀).Q.cutoff.chart.energy a := by
  obtain ⟨_, _, hball, hrel⟩ := D.entrance a ha
  have hagrees := (E).agrees a ha hball
  change freeEnergy a / 2 ≤ (X₀).Q.cutoff.chart.energy a
  have hrel' : |(E).E (energyData c a) - freeEnergy a| ≤ (1 / 2 : ℝ) * freeEnergy a := hrel
  linarith only [(abs_le.mp hrel').1, hagrees]

private theorem opening_strength_normalize {n : ℕ} (z : Fin n → Label)
    {a : Label} (ha : a ∈ Submodule.span ℝ (range z)) (ha₀ : a ≠ 0) :
    ∃ w ∈ Submodule.span ℝ (range z), freeEnergy w = 1 ∧
      a = Real.sqrt (freeEnergy a) • w ∧ 0 < Real.sqrt (freeEnergy a) := by
  have hQ : 0 < freeEnergy a := lt_of_le_of_ne (freeEnergy_nonneg a)
    (Ne.symm fun h => ha₀ ((freeEnergy_eq_zero_iff a).mp h))
  let b := Real.sqrt (freeEnergy a)
  have hb : 0 < b := Real.sqrt_pos.2 hQ
  have hbSq : b ^ 2 = freeEnergy a := Real.sq_sqrt hQ.le
  refine ⟨b⁻¹ • a, (Submodule.span ℝ (range z)).smul_mem _ ha, ?_, ?_, hb⟩
  · rw [freeEnergy_smul, inv_pow, hbSq, inv_mul_cancel₀ hQ.ne']
  · rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul]

/-- The compact opening RMS supplies the relative error uniformly on
all incident labels whose free energy is separated from zero. -/
theorem relative_opening_away {K : Set Label}
    (hSmall : ∀ a ∈ K, smallData D.s a)
    (hRms : ∀ δ > (0 : ℝ), ∀ᶠ L in atTop, ∀ a ∈ K,
      rms (X₀).D.energy (launch W a L) (L * (X₀).Q.cutoff.chart.energy a) (L * δ))
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ a ∈ K, r ≤ Real.sqrt (freeEnergy a) →
      |rawMean (X₀).D.energy (launch W a L) / (L * (X₀).Q.cutoff.chart.energy a) - 1| < ε := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), hRms (ε * (r ^ 2 / 2)) (by positivity)]
    with L hL hRms a ha hra
  have hE := opening_energy_floor D F p o (hSmall a ha)
  have hrE : r ^ 2 / 2 ≤ (X₀).Q.cutoff.chart.energy a := by
    have hSq := pow_le_pow_left₀ hr.le hra 2
    rw [Real.sq_sqrt (freeEnergy_nonneg a)] at hSq
    linarith only [hSq, hE]
  have hv : ‖launch W a L‖ = 1 := by
    unfold launch
    rw [LinearIsometryEquiv.norm_map]
    exact QG.Cutoffs.vacuumNorm (X₀).D
  obtain ⟨y, hy, hclose⟩ := hRms a ha
  apply (entry_relative_of_rms hv hL (lt_of_lt_of_le (by positivity) hrE) ⟨y, hy, ?_⟩).2
  exact hclose.trans_le (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hrE hε.le) hL.le)

/-- Once the compact opening RMS is known, only normalized shrinking
strengths remain. Those strengths can be divided at any chosen band
boundary. The near-vacuum assumption is a scalar relative estimate. -/
theorem relativeEnergy_of_normalized
    (hRms : ∀ (n : ℕ) (z : Fin n → Label) (K : Set Label), IsCompact K →
      K ⊆ Submodule.span ℝ (range z) → (∀ a ∈ K, smallData D.s a) →
      ∀ δ > (0 : ℝ), ∀ᶠ L in atTop, ∀ a ∈ K,
        rms (X₀).D.energy (launch W a L) (L * (X₀).Q.cutoff.chart.energy a) (L * δ))
    (hBands : ∀ (n : ℕ) (z : Fin n → Label), ∃ r : ℝ → ℝ,
      (∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ a ∈ Submodule.span ℝ (range z), freeEnergy a = 1 →
        ∀ b : ℝ, 0 < b → b ≤ r L → smallData D.s (b • a) →
        |rawMean (X₀).D.energy (launch W (b • a) L) /
          (L * (X₀).Q.cutoff.chart.energy (b • a)) - 1| < ε) ∧
      (∀ (L b : ℕ → ℝ) (a : ℕ → Label), Tendsto L atTop atTop → Tendsto b atTop (𝓝 0) →
        (∀ k, a k ∈ Submodule.span ℝ (range z) ∧ freeEnergy (a k) = 1 ∧
          0 < b k ∧ smallData D.s (b k • a k)) →
        ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, r (L k) < b k →
          |rawMean (X₀).D.energy (launch W (b k • a k) (L k)) /
            (L k * (X₀).Q.cutoff.chart.energy (b k • a k)) - 1| < ε)) :
    RelativeEnergy W := by
  classical
  intro n z K hK hSpan hSmall ε hε
  let good (L : ℝ) (a : Label) :=
    |rawMean (X₀).D.energy (launch W a L) /
      (L * (X₀).Q.cutoff.chart.energy a) - 1| < ε
  have hAway (t : ℝ) (ht : 0 < t) :
      ∀ᶠ L in atTop, ∀ a ∈ K, t ≤ Real.sqrt (freeEnergy a) → good L a :=
    relative_opening_away D F p o hSmall (hRms n z K hK hSpan hSmall) ht hε
  obtain ⟨r, hLow, hHigh⟩ := hBands n z
  have hGood : ∀ᶠ L in atTop, ∀ a ∈ K, a ≠ 0 → good L a := by
    by_contra! h
    have hBad (k : ℕ) : ∃ L : ℝ, (k : ℝ) ≤ L ∧ ∃ a ∈ K, a ≠ 0 ∧ ¬good L a := by
      simpa only [not_forall, not_imp] using (frequently_atTop.mp h (k : ℝ))
    choose L hL a ha ha₀ hFail using hBad
    have hTop : Tendsto L atTop atTop :=
      tendsto_atTop_mono hL tendsto_natCast_atTop_atTop
    let b (k : ℕ) := Real.sqrt (freeEnergy (a k))
    have hNormalize (k : ℕ) := opening_strength_normalize z (hSpan (ha k)) (ha₀ k)
    choose w hw hw₁ hEq hb using hNormalize
    have hSmall' (k : ℕ) : smallData D.s (b k • w k) := hEq k ▸ hSmall (a k) (ha k)
    have hNear : Tendsto b atTop (𝓝 0) := by
      refine tendsto_order.2 ⟨fun t ht => Eventually.of_forall fun k => ht.trans (hb k), ?_⟩
      intro t ht
      filter_upwards [hTop.eventually (hAway t ht)] with k hOk
      exact lt_of_not_ge fun hge => hFail k (hOk (a k) (ha k) hge)
    have hLow' := hTop.eventually (hLow ε hε)
    have hHigh' := hHigh L b w hTop hNear (fun k => ⟨hw k, hw₁ k, hb k, hSmall' k⟩) ε hε
    obtain ⟨k, hk, hk'⟩ := (hLow'.and hHigh').exists
    apply hFail k
    have hRewrite : a k = b k • w k := hEq k
    unfold good
    rw [hRewrite]
    by_cases hr : b k ≤ r (L k)
    · exact hk (w k) (hw k) (hw₁ k) (b k) (hb k) hr (hSmall' k)
    · exact hk' (lt_of_not_ge hr)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hGood] with L hL hGood a ha ha₀
  have hdom := D.launch_domain F p o hL zero_le_one a
  rw [QG.Spectral.powerOneDomain] at hdom
  exact ⟨QG.Spectral.operatorToRoot (sharpReturn_trueEnergy_nonnegative X₀) hdom, hGood a ha ha₀⟩

/-- The scalar comparison of the book uses a vacuum subtraction in both
slots of the radial difference. The particle mean and the fitted
difference can each be estimated by a small multiple of the squared
rescaled strength, down to arbitrarily small nonzero strengths. -/
theorem relative_small_form_on_slab {n : ℕ} (z : Fin n → Label)
    {r : ℝ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hDefect : ∀ τ > (0 : ℝ), ∀ᶠ L in atTop, ∀ a ∈ Submodule.span ℝ (range z),
      freeEnergy a = 1 → ∀ b : ℝ, 0 < b → b ≤ r L → smallData D.s (b • a) →
        let V := (X₀).F.scaling L
        let f := D.factors F p o
        let v := V.symm (f.particle.symm (launch W (b • a) L))
        let U := (V.trans f.radial).trans V.symm
        |rawMean (X₀).F.energy v - (L*b)^2| ≤ τ * (L*b)^2 ∧
        ∃ e k, Graph (X₀).F.energy.operator (v - (X₀).o) e ∧
          Graph (X₀).F.energy.operator (U (v - (X₀).o)) k ∧
          ‖v - (X₀).o‖ * ‖U.symm k - e‖ ≤ τ * (L*b)^2) :
    ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ a ∈ Submodule.span ℝ (range z),
      freeEnergy a = 1 → ∀ b : ℝ, 0 < b → b ≤ r L → smallData D.s (b • a) →
        |rawMean (X₀).D.energy (launch W (b • a) L) /
          (L * (X₀).Q.cutoff.chart.energy (b • a)) - 1| < ε := by
  intro ε hε
  let τ := ε / 8
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨ρ, hρ, C, hC, hCubic⟩ := finitePlane_chart_energy_cubic c z
  have hNear : ∀ᶠ L in atTop, r L < min ρ (τ/C) :=
    hr.eventually (gt_mem_nhds (lt_min hρ (div_pos hτ hC)))
  have assigned : Assigned X₀ (D.factors F p o) :=
    (F.finalLaws.registeredAssignment p o (QG.Scalar.Integration.registeredFactors F p o) rfl rfl).1.2.2
  filter_upwards [eventually_gt_atTop (0 : ℝ), hNear, hDefect τ hτ]
    with L hL hR hD a ha hA b hb hbR hs
  let E₁ := (X₀).Q.cutoff.chart.energy (b • a)
  let E₂ := rawMean (X₀).D.energy (launch W (b • a) L)
  have hE : b ^ 2 / 2 ≤ E₁ := by
    have h := opening_energy_floor D F p o hs
    rw [freeEnergy_smul, hA, mul_one] at h
    exact h
  have hEpos : 0 < E₁ := lt_of_lt_of_le (by positivity) hE
  have hCubic' : |E₁ - b ^ 2| ≤ τ * b ^ 2 := by
    have hB : C * b ≤ τ := by
      rw [mul_comm C]
      exact (le_div_iff₀ hC).mp (hbR.trans (hR.le.trans (min_le_right _ _)))
    calc
      _ ≤ C * |b| ^ 3 := hCubic a ha hA b
        (by rw [abs_of_pos hb]; exact hbR.trans_lt (hR.trans_le (min_le_left _ _)))
      _ = (C * b) * b ^ 2 := by rw [abs_of_pos hb]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hB (sq_nonneg _)
  let v := ((X₀).F.scaling L).symm ((D.factors F p o).particle.symm (launch W (b • a) L))
  obtain ⟨hOrd, e, k, he, hk, hCost⟩ := hD a ha hA b hb hbR hs
  have hRad : |L * E₂ - rawMean (X₀).F.energy v| ≤ τ * (L*b)^2 :=
    (relativeEntry_radial_charge_bound assigned W completedSectors rfl hL (b • a) e k he hk).trans hCost
  have hSum : |L * E₂ - (L*b)^2| ≤ (2*τ) * (L*b)^2 := by
    exact (abs_sub_le (L * E₂) (rawMean (X₀).F.energy v) ((L*b)^2)).trans
      ((add_le_add hRad hOrd).trans_eq (by ring))
  have hScaled : |(L*b)^2 - L^2 * E₁| ≤ τ * (L*b)^2 := by
    rw [mul_pow, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg L), abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left hCubic' (sq_nonneg L)).trans_eq (by ring)
  have hErr : |L * E₂ - L^2 * E₁| ≤ (3*τ) * (L*b)^2 :=
    (abs_sub_le (L * E₂) ((L*b)^2) (L^2 * E₁)).trans
      ((add_le_add hSum hScaled).trans_eq (by ring))
  change |E₂ / (L * E₁) - 1| < ε
  have hDen : 0 < L ^ 2 * E₁ := by positivity
  rw [show E₂ / (L * E₁) - 1 = (L * E₂ - L^2 * E₁) / (L^2 * E₁) by
    field_simp [hL.ne', hEpos.ne'], abs_div, abs_of_pos hDen, div_lt_iff₀ hDen]
  refine hErr.trans_lt ?_
  calc
    _ < ε * ((L * b)^2 / 2) := by
      have hSq : 0 < (L*b)^2 := sq_pos_of_pos (mul_pos hL hb)
      unfold τ
      nlinarith only [hSq, mul_pos hε hSq]
    _ ≤ ε * (L^2 * E₁) := by
      rw [mul_pow, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (sq_nonneg L)) hε.le

end QG.Scalar.Dynamics.Einstein
