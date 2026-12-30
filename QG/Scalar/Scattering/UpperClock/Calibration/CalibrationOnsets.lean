import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationSelection
import QG.Scalar.Scattering.UpperClock.Calibration.PaidEinsteinFit

/-! The calibrated radial selection with the actual stage onsets and
the ordered shell decisions at its flat resolution. -/

noncomputable section
open Set Filter
namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Boson Canonical RadialDelay ParticleCalibration

attribute [local irreducible] FullCollisionCoreBounds.fullSignedRealization

set_option maxHeartbeats 2200000 in
/-- Choose the two-colour calibration before the prescribed delay
profiles. The same selection supplies the conversion windows, the
registered trial with its Wick and polynomial bounds at the fitted
flat, and both physical field ends at α₀. -/
theorem exists_calibrated_field_selection_controlled (c : Constants) (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1)
    (hcap : 0 < cap) (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C₀ : ℝ) (hμ : 0 < μ) (hg : 0 < g) :
    ∃ A : CollisionData, A.χ = step ∧ A.μ = μ ∧ A.contact = contact ∧ A.fixedPoint = g ∧
      A.bump = ⇑bump ∧ A.adjust = 0 ∧ A.ratio = ratio ∧
      (∀ n, A.R n < budget n) ∧ max (A.R 5) A.Rs < cap ∧
      ∃ T < T₀, ∃ D : SmoothMixedCollision c A T,
      let B' := adjusted A D.adjustment
      OrderedChargeEquation c B' ∧
      ∃ a₀ > (0 : ℝ), ∃ B₀ > (0 : ℝ), ∀ {a : ℝ}, a ∈ Ioc 0 a₀ →
      ∀ (tariff : ℕ → ℕ → ℝ),
      ∃ b : ℕ → ℕ, Monotone b ∧ Tendsto b atTop atTop ∧
        (∀ j ≥ 1, b (j+1) ≤ b j + 1) ∧
        (∀ᶠ j in atTop, b j ≤ j ∧
          ∀ i ≤ b j, |tariff (b j) i| ^ (b j * b j) ≤ Real.log (j : ℝ)) ∧
      ∀ (L cost : ℕ → ℝ), (∀ᶠ j in atTop, 0 < L j) →
      ∀ (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j),
      ∀ {B εM high δ carrierStart : ℝ}, B ∈ Ioc 0 B₀ → 0 < εM → B < high →
        δ ∈ Ioo 0 1 → 0 < carrierStart → ∀ (fastStart : ℕ) (floor : ℝ),
      ∃ (W : Windows) (first : ℕ), W.high = high ∧ W.δ = δ ∧ W.fastStart = fastStart ∧
        (∀ r, 3 ≤ W.stage r) ∧ TrialOnsets W ∧
        (∀ r ≥ (2 : ℝ)^first, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        (∀ r ≥ (2 : ℝ)^first, cost (W.stage r) ≤ r) ∧
        (∀ σ, Nonempty (Calibration c W carrierStart σ first (einsteinTable c ℓ hℓ))) ∧
      ∃ α₀ ∈ Ioo (1/3 : ℝ) (2/3),
      ∀ (d R : ℕ → ℝ), (∀ n : ℕ, d n ∈ Ioc (0 : ℝ) ((2 : ℝ)^(-(n : ℝ)))) →
        (∀ n : ℕ, (2 : ℝ)^(4*n) ≤ R n) → ∀ α ∈ Ioo (0 : ℝ) 1,
      ∃ S : Selection c B', S.mesh.B = B ∧ S.mesh.ε = εM ∧ S.design.windows = W ∧
        S.design.d = d ∧ S.design.D = R ∧ S.blocks.a = a ∧ S.blocks.trialPower = first ∧
        floor < S.blocks.Eres ∧ 16 ≤ S.blocks.Eres ∧ 16/a ≤ S.blocks.Eres ∧
        (∀ r ≥ S.blocks.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        S.fit.region.carrierStart = carrierStart ∧
        PhysicalFittedMatch S.fit α ∧ FittedCountBound S.fit ∧
        HasControlledEinsteinTrial (fun j => b j) L C₀ S.fit ∧
        (α = α₀ → FittedFieldAction S.fit) := by
  obtain ⟨A,hχ,hu,hc,hg',hβ,h0,hρ,hR,hcap',T,hT,D,hcharge,hdata⟩ :=
    exists_smoothRadialCollision c T₀ cap hT₀ hcap budget hb μ contact g hμ hg
  obtain ⟨h,hr,_,_,hCeil,hSep,hDef⟩ := hdata (packets (base c))
  obtain ⟨a₀,ha₀,hFit⟩ := exists_controlledEinsteinFit h.fullSignedRealization C₀
  obtain ⟨E,hE,hY⟩ := h.exists_physicalRadialBounds hr.ordinary hr.frozen hr.rows
    (ϑ := trialPhysicalLogCutoff c) rfl
  obtain ⟨start,hstart⟩ := exists_start_floor c
  refine ⟨A,hχ,hu,hc,hg',hβ,h0,hρ,hR,hcap',T,hT,D,hcharge,
    min a₀ 4,lt_min ha₀ (by norm_num),E/c.mass,div_pos hE (planck_pos c),?_⟩
  intro a ha tariff
  obtain ⟨b,hb₁,hb₂,hb₃,hb₄⟩ := exists_slowReserveIndex tariff
  refine ⟨b,hb₁,hb₂,hb₃,hb₄,?_⟩
  intro L cost hL ℓ hℓ B εM high δ carrierStart hB hε hh hδ hC fastStart floor
  let F := einsteinTable c ℓ hℓ
  let totalCost := fun j => max (cost j) (price F j)
  obtain ⟨ha',ha4⟩ := le_min_iff.mp ha.2
  obtain ⟨M,W,C,hRes,hMB,hMε,hWh,hWδ,hWf,hCa,hFloor,h16,hSoft,hstage,hOnsets,hslow,hcost,α₀,hα₀,hF⟩ :=
    hFit ⟨ha.1,ha'⟩ ha4 b hb₂ (hb₄.mono fun _ h' => h'.1) L totalCost hL hB.1 hε (hB.1.trans hh) hδ hC
      fastStart (max floor start)
  have hME : c.mass * M.B ≤ E := by
    rw [hMB,mul_comm]
    exact (le_div_iff₀ (planck_pos c)).mp hB.2
  obtain ⟨Y,hY'⟩ := hY M hME
  have h4 : C.a ≤ 4 := hCa.trans_le ha4
  have he : C.Eres ≤ (2 : ℝ)^C.trialPower := by
    change C.a * (2 : ℝ)^C.trialPower / 4 ≤ _
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm _ (4 : ℝ)]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have hl := hstart C W h4 (max_lt_iff.mp hFloor).2 hstage hslow
  have hp (d : ℕ) (hd : C.trialPower ≤ d) :
      price F (W.stage (2^d)) ≤ (2 : ℝ)^d :=
    (max_le_iff.mp (hcost _ (pow_le_pow_right₀ (by norm_num) hd))).2
  refine ⟨W,C.trialPower,hWh,hWδ,hWf,hstage,hOnsets,fun r hr' => hslow r (he.trans hr'),
    fun r hr' => (max_le_iff.mp (hcost r hr')).1,
    fun σ => ⟨Calibration.build c W carrierStart σ C.trialPower F hl hp⟩,α₀,hα₀,?_⟩
  intro d R hd hR' α hα
  let design : Design c M := { physicalDelayDesign c M W with
    d := d, D := R, d_bounds := hd, D_bounds := hR' }
  obtain ⟨G,hcarrier,hphysical,hcount,hTrial,hact⟩ := hF design rfl α hα
  refine ⟨⟨h,hCeil,hr.gain,hSep,hDef,M,design,C,hRes,Y,G,?_⟩,hMB,hMε,rfl,rfl,rfl,
    hCa,rfl,(max_lt_iff.mp hFloor).1,h16,hSoft,hslow,hcarrier,hphysical,hcount,hTrial,hact⟩
  intro U hU
  apply hY' U (show M.B < W.high by rw [hMB,hWh]; exact hh)
  · rw [hU]
    exact hphysical.toFittedClassMatch
  · rw [hU]
    exact hcount

set_option maxHeartbeats 2200000 in
theorem exists_calibrated_field_selection_with_onsets (c : Constants) (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1)
    (hcap : 0 < cap) (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C₀ : ℝ) (hμ : 0 < μ) (hg : 0 < g) :
    ∃ A : CollisionData, A.χ = step ∧ A.μ = μ ∧ A.contact = contact ∧ A.fixedPoint = g ∧
      A.bump = ⇑bump ∧ A.adjust = 0 ∧ A.ratio = ratio ∧
      (∀ n, A.R n < budget n) ∧ max (A.R 5) A.Rs < cap ∧
      ∃ T < T₀, ∃ D : SmoothMixedCollision c A T,
      let B' := adjusted A D.adjustment
      OrderedChargeEquation c B' ∧
      ∃ a₀ > (0 : ℝ), ∃ B₀ > (0 : ℝ), ∀ {a : ℝ}, a ∈ Ioc 0 a₀ →
      ∀ (tariff : ℕ → ℕ → ℝ),
      ∃ b : ℕ → ℕ, Monotone b ∧ Tendsto b atTop atTop ∧
        (∀ j ≥ 1, b (j+1) ≤ b j + 1) ∧
        (∀ᶠ j in atTop, b j ≤ j ∧
          ∀ i ≤ b j, |tariff (b j) i| ^ (b j * b j) ≤ Real.log (j : ℝ)) ∧
      ∀ (L cost : ℕ → ℝ), (∀ᶠ j in atTop, 0 < L j) →
      ∀ (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j),
      ∀ {B εM high δ carrierStart : ℝ}, B ∈ Ioc 0 B₀ → 0 < εM → B < high →
        δ ∈ Ioo 0 1 → 0 < carrierStart → ∀ (fastStart : ℕ) (floor : ℝ),
      ∃ (W : Windows) (first : ℕ), W.high = high ∧ W.δ = δ ∧ W.fastStart = fastStart ∧
        (∀ r, 3 ≤ W.stage r) ∧ TrialOnsets W ∧
        (∀ r ≥ (2 : ℝ)^first, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        (∀ r ≥ (2 : ℝ)^first, cost (W.stage r) ≤ r) ∧
        (∀ σ, Nonempty (Calibration c W carrierStart σ first (einsteinTable c ℓ hℓ))) ∧
      ∃ α₀ ∈ Ioo (1/3 : ℝ) (2/3),
      ∀ (d R : ℕ → ℝ), (∀ n : ℕ, d n ∈ Ioc (0 : ℝ) ((2 : ℝ)^(-(n : ℝ)))) →
        (∀ n : ℕ, (2 : ℝ)^(4*n) ≤ R n) → ∀ α ∈ Ioo (0 : ℝ) 1,
      ∃ S : Selection c B', S.mesh.B = B ∧ S.mesh.ε = εM ∧ S.design.windows = W ∧
        S.design.d = d ∧ S.design.D = R ∧ S.blocks.a = a ∧ S.blocks.trialPower = first ∧
        floor < S.blocks.Eres ∧ 16 ≤ S.blocks.Eres ∧ 16/a ≤ S.blocks.Eres ∧
        (∀ r ≥ S.blocks.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        S.fit.region.carrierStart = carrierStart ∧
        PhysicalFittedMatch S.fit α ∧ FittedCountBound S.fit ∧
        HasEinsteinTrial (fun j => b j) L C₀ S.fit ∧
        (α = α₀ → FittedFieldAction S.fit) := by
  obtain ⟨A,hχ,hu,hc,hg',hβ,h0,hρ,hR,hcap',T,hT,D,hcharge,a₀,ha₀,B₀,hB₀,h⟩ :=
    exists_calibrated_field_selection_controlled c T₀ cap hT₀ hcap budget hb μ contact g C₀ hμ hg
  refine ⟨A,hχ,hu,hc,hg',hβ,h0,hρ,hR,hcap',T,hT,D,hcharge,a₀,ha₀,B₀,hB₀,?_⟩
  intro a ha tariff
  obtain ⟨b,hm,ht,hstep,hbound,hsel⟩ := h ha tariff
  refine ⟨b,hm,ht,hstep,hbound,?_⟩
  intro L cost hL ℓ hℓ B εM high δ carrierStart hB hε hh hδ hC fastStart floor
  obtain ⟨W,first,hWh,hWδ,hWf,hstage,hOnsets,hslow,hcost,hcal,α₀,hα₀,hF⟩ :=
    hsel L cost hL ℓ hℓ hB hε hh hδ hC fastStart floor
  refine ⟨W,first,hWh,hWδ,hWf,hstage,hOnsets,hslow,hcost,hcal,α₀,hα₀,fun d R hd hR' α hα => ?_⟩
  obtain ⟨S,hMB,hMε,hW,hd',hR'',ha',hFirst,hFloor,h16,hSoft,hslow',hCarrier,hMatch,
    hCount,hTrial,hact⟩ := hF d R hd hR' α hα
  exact ⟨S,hMB,hMε,hW,hd',hR'',ha',hFirst,hFloor,h16,hSoft,hslow',hCarrier,hMatch,
    hCount,hTrial.trial,hact⟩

end QG.Scalar.Scattering.RadialRegistration
