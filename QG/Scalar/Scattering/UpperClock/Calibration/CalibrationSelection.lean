import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDevice
import QG.Scalar.Scattering.Radial.RadialSelection

/-! Choose a common trial radius and pay for the two calibration
generators before the delay widths and the continuation lists. -/

noncomputable section
open Set Filter
namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Boson Canonical RadialDelay ParticleCalibration

set_option maxHeartbeats 2200000 in
/-- All input prices and both localization schedules can be supplied
after the adjustment. The common windows, first trial power and
two colours precede every admissible pair of delay profiles. Choose
one polar threshold for the two time ends on this same mesh. -/
theorem exists_calibrated_field_selection (c : Constants) (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1)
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
        (∀ r, 3 ≤ W.stage r) ∧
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
        (α = α₀ → FittedFieldAction S.fit) := by
  obtain ⟨A,hχ,hu,hc,hg',hβ,h0,hρ,hR,hcap',T,hT,D,hcharge,hdata⟩ :=
    exists_smoothRadialCollision c T₀ cap hT₀ hcap budget hb μ contact g hμ hg
  obtain ⟨h,hr,_,_,hCeil,hSep,hDef⟩ := hdata (packets (base c))
  obtain ⟨a₀,ha₀,B₀,hB₀,hFit⟩ := h.exists_physicalRadialFit hr C₀
  obtain ⟨start,hstart⟩ := exists_start_floor c
  refine ⟨A,hχ,hu,hc,hg',hβ,h0,hρ,hR,hcap',T,hT,D,hcharge,
    min a₀ 4,lt_min ha₀ (by norm_num),B₀,hB₀,?_⟩
  intro a ha tariff
  obtain ⟨b,hb₁,hb₂,hb₃,hb₄⟩ := exists_slowReserveIndex tariff
  refine ⟨b,hb₁,hb₂,hb₃,hb₄,?_⟩
  intro L cost hL ℓ hℓ B εM high δ carrierStart hB hε hh hδ hC fastStart floor
  let F := einsteinTable c ℓ hℓ
  let totalCost := fun j => max (cost j) (price F j)
  obtain ⟨ha',ha4⟩ := le_min_iff.mp ha.2
  obtain ⟨M,W,C,hRes,Y,hMB,hMε,hWh,hWδ,hWf,hCa,hFloor,h16,hSoft,hstage,hslow,hcost,α₀,hα₀,hF⟩ :=
    hFit ⟨ha.1,ha'⟩ b hb₂ (hb₄.mono fun _ h' => h'.1) L totalCost hL hB hε hh hδ hC
      fastStart (max floor start)
  have h4 : C.a ≤ 4 := hCa.trans_le ha4
  have he : C.Eres ≤ (2 : ℝ)^C.trialPower := by
    change C.a * (2 : ℝ)^C.trialPower / 4 ≤ _
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm _ (4 : ℝ)]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have hl := hstart C W h4 (max_lt_iff.mp hFloor).2 hstage hslow
  have hp (d : ℕ) (hd : C.trialPower ≤ d) :
      price F (W.stage (2^d)) ≤ (2 : ℝ)^d :=
    (max_le_iff.mp (hcost _ (pow_le_pow_right₀ (by norm_num) hd))).2
  refine ⟨W,C.trialPower,hWh,hWδ,hWf,hstage,fun r hr' => hslow r (he.trans hr'),
    fun r hr' => (max_le_iff.mp (hcost r hr')).1,
    fun σ => ⟨Calibration.build c W carrierStart σ C.trialPower F hl hp⟩,α₀,hα₀,?_⟩
  intro d R hd hR' α hα
  let design : Design c M := { physicalDelayDesign c M W with
    d := d, D := R, d_bounds := hd, D_bounds := hR' }
  obtain ⟨G,hcarrier,hphysical,hcount,hact,hbounds⟩ := hF design rfl α hα
  exact ⟨⟨h,hCeil,hr.gain,hSep,hDef,M,design,C,hRes,Y,G,hbounds⟩,hMB,hMε,rfl,rfl,rfl,
    hCa,rfl,(max_lt_iff.mp hFloor).1,h16,hSoft,hslow,hcarrier,hphysical,hcount,hact⟩

/-- The unrestricted threshold family used for the registered window tests. -/
theorem exists_calibrated_selection (c : Constants) (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1)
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
        (∀ r, 3 ≤ W.stage r) ∧
        (∀ r ≥ (2 : ℝ)^first, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        (∀ r ≥ (2 : ℝ)^first, cost (W.stage r) ≤ r) ∧
        (∀ σ, Nonempty (Calibration c W carrierStart σ first (einsteinTable c ℓ hℓ))) ∧
      ∀ (d R : ℕ → ℝ), (∀ n : ℕ, d n ∈ Ioc (0 : ℝ) ((2 : ℝ)^(-(n : ℝ)))) →
        (∀ n : ℕ, (2 : ℝ)^(4*n) ≤ R n) → ∀ α ∈ Ioo (0 : ℝ) 1,
      ∃ S : Selection c B', S.mesh.B = B ∧ S.mesh.ε = εM ∧ S.design.windows = W ∧
        S.design.d = d ∧ S.design.D = R ∧ S.blocks.a = a ∧ S.blocks.trialPower = first ∧
        floor < S.blocks.Eres ∧ 16 ≤ S.blocks.Eres ∧ 16/a ≤ S.blocks.Eres ∧
        (∀ r ≥ S.blocks.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        S.fit.region.carrierStart = carrierStart ∧
        PhysicalFittedMatch S.fit α ∧ FittedCountBound S.fit := by
  obtain ⟨A,hχ,hu,hc,hg',hβ,h0,hρ,hR,hcap',T,hT,D,hcharge,a₀,ha₀,B₀,hB₀,post⟩ :=
    exists_calibrated_field_selection c T₀ cap hT₀ hcap budget hb μ contact g C₀ hμ hg
  refine ⟨A,hχ,hu,hc,hg',hβ,h0,hρ,hR,hcap',T,hT,D,hcharge,a₀,ha₀,B₀,hB₀,?_⟩
  intro a ha tariff
  obtain ⟨b,hb₁,hb₂,hb₃,hb₄,widths⟩ := post ha tariff
  refine ⟨b,hb₁,hb₂,hb₃,hb₄,?_⟩
  intro L cost hL ℓ hℓ B εM high δ carrierStart hB hε hh hδ hC fastStart floor
  obtain ⟨W,first,hWh,hWδ,hWf,hstage,hslow,hcost,hcal,_,_,later⟩ :=
    widths L cost hL ℓ hℓ hB hε hh hδ hC fastStart floor
  refine ⟨W,first,hWh,hWδ,hWf,hstage,hslow,hcost,hcal,?_⟩
  intro d R hd hR' α hα
  obtain ⟨S,hMB,hMε,hw,hd',hR'',ha',hf,hfloor,h16,hsoft,hs,hcar,hfit,hcount,_⟩ :=
    later d R hd hR' α hα
  exact ⟨S,hMB,hMε,hw,hd',hR'',ha',hf,hfloor,h16,hsoft,hs,hcar,hfit,hcount⟩

end QG.Scalar.Scattering.RadialRegistration
