import QG.Scalar.Scattering.PairComparison.PairSelection
import QG.Scalar.Scattering.PairComparison.PairLowerInstallation

/-! Joint window and calibration selection on the given pair realization. -/

noncomputable section
open Filter Set
namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Canonical Canonical.RadialDelay ParticleCalibration QG.Scalar.Integration QG.Scalar.Integration.RegisteredContinuation

open private windowTests from QG.Scalar.Integration.Propagation.RegisteredWindowSelection

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

/-- The same windows and threshold serve the pair fit and the registered
schedule, with enough stage cost for the particle calibration. -/
theorem exists_clocked_pair_selection {c : Constants} {x : Realized c} {p : Packets x}
    {A : CollisionData} {τ : ℝ} (D : SmoothMixedCollision c A τ) (h₀ : A.adjust = 0)
    (g : GeneratorLaw p (adjusted A D.adjustment) false) (C₀ : ℝ) :
    ∀ (aCap bCap : ℝ), 0 < aCap → 0 < bCap →
      ∃ a ∈ Ioc (0:ℝ) aCap, ∃ B ∈ Ioc (0:ℝ) bCap, ∀ tariff : ℕ → ℕ → ℝ,
      ∃ b : ℕ → ℕ, Monotone b ∧ Tendsto b atTop atTop ∧
        (∀ j ≥ 1, b (j+1) ≤ b j + 1) ∧
        (∀ᶠ j in atTop, b j ≤ j ∧
          ∀ i ≤ b j, |tariff (b j) i| ^ (b j * b j) ≤ Real.log (j : ℝ)) ∧
      ∀ (E : ScheduleInputs) (L cost : ℕ → ℝ), (∀ᶠ j in atTop, 0 < L j) →
      ∀ (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j),
      ∀ {ε δ start : ℝ}, 0 < ε → δ ∈ Ioo 0 1 → 0 < start →
      ∀ (fast layer : ℕ) (highFloor floor : ℝ),
      ∃ (W : Windows) (first : ℕ), max B highFloor < W.high ∧
        (2:ℝ)^(layer+1) ≤ W.high ∧ W.δ = δ ∧ W.fastStart = fast ∧
        (∀ r, 3 ≤ W.stage r) ∧
        (∀ r ≥ (2:ℝ)^first, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        WindowTests E cost W first ∧
        (∀ σ, Nonempty (Calibration c W start σ first (einsteinTable c ℓ hℓ))) ∧
      ∃ α ∈ Ioo (1/3 : ℝ) (2/3),
      ∀ (d R : ℕ → ℝ), (∀ n : ℕ, d n ∈ Ioc (0 : ℝ) ((2 : ℝ)^(-(n : ℝ)))) →
        (∀ n : ℕ, (2 : ℝ)^(4*n) ≤ R n) →
      ∃ S : PairSelection p A, S.mesh.B = B ∧ S.mesh.ε = ε ∧
        S.design.windows = W ∧ S.design.d = d ∧ S.design.D = R ∧ S.blocks.a = a ∧
        S.blocks.trialPower = first ∧ floor < S.blocks.Eres ∧ 16 ≤ S.blocks.Eres ∧
        16/a ≤ S.blocks.Eres ∧
        (∀ r ≥ S.blocks.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        S.fit.region.carrierStart = start ∧ S.threshold = α ∧
        (∀ σ, Nonempty (Calibration c S.design.windows S.fit.region.carrierStart σ
          S.blocks.trialPower (einsteinTable c ℓ hℓ))) := by
  obtain ⟨a₀, ha₀, hFit⟩ := exists_pairPhysicalFit x C₀
  obtain ⟨energy, hEnergy, hLower⟩ := D.pairLower g h₀ (trialPhysicalLogCutoff c)
  obtain ⟨calFloor, hCalFloor⟩ := exists_start_floor c
  intro aCap bCap haCap hbCap
  let a := min a₀ (min aCap 4)
  let B := min (energy / c.mass) bCap
  have ha : 0 < a := lt_min ha₀ (lt_min haCap (by norm_num))
  have ha4 : a ≤ 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hB : 0 < B := lt_min (div_pos hEnergy (planck_pos c)) hbCap
  refine ⟨a, ⟨ha, (min_le_right _ _).trans (min_le_left _ _)⟩,
    B, ⟨hB, min_le_right _ _⟩, ?_⟩
  intro tariff
  obtain ⟨b, hm, ht, hs, hp⟩ := exists_slowReserveIndex tariff
  refine ⟨b, hm, ht, hs, hp, ?_⟩
  intro E L cost hL ℓ hℓ ε δ start hε hδ hstart fast layer highFloor floor
  obtain ⟨schedule⟩ := existsSchedule E
  let high := max (max B highFloor + 1) ((2:ℝ)^(layer+1))
  have hh : max B highFloor < high :=
    (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_left _ _)
  have hBhigh : B < high := (le_max_left _ _).trans_lt hh
  let table := einsteinTable c ℓ hℓ
  let totalCost (j : ℕ) := max (max (cost j) (16 * schedule.start (j+1))) (price table j)
  obtain ⟨M, W, C, hRes, hMB, hMε, hWh, hWδ, hWf, hCa, hFloor, h16, hSoft,
    hStage, hSlow, hCost, α, hα, hSelected⟩ :=
    hFit ⟨ha, min_le_left _ _⟩ b ht (hp.mono fun _ hj => hj.1) L totalCost hL
      hB hε hBhigh hδ hstart fast (max floor calFloor)
  have h4 : C.a ≤ 4 := hCa.trans_le ha4
  have hResScale : C.Eres ≤ (2 : ℝ)^C.trialPower := by
    change C.a * (2 : ℝ)^C.trialPower / 4 ≤ _
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm _ (4 : ℝ)]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have hLate := hCalFloor C W h4 (max_lt_iff.mp hFloor).2 hStage hSlow
  have hPrice (j : ℕ) (hj : C.trialPower ≤ j) :
      price table (W.stage (2^j)) ≤ (2 : ℝ)^j :=
    (max_le_iff.mp (hCost _ (pow_le_pow_right₀ (by norm_num) hj))).2
  have hWindow : WindowTests E cost W C.trialPower :=
    windowTests schedule fun r hr => (max_le_iff.mp (hCost r hr)).1
  have hCal : ∀ σ, Nonempty (Calibration c W start σ C.trialPower table) :=
    fun σ => ⟨Calibration.build c W start σ C.trialPower table hLate hPrice⟩
  refine ⟨W, C.trialPower, hh.trans_eq hWh.symm, (le_max_right _ _).trans hWh.ge,
    hWδ,hWf,hStage,fun r hr => hSlow r (hResScale.trans hr),hWindow,hCal,α,hα,?_⟩
  intro d R hd hR
  let design : Design c M := { physicalDelayDesign c M W with
    d := d, D := R, d_bounds := hd, D_bounds := hR }
  have hLowerRange : c.mass * M.B ∈ Ioc (0 : ℝ) energy := by
    rw [hMB, mul_comm c.mass B]
    exact ⟨mul_pos hB (planck_pos c), (le_div_iff₀ (planck_pos c)).mp (min_le_left _ _)⟩
  obtain ⟨Y⟩ := hLower _ hLowerRange
  obtain ⟨fit, hCarrier, hMatch, hCount, hField⟩ := hSelected design rfl
  let S : PairSelection p A :=
    { generator := D.pairLaw g
      ratio_eq := D.ratio_eq
      mesh := M
      design := design
      above := hMB.trans_lt (hBhigh.trans_eq hWh.symm)
      blocks := C
      reserve := hRes
      low := Y
      fit := fit
      threshold := α
      interior := hα
      matched := hMatch
      count := hCount
      field := hField }
  refine ⟨S,hMB,hMε,rfl,rfl,rfl,hCa,rfl,(max_lt_iff.mp hFloor).1,h16,hSoft,hSlow,hCarrier,rfl,?_⟩
  change ∀ σ, Nonempty (Calibration c W fit.region.carrierStart σ C.trialPower table)
  rw [hCarrier]
  exact hCal

end QG.Scalar.Scattering.RadialRegistration
