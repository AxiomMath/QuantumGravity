import QG.Scalar.Scattering.PhysicalRadialFit

/-! Physical comparison fits on the chosen pair realization. -/

noncomputable section

open Set Filter

namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialDelay

open private fittedDelay fittedDelay_match from QG.Scalar.Scattering.PhysicalRadialFit

set_option autoImplicit false

set_option maxHeartbeats 1200000 in
/-- Build the upper mesh, reserve and fit on the given realization. The
physical stage data fix a threshold that works for every design with these windows. -/
theorem exists_pairPhysicalFit {c : Constants} (x : Realized c) (C₀ : ℝ) :
    ∃ a₀ > (0 : ℝ),
      ∀ {a : ℝ}, a ∈ Ioc 0 a₀ →
      ∀ (b : ℕ → ℕ), Tendsto b atTop atTop → (∀ᶠ j in atTop, b j ≤ j) →
      ∀ (L cost : ℕ → ℝ), (∀ᶠ j in atTop, 0 < L j) →
      ∀ {B εM high δ carrierStart : ℝ}, 0 < B → 0 < εM → B < high →
        δ ∈ Ioo 0 1 → 0 < carrierStart → ∀ (fastStart : ℕ) (floor : ℝ),
      let ϑ := trialPhysicalLogCutoff c
      ∃ (M : RadialDelay.UpperMesh) (W : Windows) (C : CellReserve.Blocks M) (hRes : 1 ≤ C.Eres),
        M.B = B ∧ M.ε = εM ∧ W.high = high ∧ W.δ = δ ∧ W.fastStart = fastStart ∧
        C.a = a ∧ floor < C.Eres ∧ 16 ≤ C.Eres ∧ 16/a ≤ C.Eres ∧
        (∀ r, 3 ≤ W.stage r) ∧
        (∀ r ≥ C.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        (∀ r ≥ CellRegion.scale C.trialPower, cost (W.stage r) ≤ r) ∧
        ∃ α₀ ∈ Ioo (1/3 : ℝ) (2/3), ∀ (d : Design c M), d.windows = W →
          let V := physicalReserveData x C ϑ hRes
          ∃ F : UpperClock.Fit d V, F.region.carrierStart = carrierStart ∧
            PhysicalFittedMatch F α₀ ∧ FittedCountBound F ∧ FittedFieldAction F := by
  obtain ⟨a₀, ha₀, bmin, hmin, hF⟩ := exists_trialEinsteinPhysicalFit x C₀
  refine ⟨min a₀ 4, lt_min ha₀ (by norm_num), ?_⟩
  intro a ha b hb hbj L cost hL B εM high δ carrierStart hB hε hhigh hδ hCarrier fastStart floor
  have hb' : Tendsto (fun j => (b j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hb
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((eventually_ge_atTop 3).and
    ((hb'.eventually (eventually_ge_atTop bmin)).and (hbj.and hL)))
  have hpow (j : ℕ) (hj : J ≤ j) : (b j : ℝ) ≤ (j : ℝ)^18 := by
    have h₁ : (1 : ℝ) ≤ j := by
      exact_mod_cast (show 1 ≤ j from le_trans (by decide : 1 ≤ 3) (hJ j hj).1)
    exact (show (b j : ℝ) ≤ j by exact_mod_cast (hJ j hj).2.2.1).trans
      (le_self_pow₀ h₁ (by decide))
  obtain ⟨_, _, W, m, M, C, hStage, hRes, hCa, hCm, _, _, _, _, hHigh, hδ', hFast, hMB, hMε,
    hFloor, h16, hSoft, hSlow, hCost, _, _, _, _, _, hControls, hFit⟩ :=
    hF ha.1 (le_min_iff.mp ha.2).1 (le_min_iff.mp ha.2).2 (fun j => b j) L J (hJ J le_rfl).1
      (fun j hj => hmin.trans_le (hJ j hj).2.1) (fun j hj => (hJ j hj).2.1)
      hpow (fun j hj => (hJ j hj).2.2.2) hB hε (hB.trans hhigh) hδ hCarrier fastStart floor cost
  refine ⟨M, W, C, hRes, hMB, hMε, hHigh, hδ', hFast, hCa, hFloor, h16, hSoft, hStage, hSlow, ?_, ?_⟩
  · intro r hr
    rw [hCm] at hr
    obtain ⟨_, _, hc⟩ := hCost r hr
    exact hc
  subst m
  subst a
  obtain ⟨α₀, hα₀, hselected⟩ := exists_fieldTrialThreshold (d := physicalDelayDesign c M W)
    C hRes hControls.cells hFit
  refine ⟨α₀, hα₀, ?_⟩
  intro d hd
  subst W
  have hα : α₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨(by norm_num : (0 : ℝ) < 1/3).trans hα₀.1, hα₀.2.trans (by norm_num)⟩
  obtain ⟨F, hregion, hmatch, hcount, hact⟩ := hselected α₀ hα
  refine ⟨fittedDelay d F, ?_, fittedDelay_match d F hmatch, hcount, hact rfl⟩
  change F.region.carrierStart = _
  rw [hregion]
  rfl

end QG.Scalar.Scattering
