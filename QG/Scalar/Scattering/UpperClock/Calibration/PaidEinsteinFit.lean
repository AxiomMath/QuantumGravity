import QG.Scalar.Scattering.UpperClock.Calibration.PaidTrialMesh
import QG.Scalar.Scattering.UpperClock.Calibration.ControlledEinsteinTrial

/-! The physical fit for all admissible widths with one registered clock.
The spectral choices, including the threshold for the two field ends,
are made before specifying the delay functions. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical Canonical.CellRegion Canonical.RadialDelay
open Canonical.UpperClock (Fit fittedCell)

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {ϑ : LogMass.Cutoff} {V : CellReserve.Data x M ϑ}
    {a C₀ : ℝ} {m : ℕ} {b L : ℕ → ℝ}

set_option maxHeartbeats 1700000 in
theorem EinsteinStages.install_with_controls (d : Design c M) (C : CellReserve.Blocks M)
    (hRes : 1 ≤ C.Eres) {A : CellRegion.Data x d.windows C.a C.trialPower}
    (P : EinsteinStages A b L C₀) (ha : C.a ≤ 4) (hFloor : 4 / c.mass ≤ C.Eres)
    (h16 : 16 ≤ C.Eres) (hSoft : 16 / C.a ≤ C.Eres)
    (hSlow : ∀ r ≥ C.Eres, (d.windows.stage r : ℝ) ≤ 1 + Real.log (1+r)) :
    let V := physicalReserveData x C (trialPhysicalLogCutoff c) hRes
    ∃ α₀ ∈ Ioo (1/3 : ℝ) (2/3), ∀ α ∈ Ioo (0 : ℝ) 1, ∃ F : Fit d V,
      F.region = A ∧ PhysicalFittedMatch F α ∧ FittedCountBound F ∧
      HasEinsteinTrial b L C₀ F ∧ (P.controls → HasControlledEinsteinTrial b L C₀ F) ∧
      (α = α₀ → FittedFieldAction F) := by
  intro V
  obtain ⟨G,T,hRows,hCellEnds,hControls,hCount⟩ :=
    exists_registeredTrialRounding x d (V := V) A hFloor b L (trialOrderedEinsteinTerms c)
      P.start P.lower P.upper P.widths P.words P.onset (trialOrderedExteriorTaper d.windows)
      (trialOrderedExteriorTaper_measurable d.windows) (div_pos (planck_pos c) (by norm_num)).le
      (EinsteinStages.small c)
  have hRowSym := FittedOrderedSymmetry.trialOrderedGramRows_physical x d A b L
    (trialOrderedEinsteinTerms c) P.start P.lower P.upper P.widths P.words P.onset
    (fun j => trialOrderedEinsteinTerms_stageInputs x A.profiles j (P.start.trans j.property)
      A.a_pos (P.lower j j.property) (P.upper j j.property) (L j) (P.widths j j.property))
    (trialOrderedExteriorTaper d.windows) (trialOrderedExteriorTaper_measurable d.windows)
  have hTrial (F : Fit d V) (hA : F.region = A) (hE : F.flat = T.joint) :
      HasEinsteinTrial b L C₀ F ∧ (P.controls → HasControlledEinsteinTrial b L C₀ F) := by
    unfold HasEinsteinTrial HasControlledEinsteinTrial
    rw [hA]
    exact ⟨⟨P,G,T,hE⟩,fun hP => ⟨P,G,T,hE,hP⟩⟩
  have hAny (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) :
      ∃ F : Fit d V, F.region = A ∧ F.flat = T.joint ∧ PhysicalFittedMatch F α ∧
        FittedCountBound F := by
    obtain ⟨F,hA,hE,hMatch⟩ := exists_roundedPhysicalFit d V A G T.rows T.joint ha h16 hSoft
      A.stage_min hSlow T.spatial T.reducesActive T.outside hRows hCellEnds hControls
      (hCount hSoft P.count) (fun i => (hRowSym i).2.1) (fun i => (hRowSym i).2.2)
      (fun i => (hRowSym i).1) hα
    refine ⟨F,hA,hE,hMatch,?_⟩
    exact fittedUnitary_finiteCount F T.rows hControls.upper (by rw [hE,hA]; exact hRows)
      hMatch.count hMatch.transport hMatch.energy
  obtain ⟨α₀,hα₀,F,hA,hE,hMatch,hBound,hField⟩ :=
    exists_fieldComparisonFit d C (trialPhysicalLogCutoff c) hRes A T.joint hControls.cells hAny
  refine ⟨α₀,hα₀,fun α hα => ?_⟩
  by_cases he : α = α₀
  · subst α
    exact ⟨F,hA,hMatch,hBound,(hTrial F hA hE).1,(hTrial F hA hE).2,fun _ => hField⟩
  obtain ⟨R,hRA,hRE,hPhysical,hFinite⟩ := hAny α hα
  exact ⟨R,hRA,hPhysical,hFinite,(hTrial R hRA hRE).1,(hTrial R hRA hRE).2,fun eq => (he eq).elim⟩

theorem EinsteinStages.install (d : Design c M) (C : CellReserve.Blocks M)
    (hRes : 1 ≤ C.Eres) {A : CellRegion.Data x d.windows C.a C.trialPower}
    (P : EinsteinStages A b L C₀) (ha : C.a ≤ 4) (hFloor : 4 / c.mass ≤ C.Eres)
    (h16 : 16 ≤ C.Eres) (hSoft : 16 / C.a ≤ C.Eres)
    (hSlow : ∀ r ≥ C.Eres, (d.windows.stage r : ℝ) ≤ 1 + Real.log (1+r)) :
    let V := physicalReserveData x C (trialPhysicalLogCutoff c) hRes
    ∃ α₀ ∈ Ioo (1/3 : ℝ) (2/3), ∀ α ∈ Ioo (0 : ℝ) 1, ∃ F : Fit d V,
      F.region = A ∧ PhysicalFittedMatch F α ∧ FittedCountBound F ∧
      HasEinsteinTrial b L C₀ F ∧ (α = α₀ → FittedFieldAction F) := by
  obtain ⟨α₀,hα₀,h⟩ := P.install_with_controls d C hRes ha hFloor h16 hSoft hSlow
  refine ⟨α₀,hα₀,fun α hα => ?_⟩
  obtain ⟨F,hA,hm,hb,ht,_,hf⟩ := h α hα
  exact ⟨F,hA,hm,hb,ht,hf⟩

open private fittedDelay fittedDelay_match from QG.Scalar.Scattering.PhysicalRadialFit

set_option maxHeartbeats 1500000 in
/-- The choice of b and the localization widths can be made after the
smallness bound. Pay the caller's stage costs on the very same windows. -/
theorem exists_controlledEinsteinFit (x : Realized c) (C₀ : ℝ) :
    ∃ a₀ > (0 : ℝ), ∀ {a : ℝ}, a ∈ Ioc 0 a₀ → a ≤ 4 →
      ∀ (b : ℕ → ℕ), Tendsto b atTop atTop → (∀ᶠ j in atTop, b j ≤ j) →
      ∀ (L cost : ℕ → ℝ), (∀ᶠ j in atTop, 0 < L j) →
      ∀ {B εM high δ carrierStart : ℝ}, 0 < B → 0 < εM → 0 < high →
        δ ∈ Ioo 0 1 → 0 < carrierStart → ∀ (fastStart : ℕ) (floor : ℝ),
      ∃ (M : RadialDelay.UpperMesh) (W : Windows) (C : CellReserve.Blocks M) (hRes : 1 ≤ C.Eres),
        M.B = B ∧ M.ε = εM ∧ W.high = high ∧ W.δ = δ ∧ W.fastStart = fastStart ∧
        C.a = a ∧ floor < C.Eres ∧ 16 ≤ C.Eres ∧ 16/a ≤ C.Eres ∧
        (∀ r, 3 ≤ W.stage r) ∧ TrialOnsets W ∧
        (∀ r ≥ C.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        (∀ r ≥ scale C.trialPower, cost (W.stage r) ≤ r) ∧
        ∃ α₀ ∈ Ioo (1/3 : ℝ) (2/3), ∀ (d : Design c M), d.windows = W → ∀ α ∈ Ioo (0 : ℝ) 1,
          let V := physicalReserveData x C (trialPhysicalLogCutoff c) hRes
          ∃ F : Fit d V, F.region.carrierStart = carrierStart ∧ PhysicalFittedMatch F α ∧
            FittedCountBound F ∧ HasControlledEinsteinTrial (fun j => b j) L C₀ F ∧
            (α = α₀ → FittedFieldAction F) := by
  have hε : 0 < c.mass / 4800 := div_pos (planck_pos c) (by norm_num)
  obtain ⟨b₀,hb₀,a₀,ha₀,bmin,hmin,hStages⟩ :=
    exists_controlledGramStageFamily x trialProfiles C₀ (trialPhysicalLogCutoff c) hε
  refine ⟨a₀,ha₀,?_⟩
  intro a ha h4 b hb hbj L cost hL B εM high δ carrierStart hB hεM hhigh hδ hCarrier fastStart floor
  have hb' : Tendsto (fun j => (b j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hb
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((eventually_ge_atTop 3).and
    ((hb'.eventually (eventually_ge_atTop bmin)).and (hbj.and hL)))
  have hpow (j) (hj : J ≤ j) : (b j : ℝ) ≤ (j : ℝ)^18 := by
    have h₁ : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j from le_trans (by decide : 1 ≤ 3)
      (hJ j hj).1)
    exact (show (b j : ℝ) ≤ j by exact_mod_cast (hJ j hj).2.2.1).trans
      (le_self_pow₀ h₁ (by decide))
  have h3 := (hJ J le_rfl).1
  have hpos (j) (hj : J ≤ j) := hmin.trans_le (hJ j hj).2.1
  have hwidth (j) (hj : J ≤ j) := (hJ j hj).2.2.2
  obtain ⟨S,hS⟩ := hStages ha.1 ha.2 (fun j => b j) L (trialOrderedEinsteinTerms c)
    J h3 hpos (fun j hj => (hJ j hj).2.1) hpow hwidth
  let price (j : {j : ℕ // J ≤ j}) := max (max (S j).onset
    (trialOrderedGramCutWidth c j 1 (S j).saturation (S j).slack (j.val ^ 4)))
    (max (cost j) (Real.exp ((j.val : ℝ)^4)))
  obtain ⟨W,M,C,hHigh,hδ',hFast,hStage,hOnsets,hMB,hMε,hCa,hRes,hFloor,hSlow,hPay⟩ :=
    exists_paidTrialMesh J h3 price ⟨ha.1,h4⟩ hB hεM hhigh hδ fastStart
      (max (max floor (4 / c.mass)) (max 16 (16/a)))
  subst a
  obtain ⟨⟨hf,hm⟩,h16,hSoft⟩ := (show (floor < C.Eres ∧ 4 / c.mass < C.Eres) ∧
      16 < C.Eres ∧ 16/C.a < C.Eres by simpa only [max_lt_iff] using hFloor)
  refine ⟨M,W,C,hRes,hMB,hMε,hHigh,hδ',hFast,rfl,hf,h16.le,hSoft.le,hStage,hOnsets,hSlow,?_,?_⟩
  · intro r hr
    obtain ⟨_,h⟩ := hPay r hr
    exact (max_le_iff.mp (max_le_iff.mp h).2).1
  let d := physicalDelayDesign c M W
  let A := activeProjectionData x d trialProfiles ha.1 hCarrier C.trialPower (fun r _ => hStage r)
  have hpaid (r : ℝ) (hr : scale C.trialPower ≤ r) :
      ∃ hj : J ≤ W.stage r, let j := ⟨W.stage r,hj⟩
        (S j).onset ≤ r ∧
          trialOrderedGramCutWidth c j 1 (S j).saturation (S j).slack (j.val ^ 4) ≤ r ∧
          Real.exp ((j.val : ℝ)^4) ≤ r := by
    obtain ⟨hj,h⟩ := hPay r hr
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    exact ⟨hj,(max_le_iff.mp h₁).1,(max_le_iff.mp h₁).2,(max_le_iff.mp h₂).2⟩
  let P : EinsteinStages A (fun j => b j) L C₀ :=
    ⟨rfl,b₀,hb₀,J,h3,hpos,hpow,hwidth,S,hpaid⟩
  obtain ⟨α₀,hα₀,hfit⟩ := P.install_with_controls d C hRes h4 hm.le h16.le hSoft.le hSlow
  refine ⟨α₀,hα₀,?_⟩
  intro d' hd α hα
  subst W
  obtain ⟨F,hA,hMatch,hCount,_,hTrial,hField⟩ := hfit α hα
  refine ⟨fittedDelay d' F,?_,fittedDelay_match d' F hMatch,hCount,(hTrial hS).delay d',
    fun he => hField he⟩
  change F.region.carrierStart = _
  rw [hA]
  rfl

theorem exists_paidEinsteinFit (x : Realized c) (C₀ : ℝ) :
    ∃ a₀ > (0 : ℝ), ∀ {a : ℝ}, a ∈ Ioc 0 a₀ → a ≤ 4 →
      ∀ (b : ℕ → ℕ), Tendsto b atTop atTop → (∀ᶠ j in atTop, b j ≤ j) →
      ∀ (L cost : ℕ → ℝ), (∀ᶠ j in atTop, 0 < L j) →
      ∀ {B εM high δ carrierStart : ℝ}, 0 < B → 0 < εM → 0 < high →
        δ ∈ Ioo 0 1 → 0 < carrierStart → ∀ (fastStart : ℕ) (floor : ℝ),
      ∃ (M : RadialDelay.UpperMesh) (W : Windows) (C : CellReserve.Blocks M) (hRes : 1 ≤ C.Eres),
        M.B = B ∧ M.ε = εM ∧ W.high = high ∧ W.δ = δ ∧ W.fastStart = fastStart ∧
        C.a = a ∧ floor < C.Eres ∧ 16 ≤ C.Eres ∧ 16/a ≤ C.Eres ∧
        (∀ r, 3 ≤ W.stage r) ∧ TrialOnsets W ∧
        (∀ r ≥ C.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        (∀ r ≥ scale C.trialPower, cost (W.stage r) ≤ r) ∧
        ∃ α₀ ∈ Ioo (1/3 : ℝ) (2/3), ∀ (d : Design c M), d.windows = W → ∀ α ∈ Ioo (0 : ℝ) 1,
          let V := physicalReserveData x C (trialPhysicalLogCutoff c) hRes
          ∃ F : Fit d V, F.region.carrierStart = carrierStart ∧ PhysicalFittedMatch F α ∧
            FittedCountBound F ∧ HasEinsteinTrial (fun j => b j) L C₀ F ∧
            (α = α₀ → FittedFieldAction F) := by
  obtain ⟨a₀,ha₀,h⟩ := exists_controlledEinsteinFit x C₀
  refine ⟨a₀,ha₀,?_⟩
  intro a ha h4 b hb hbj L cost hL B εM high δ carrierStart hB hεM hhigh hδ hCarrier fastStart floor
  obtain ⟨M,W,C,hRes,hMB,hMε,hWh,hWδ,hWf,hCa,hFloor,h16,hSoft,hstage,hOnsets,hslow,
    hcost,α₀,hα₀,hF⟩ := h ha h4 b hb hbj L cost hL hB hεM hhigh hδ hCarrier fastStart floor
  refine ⟨M,W,C,hRes,hMB,hMε,hWh,hWδ,hWf,hCa,hFloor,h16,hSoft,hstage,hOnsets,hslow,
    hcost,α₀,hα₀,fun d hd α hα => ?_⟩
  obtain ⟨F,hA,hm,hb,ht,hf⟩ := hF d hd α hα
  exact ⟨F,hA,hm,hb,ht.trial,hf⟩

end QG.Scalar.Scattering
