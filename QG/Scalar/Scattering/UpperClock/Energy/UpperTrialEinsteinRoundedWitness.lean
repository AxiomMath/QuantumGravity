import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRoundedReserve
import QG.Scalar.Scattering.Radial.RadialPrincipalValue
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFittedCarrier

/-! Select and round the ordered Einstein trial on its own physical
active region and canonical reserve mesh. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Recognition
open scoped Classical Topology

namespace QG.Scalar.Scattering

open Canonical.CellRegion Canonical.RadialDelay
open Canonical.CellReserve (Blocks)
open QG.Scalar.Binding

/-- The chosen log mass cutoff uses the physical Planck mass. -/
def trialPhysicalLogCutoff (c : Constants) : Canonical.LogMass.Cutoff :=
  radialCutoff c.mass (Real.sqrt_pos.2 (div_pos c.quantum c.gravity))

/-- On every active dyad the guard uses the enlarged exterior taper from
copy one and the same selected stage as the measured Taylor word. -/
def trialOrderedExteriorTaper (W : Windows) (i : ℕ) := trialPrimeTheta (W.stage (scale i))

theorem trialOrderedExteriorTaper_measurable (W : Windows) (i : ℕ) :
    Measurable (trialOrderedExteriorTaper W i) :=
  (trialPrimeTheta_contDiff (W.stage (scale i)) 0).continuous.measurable

/-- Fix the soft and reserve thresholds before choosing the actual ordered
trial and its rounded joint resolution. The remaining design inputs are
the slow reserve sequence, the localization widths and the further
stagewise prices. The fitted-cell conclusion uses the physical fine mesh,
not a replacement resolution with a bounded energy coordinate. -/
theorem exists_trialEinsteinFittedWitness {c : Constants} (x : Realized c) (C₀ : ℝ) :
    ∃ a₀ > 0, ∃ bmin > 0,
      ∀ {a : ℝ} (ha : 0 < a), a ≤ a₀ → a ≤ 4 →
      ∀ (b L : ℕ → ℝ) (J : ℕ) (hJ : 3 ≤ J)
        (hb : ∀ j ≥ J, 0 < b j) (_hbmin : ∀ j ≥ J, bmin ≤ b j)
        (hbj : ∀ j ≥ J, b j ≤ (j : ℝ)^18) (hL : ∀ j ≥ J, 0 < L j),
      ∀ {B εM high δ carrierStart : ℝ}, 0 < B → 0 < εM → 0 < high →
        δ ∈ Ioo 0 1 → ∀ (hCarrier : 0 < carrierStart),
      ∀ (fastStart : ℕ) (floor : ℝ) (cost : ℕ → ℝ),
      let ε := c.mass / 4800
      let ϑ := trialPhysicalLogCutoff c
      let terms := trialOrderedEinsteinTerms c
      ∃ (b₀ : ℝ)
        (S : ∀ j : {j : ℕ // J ≤ j},
          TrialOrderedGramStageData x trialProfiles ha C₀ b₀ ε (hJ.trans j.property)
            (hb j j.property) (hbj j j.property) (hL j j.property) (terms j))
        (W : Windows) (m : ℕ) (M : Canonical.RadialDelay.UpperMesh) (C : Blocks M)
        (hStage : ∀ r, 3 ≤ W.stage r) (hRes : 1 ≤ C.Eres)
        (hCa : C.a = a) (hCm : C.trialPower = m),
        let d := physicalDelayDesign c M W
        let A := activeProjectionData x d trialProfiles ha hCarrier m (fun r _ => hStage r)
        let V := physicalReserveData x C ϑ hRes
        let Afit : Data x d.windows V.blocks.a V.blocks.trialPower := hCa.symm ▸ hCm.symm ▸ A
        ∃ hPay : ∀ i ≥ m, ∃ hj : J ≤ d.windows.stage (scale i),
            (S ⟨d.windows.stage (scale i), hj⟩).onset ≤ scale i,
          let rows := fun i => if m ≤ i then
            trialOrderedGramShell x (trialOrderedExteriorTaper_measurable W i) d A i
              (trialOrderedGramDyadic x d A b L terms hJ hb hbj hL S hPay i)
            else 0
          ∃ (G : TrialShellBounds x.F.energy rows (c.mass*a) (24*ε/c.mass))
            (F : FixedRowHilbertSum x.H) (E : Spectral x.H Four),
            W.high = high ∧ W.δ = δ ∧ W.fastStart = fastStart ∧ M.B = B ∧ M.ε = εM ∧
            floor < C.Eres ∧
            16 ≤ C.Eres ∧ 16/a ≤ C.Eres ∧
            (∀ r ≥ C.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1 + r)) ∧
            (∀ r ≥ scale m, ∃ hj : J ≤ W.stage r,
              let j : {j : ℕ // J ≤ j} := ⟨W.stage r, hj⟩
              trialOrderedGramCutWidth c j 1 (S j).saturation (S j).slack (j.val ^ 4) ≤ r ∧ cost j ≤ r) ∧
            IsSelfAdjoint G.operator ∧
            (∀ (out : Bool) (v w : x.H.E), Graph x.F.energy.operator v w →
              Tendsto (fun t => ∑' i, rows i (x.F.free t v)) (times out) (𝓝 0)) ∧
            (∀ U : Set Space3, MeasurableSet U →
              E.P (Prod.snd ⁻¹' U) = x.F.charge.P (Prod.snd ⁻¹' U)) ∧
            (∀ D, MeasurableSet D → Commute A.active (E.P D)) ∧
            (∀ D, MeasurableSet D → E.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active)) ∧
            (∀ j, Canonical.UpperClock.fittedCell E M j * V.R4 j = V.R4 j) ∧
            (∀ j, F.row (C.block j) * (Canonical.UpperClock.fittedCell E M j * A.active) =
              Canonical.UpperClock.fittedCell E M j * A.active) ∧
            (∀ j (out : Bool) (v : x.H.E),
              Tendsto (fun t => delayFreeConjugate x (Canonical.UpperClock.fittedCell E M j) t v)
                (times out) (𝓝 (cellProjection x M j v))) ∧
            (∀ D, MeasurableSet D → Commute (Canonical.UpperClock.fittedProjection d V Afit) (E.P D)) ∧
            (∀ j, Canonical.UpperClock.fittedCell E M j * V.R j = V.R j) ∧
            TrialRoundedControls x d A V G F E ∧
            (∀ j I, Commute (shellLegCountProjection x (trialSmallLegRegion_measurable c (C.d j)) I)
              (Canonical.UpperClock.fittedCell E M j)) := by
  let ε := c.mass / 4800
  have hMass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hε : 0 < ε := div_pos hMass (by norm_num)
  have hSmall : 24*ε/c.mass ≤ 1/200 := by
    dsimp only [ε]
    field_simp
    norm_num
  obtain ⟨b₀, _, a₀, ha₀, bmin, hbmin, hSetup⟩ :=
    exists_trialOrderedEinsteinSetup x (trialPhysicalLogCutoff c) C₀ hε
  refine ⟨a₀, ha₀, bmin, hbmin, ?_⟩
  intro a ha ha₀' ha₄ b L J hJ hb hbmin' hbj hL B εM high δ carrierStart
    hB hM hhigh hδ hCarrier fastStart floor cost
  dsimp only
  obtain ⟨S, W, m, M, C, hHigh', hδ', hFast, hStage, _, hMB, hMε, hCa, hCm,
    hRes, hFloor, hSlow, hPay⟩ :=
    hSetup ha ha₀' ha₄ b L J hJ hb hbmin' hbj hL hB hM hhigh hδ fastStart
      (max (max floor (4 / c.mass)) (max 16 (16/a)))
      (fun k => max (cost k) (Real.exp ((k : ℝ)^4)))
  subst a
  subst m
  let d := physicalDelayDesign c M W
  let A := activeProjectionData x d trialProfiles ha hCarrier C.trialPower (fun r _ => hStage r)
  let V := physicalReserveData x C (trialPhysicalLogCutoff c) hRes
  have hPay' (i : ℕ) (hi : C.trialPower ≤ i) :
      ∃ hj : J ≤ d.windows.stage (scale i), (S ⟨d.windows.stage (scale i), hj⟩).onset ≤ scale i :=
    (hPay (scale i) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi)).imp fun _ h => h.1
  have hFloor' : 4 / c.mass ≤ V.blocks.Eres := ((le_max_right _ _).trans ((le_max_left _ _).trans_lt hFloor).le)
  have h16 : 16 ≤ C.Eres := (le_max_left _ _).trans ((le_max_right _ _).trans_lt hFloor).le
  have hSoft : 16/C.a ≤ C.Eres := (le_max_right _ _).trans ((le_max_right _ _).trans_lt hFloor).le
  have hCountStage (i : ℕ) (hi : C.trialPower ≤ i) :
      Real.exp ((W.stage (scale i) : ℝ)^4) ≤ scale i := by
    obtain ⟨_, h⟩ := hPay (scale i) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi)
    exact (le_max_right _ _).trans h.2.2
  obtain ⟨G, F, E, _, hG, _, hEnds, hSpatial, hA, hOutside, _, _, _, hReserve, hRows, hCellEnds, hControls, hCount⟩ :=
    exists_trialOrderedGramRounded_withCount x d A V hFloor'
      b L (trialOrderedEinsteinTerms c) hJ hb hbj hL S hPay'
      (trialOrderedExteriorTaper W) (trialOrderedExteriorTaper_measurable W) hε.le hSmall
  exact ⟨b₀, S, W, C.trialPower, M, C, hStage, hRes, rfl, rfl, hPay', G, F, E, hHigh', hδ', hFast, hMB, hMε,
    (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hFloor), h16, hSoft, hSlow, fun r hr => (hPay r hr).imp fun _ h => ⟨h.2.1, (le_max_left _ _).trans h.2.2⟩,
    hG, hEnds, hSpatial, hA, hOutside, hReserve, hRows, hCellEnds,
    fun D hD => fittedProjection_commutes_trialEvent d V A E hD (hA D hD) (hOutside D hD),
    fittedCell_fullReserve_of_outside d V A E hOutside ha₄ h16 hSoft (fun r _ => hStage r) hSlow,
    hControls, hCount hSoft hCountStage⟩

/-- Fix the soft and reserve thresholds before choosing the actual ordered
trial and its rounded joint resolution. The remaining design inputs are
the slow reserve sequence, the localization widths and the further
stagewise prices. The fitted-cell conclusion uses the physical fine mesh,
not a replacement resolution with a bounded energy coordinate. -/
theorem exists_trialEinsteinRoundedWitness {c : Constants} (x : Realized c) (C₀ : ℝ) :
    ∃ a₀ > 0, ∃ bmin > 0,
      ∀ {a : ℝ} (ha : 0 < a), a ≤ a₀ → a ≤ 4 →
      ∀ (b L : ℕ → ℝ) (J : ℕ) (hJ : 3 ≤ J)
        (hb : ∀ j ≥ J, 0 < b j) (_hbmin : ∀ j ≥ J, bmin ≤ b j)
        (hbj : ∀ j ≥ J, b j ≤ (j : ℝ)^18) (hL : ∀ j ≥ J, 0 < L j),
      ∀ {B εM high δ carrierStart : ℝ}, 0 < B → 0 < εM → 0 < high →
        δ ∈ Ioo 0 1 → ∀ (hCarrier : 0 < carrierStart),
      ∀ (fastStart : ℕ) (floor : ℝ) (cost : ℕ → ℝ),
      let ε := c.mass / 4800
      let ϑ := trialPhysicalLogCutoff c
      let terms := trialOrderedEinsteinTerms c
      ∃ (b₀ : ℝ)
        (S : ∀ j : {j : ℕ // J ≤ j},
          TrialOrderedGramStageData x trialProfiles ha C₀ b₀ ε (hJ.trans j.property)
            (hb j j.property) (hbj j j.property) (hL j j.property) (terms j))
        (W : Windows) (m : ℕ) (M : Canonical.RadialDelay.UpperMesh) (C : Blocks M)
        (hStage : ∀ r, 3 ≤ W.stage r) (hRes : 1 ≤ C.Eres),
        let d := physicalDelayDesign c M W
        let A := activeProjectionData x d trialProfiles ha hCarrier m (fun r _ => hStage r)
        let V := physicalReserveData x C ϑ hRes
        ∃ hPay : ∀ i ≥ m, ∃ hj : J ≤ d.windows.stage (scale i),
            (S ⟨d.windows.stage (scale i), hj⟩).onset ≤ scale i,
          let rows := fun i => if m ≤ i then
            trialOrderedGramShell x (trialOrderedExteriorTaper_measurable W i) d A i
              (trialOrderedGramDyadic x d A b L terms hJ hb hbj hL S hPay i)
            else 0
          ∃ (G : TrialShellBounds x.F.energy rows (c.mass*a) (24*ε/c.mass))
            (F : FixedRowHilbertSum x.H) (E : Spectral x.H Four),
            W.high = high ∧ W.δ = δ ∧ W.fastStart = fastStart ∧ M.B = B ∧ M.ε = εM ∧
            C.a = a ∧ C.trialPower = m ∧ floor < C.Eres ∧
            (∀ r ≥ C.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1 + r)) ∧
            (∀ r ≥ scale m, ∃ hj : J ≤ W.stage r,
              let j : {j : ℕ // J ≤ j} := ⟨W.stage r, hj⟩
              trialOrderedGramCutWidth c j 1 (S j).saturation (S j).slack (j.val ^ 4) ≤ r ∧ cost j ≤ r) ∧
            IsSelfAdjoint G.operator ∧
            (∀ (out : Bool) (v w : x.H.E), Graph x.F.energy.operator v w →
              Tendsto (fun t => ∑' i, rows i (x.F.free t v)) (times out) (𝓝 0)) ∧
            (∀ U : Set Space3, MeasurableSet U →
              E.P (Prod.snd ⁻¹' U) = x.F.charge.P (Prod.snd ⁻¹' U)) ∧
            (∀ D, MeasurableSet D → Commute A.active (E.P D)) ∧
            (∀ D, MeasurableSet D → E.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active)) ∧
            (∀ j, Canonical.UpperClock.fittedCell E M j * V.R4 j = V.R4 j) ∧
            (∀ j, F.row (C.block j) * (Canonical.UpperClock.fittedCell E M j * A.active) =
              Canonical.UpperClock.fittedCell E M j * A.active) ∧
            (∀ j (out : Bool) (v : x.H.E),
              Tendsto (fun t => delayFreeConjugate x (Canonical.UpperClock.fittedCell E M j) t v)
                (times out) (𝓝 (cellProjection x M j v))) := by
  obtain ⟨a₀,ha₀,bmin,hmin,h⟩ := exists_trialEinsteinFittedWitness x C₀
  refine ⟨a₀,ha₀,bmin,hmin,?_⟩
  intro a ha ha₀' ha₄ b L J hJ hb hbmin hbj hL B εM high δ carrierStart
    hB hM hhigh hδ hCarrier fastStart floor cost
  obtain ⟨b₀,S,W,m,M,C,hStage,hRes,hCa,hCm,hPay,G,F,E,hHigh,hδ',hFast,hMB,hMε,
    hFloor,_,_,hSlow,hCost,hG,hEnds,hSpatial,hA,hOutside,hReserve,hRows,hCellEnds,_⟩ :=
    h ha ha₀' ha₄ b L J hJ hb hbmin hbj hL hB hM hhigh hδ hCarrier fastStart floor cost
  exact ⟨b₀,S,W,m,M,C,hStage,hRes,hPay,G,F,E,hHigh,hδ',hFast,hMB,hMε,hCa,hCm,
    hFloor,hSlow,hCost,hG,hEnds,hSpatial,hA,hOutside,hReserve,hRows,hCellEnds⟩

end QG.Scalar.Scattering
