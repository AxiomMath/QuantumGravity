import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRestore

/-! The literal reached comparison suffices for the frozen weighted Rare law. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn
open private subpower_add_const from QG.Scalar.Fields.Returns.Closing.RareReturnSecondDerivative

variable {c : Constants} {x : Realized c}

/-- A comparison on the reached free remainder and the actual physical
exit, both with the same scalar phase. The free Taylor error is priced
separately. Installation is priced on that literal remainder; no graph
bound on arbitrary vectors through the full installed product is assumed. -/
def RareReturnClosingComparison (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (z : Label) (hz : Annular (amplitude c.hbar z))
    (T L b : ℝ) (single : x.H.E) (C F I : ℝ) : Prop :=
  let t := L*T
  let g := L • dilate L (amplitude c.hbar z)
  let q := freeFlight t g
  let τ := -1 / c.hbar
  let X := configuration ((A.form (shift q)).drift (-τ)) +
    freeFlight t (configuration ((A.form (shift g)).drift τ))
  let P := S.displacement (((b^2 : ℝ) : ℂ) • X)
  let Y := A.W S B (-((b : ℂ) • q)) (x.F.free t (A.W S B ((b : ℂ) • g) S.vac))
  let D := (x.F.scaling L).symm
  let V := (x.J.trans x.energyMap).trans D
  let d := closingPulse c T z hz
  let exit := D (x.energyMap (exitRun w d L b x.o))
  let s := L*b^2
  ∃ (phase : ℂ) (a centre : x.H.E) (Kclock Kvac Kpair Kmap : ℝ), ‖phase‖ = 1 ∧
    (S.wave 2 a =ᵐ[volume] filteredRarePairSector c d (rareShearFilter x.θ.boundary.cut.cut L) 0) ∧
    (∀ m, m ≠ 2 → S.wave m a =ᵐ[volume] 0) ∧
    let pair := D.symm a
    let R := P.symm (phase⁻¹ • Y) - (S.vac + (b : ℂ) • pair)
    x.F.energy.graphBound (1/2) (D R) (|F| * (b^2 + |b| * s)) ∧
    x.F.energy.graphBound (1/2) (V (P R) - D R) Kmap ∧
    x.F.energy.graphBound (1/2) (phase⁻¹ • exit - V (phase⁻¹ • Y) -
      (b : ℂ) • (rareReturn_exitDerivative w d L - V pair) - centre) Kclock ∧
    x.F.energy.graphBound (1/2) (V (P S.vac) + centre - x.F.o - (s : ℂ) • single) Kvac ∧
    x.F.energy.graphBound (1/2) (V (P pair) - V pair) Kpair ∧
    Kclock + Kvac + |b| * Kpair + Kmap ≤ C*s^2 + |I| * (|b| / L + |b| * s)

/-- Sum the compared reached remainder, the displaced vacuum and pair,
and the compensated clock while preserving the free word's phase. -/
theorem rareReturn_closing_comparison_exit (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (z : Label) (hz : Annular (amplitude c.hbar z))
    (T : ℝ) {L : ℝ} (hL : 0 < L) (b : ℝ) (single : x.H.E) {C F I : ℝ}
    (h : RareReturnClosingComparison w A S B z hz T L b single C F I) :
    ∃ phase : ℂ, ‖phase‖ = 1 ∧
      let d := closingPulse c T z hz
      let exit := (x.F.scaling L).symm (x.energyMap (exitRun w d L b x.o))
      let s := L*b^2
      x.F.energy.graphBound (1/2) (phase⁻¹ • exit - x.F.o -
        ((s : ℂ) • single + (b : ℂ) • rareReturn_exitDerivative w d L))
        (C*s^2 + (|F| + |I|)*(|b| / L + b^2 + |b| * s)) := by
  obtain ⟨phase, a, centre, Kclock, Kvac, Kpair, Kmap, hPhase, _, _, hFree, hMap, hClock,
    hVac, hPair, hPrice⟩ := h
  obtain ⟨u, hu, huN⟩ := hFree
  obtain ⟨v, hv, hvN⟩ := hMap
  simp only [LinearIsometryEquiv.symm_symm] at hu hv hClock hVac hPair
  obtain ⟨w₀, hw, hwN⟩ := rareReturn_closing_restore_graph w A S B z hz L T b (1/2)
    phase (x.F.scaling L a) single centre hClock hVac hPair
  refine ⟨phase, hPhase, w₀+v+u, ?_, ?_⟩
  · have hTogether := graphMem.mpr ((x.F.energy.power (1/2)).graph.add_mem
      ((x.F.energy.power (1/2)).graph.add_mem (graphMem.mp hw) (graphMem.mp hv)) (graphMem.mp hu))
    convert hTogether using 1
    simp only [Prod.fst_add]
    abel
  · have hs : 0 ≤ L*b^2 := by positivity
    calc
      _ ≤ ‖w₀‖ + ‖v‖ + ‖u‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (Kclock + Kvac + |b| * Kpair + Kmap) + |F| * (b^2 + |b| * (L*b^2)) := by gcongr
      _ ≤ (C*(L*b^2)^2 + |I| * (|b| / L + |b| * (L*b^2))) + |F| * (b^2 + |b| * (L*b^2)) :=
        add_le_add hPrice le_rfl
      _ ≤ _ := by
        nlinarith only [mul_nonneg (abs_nonneg F) (div_nonneg (abs_nonneg b) hL.le),
          mul_nonneg (abs_nonneg I) (sq_nonneg b)]

/-- The frozen weighted Rare law follows from the half-order registered
pair rate and the comparison on the literal reached remainder. The exact
one-particle return replaces the leading single at the existing signed
classical rate. Both inputs are lowered from the same half-order graph
for all admissible Borel test orders. -/
theorem rare_of_registered_closing_comparison
    (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (e : Canonical.Background x)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)) (D : RareGapCut)
    {r : Amp} (hr : Canonical.ReturnWave e (closingPulse c T z hz) r)
    (L b : ℕ → ℝ) (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop (𝓝 0))
    {single : x.H.E} (hSingle : S.wave 1 single =ᵐ[volume] rareSingleSector r)
    (hSingle₀ : ∀ m, m ≠ 1 → S.wave m single =ᵐ[volume] 0)
    (hOpening :
      let d := closingPulse c T z hz
      let hd := closingPulse_closing c T z hz
      ∃ E : ℕ → ℝ, subpower atTop L E 0 ∧ ∀ᶠ n in atTop,
        x.F.energy.graphBound (1/2)
          (rareReturn_exitDerivative w d (L n) - rareReturn_filteredPairColumn S d hd D (L n))
          (E n / L n))
    (hCompare : ∃ (C : ℝ) (F I : ℕ → ℝ), subpower atTop L F 0 ∧ subpower atTop L I 0 ∧
      ∀ᶠ n in atTop, RareReturnClosingComparison w A S B z hz T (L n) (b n) single C (F n) (I n)) :
    Rare w (closingPulse c T z hz) r L b := by
  let d := closingPulse c T z hz
  have hPos := (freeOrbit x.F c.quantum).positive
  apply rare_of_twoKick_derivative_and_nonlinear_remainder w S hF e T z hz D hr L b hsmall hs
  · dsimp only
    intro j hj
    obtain ⟨E, hE, hRate⟩ := hOpening
    refine ⟨E, hE, ?_⟩
    filter_upwards [hRate] with n hn
    obtain ⟨u, hu, huN⟩ := hn
    obtain ⟨v, hv, hvN⟩ := powerMono hPos (show j/2 ≤ 1/2 by linarith [hj.2]) hu
    exact ⟨v, hv, hvN.trans huN⟩
  · dsimp only
    intro j hj
    obtain ⟨C, F, I, hF', hI, hCmp⟩ := hCompare
    obtain ⟨a, K, hK, hA, hA₀, hRate⟩ := rareReturnSingle_of_returnWave S hF e d hr L b hsmall hSingle hSingle₀
    have hPrice : subpower atTop L (fun n => (|F n| + |I n|)+K) 0 := by
      have hh := subpower_add_const hsmall.1 (subpower_zero_add hsmall.1 hF' hI) hK
      simpa only [abs_of_nonneg (add_nonneg (abs_nonneg (F _)) (abs_nonneg (I _)))] using hh
    refine ⟨C, _, hPrice, ?_⟩
    filter_upwards [hCmp, hA, hRate 1 (by norm_num),
      hsmall.1.eventually (eventually_gt_atTop (0 : ℝ))] with n hn ha hRate hnL
    obtain ⟨phase, hPhase, u, hu, huN⟩ := rareReturn_closing_comparison_exit w A S B z hz T hnL (b n) single hn
    obtain ⟨v, hv, hvN⟩ := hRate
    let s := countScale L b n
    let exit := (x.F.scaling (L n)).symm (x.energyMap (exitRun w d (L n) (b n) x.o))
    have hGraph : Graph (x.F.energy.power (1/2))
        (phase⁻¹ • exit - x.F.o - (a n + (b n : ℂ) • rareReturn_exitDerivative w d (L n))) (u-v) := by
      convert graphMem.mpr ((x.F.energy.power (1/2)).graph.sub_mem (graphMem.mp hu) (graphMem.mp hv)) using 1
      simp only [exit, d, countScale]
      abel
    obtain ⟨y, hy, hyN⟩ := powerMono hPos (show j/2 ≤ 1/2 by linarith [hj.2]) hGraph
    have hS : 0 ≤ s := mul_nonneg hnL.le (sq_nonneg (b n))
    have hSize : ‖y‖ ≤ C*s^2 + ((|F n| + |I n|)+K)*(|b n| / L n + b n^2 + |b n| * s) := by
      change ‖v‖ ≤ K * |b n| * |s| at hvN
      rw [abs_of_nonneg hS] at hvN
      calc
        _ ≤ ‖u‖ + ‖v‖ := hyN.trans (norm_sub_le _ _)
        _ ≤ (C*s^2 + (|F n| + |I n|)*(|b n| / L n + b n^2 + |b n| * s)) + K*|b n| * s :=
          add_le_add huN hvN
        _ ≤ _ := by
          nlinarith only [mul_nonneg hK (div_nonneg (abs_nonneg (b n)) hnL.le),
            mul_nonneg hK (sq_nonneg (b n))]
    refine ⟨1, phase⁻¹, by simp [hPhase], a n, y, ha, hA₀ n, ?_, hSize⟩
    simpa only [one_smul] using hy

end QG.Scalar.Fields
