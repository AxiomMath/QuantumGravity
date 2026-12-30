import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareIdealGraph
import QG.Scalar.Fields.Returns.Laws.Concentration

/-! A phase-oriented quiet norm comparison implies the rare graph
expansion against the canonical single and the unfiltered opening. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private normalizedLeading leading_ratios_le closingRareScale_pos
  graphBound_add_rare graphBound_smul_rare graphBound_radius_rare
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private leadingGraphs from QG.Scalar.Fields.Returns.Laws.RareLeading

variable {c : Constants} {x : Realized c}

/-- The moderate-scale ideal comparison on one fixed scalar closing
history uses the supplied phase for every order below one half. -/
theorem closingList_rareOriented_of_idealNorm (w : Field x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (d : History) (hd : closing c d) (D : RareGapCut)
    (e : Canonical.Background x) {r : Amp} (hr : Canonical.ReturnWave e d r)
    {L b : ℕ → ℝ} (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop (𝓝 0))
    {M c₀ C : ℝ} (hM : 0 < M) (hc : 0 < c₀) (hC : 0 ≤ C)
    (hRange : ∀ᶠ n in atTop, (L n)^(-M) ≤ closingRareScale L b n)
    (q : ℕ → ℂ) (hq : ∀ n, ‖q n‖ = 1) (v : ℕ → x.H.E)
    (hQuiet : ∀ m : ℕ, ∃ K, ∀ᶠ n in atTop,
      x.F.energy.graphBound m (closingSpectralRun w d (L n) (b n) x.F.o) K)
    (hSingle : ∀ p ∈ Ico (0 : ℝ) (1/2), ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      x.F.energy.graphBound p (v n-closingList_pulseSingle S hr.1) δ)
    (hOpening : ∃ F : ℕ → ℝ, subpower atTop L F 0 ∧ ∀ᶠ n in atTop,
      x.F.energy.graphBound (1/2)
        (rareReturn_exitDerivative w d (L n)-rareReturn_filteredPairColumn S d hd D (L n))
        (F n/L n))
    (hNorm : ∀ᶠ n in atTop,
      let s := countScale L b n
      let ρ := closingRareScale L b n
      ‖q n • closingSpectralRun w d (L n) (b n) x.F.o-x.F.o -
        ((s : ℂ) • v n + (b n : ℂ) • rareReturn_exitDerivative w d (L n))‖ ≤
        C*(ρ^2+ρ*(L n)^(-c₀))) :
    ClosingListPulseOriented w S d r L b := by
  let v₀ := closingList_pulseSingle S hr.1
  obtain ⟨hv,hv₀⟩ := closingList_pulseSingle_spec S hr.1
  obtain ⟨u,hu,hu₀⟩ := exists_rarePairVector S c d hd
  obtain ⟨F,hFprice,hOpen⟩ := hOpening
  obtain ⟨hAm,hGm,hAb,hGb,hAl,hGl⟩ := rareScalarFilters_spec x D L hsmall.1
  let J n := rareReturn_exitDerivative w d (L n)
  let U n := rareReturn_filteredPairColumn S d hd D (L n)
  let ρ := closingRareScale L b
  let s := countScale L b
  let E := x.F.energy
  have hPos := (freeOrbit x.F c.quantum).positive
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    have hb : Tendsto b atTop (𝓝 (0 : ℝ)) := hsmall.2.mono_right nhdsWithin_le_nhds
    change Tendsto (fun n => |b n| + |countScale L b n|) atTop (𝓝 0)
    simpa only [abs_zero, add_zero] using hb.abs.add hs.abs
  have hRate : Tendsto (fun n => |F n|/L n) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/2 : ℝ))).comp hsmall.1)
    · filter_upwards [hsmall.1.eventually_gt_atTop (0 : ℝ)] with n hn
      exact div_nonneg (abs_nonneg _) hn.le
    · filter_upwards [hsmall.1.eventually_gt_atTop (0 : ℝ), hFprice (1/2) (by norm_num)] with n hn hN
      have h := div_le_div_of_nonneg_right hN hn.le
      rw [zero_add, ← Real.rpow_sub_one hn.ne', show (1/2 : ℝ)-1 = -(1/2) by ring] at h
      exact h
  have hPair (p : ℝ) (hp : p ∈ Ico (0 : ℝ) (1/2)) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, E.graphBound p (J n-u) δ := by
    have hOrder : 2*p ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    obtain ⟨Z,hZ,hZlim⟩ := filteredRarePair_energy_graph_tendsto S c d hd hOrder
      (fun n => rareShearFilter x.θ.boundary.cut.cut (L n))
      (fun n => rareGapFilter x.θ.boundary.cut.cut D (L n)) hAm hGm hAb hGb hAl hGl U u
      (fun n => (rareReturn_filteredPairColumn_spec S d hd D (L n)).1)
      (fun n => (rareReturn_filteredPairColumn_spec S d hd D (L n)).2) hu hu₀
    have hSum : Tendsto (fun n => |F n|/L n + ‖Z n‖) atTop (𝓝 0) := by
      simpa only [norm_zero, add_zero] using hRate.add hZlim.norm
    filter_upwards [hOpen,hsmall.1.eventually_gt_atTop (0 : ℝ),
      hSum.eventually (gt_mem_nhds hδ)] with n hOn hLn hδn
    obtain ⟨y,hy,hyN⟩ := hOn
    obtain ⟨z,hz,hzN⟩ := powerMono hPos hp.2.le hy
    have hZp : Graph (E.power p) (U n-u) (Z n) := by
      rw [show E = (S.fock c.hbar).energy from congrArg Fock.energy hF, show p = 2*p/2 by ring]
      exact hZ n
    have hA : E.graphBound p (J n-U n) (|F n|/L n) :=
      ⟨z,hz,hzN.trans (hyN.trans (div_le_div_of_nonneg_right (le_abs_self _) hLn.le))⟩
    have hB : E.graphBound p (U n-u) ‖Z n‖ := ⟨Z n,hZp,le_rfl⟩
    have h := graphBound_add_rare hA hB
    rw [sub_add_sub_cancel] at h
    exact graphBound_radius_rare h hδn.le
  let a n := q n • closingSpectralRun w d (L n) (b n) x.F.o-x.F.o
  let lead n := (s n : ℂ) • v n + (b n : ℂ) • J n
  have hQuietA (m : ℕ) : ∃ K, ∀ᶠ n in atTop, E.graphBound m (a n) K := by
    obtain ⟨K,hK⟩ := hQuiet m
    refine ⟨K+‖x.F.o‖,?_⟩
    have hVac : E.graphBound m x.F.o ‖x.F.o‖ := by
      refine ⟨x.F.o,?_,le_rfl⟩
      simpa only [x.Q.vacuum] using vacuum_power x m
    filter_upwards [hK] with n hn
    have h := graphBound_add_rare (graphBound_smul_rare (q n) hn) (graphBound_smul_rare (-1 : ℂ) hVac)
    simpa only [a, hq n, norm_neg, norm_one, one_mul, neg_one_smul, sub_eq_add_neg] using h
  refine ⟨q,v₀,u,⟨hv,hv₀,hu,hu₀⟩,hq,?_⟩
  intro p hp δ hδ
  let P := (p+1/2)/2
  have hpP : p < P := by dsimp [P]; linarith [hp.2]
  have hP : P ∈ Ico (0 : ℝ) (1/2) := by
    dsimp [P]
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hOrder : 2*P ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hP.1], by linarith [hP.2]⟩
  obtain ⟨y,z,hy,hz⟩ := leadingGraphs S d hd hr.1 hr.2.1 hv hv₀ hu hu₀ hOrder
  rw [show 2*P/2=P by ring, ← hF] at hy hz
  have hLead : ∃ K, ∀ᶠ n in atTop, E.graphBound P (lead n) (K*ρ n) := by
    refine ⟨(1+‖y‖)+(1+‖z‖),?_⟩
    filter_upwards [hSingle P hP 1 zero_lt_one,hPair P hP 1 zero_lt_one] with n hV hJ
    have hVn := graphBound_add_rare hV (show E.graphBound P v₀ ‖y‖ from ⟨y,hy,le_rfl⟩)
    have hJn := graphBound_add_rare hJ (show E.graphBound P u ‖z‖ from ⟨z,hz,le_rfl⟩)
    rw [sub_add_cancel] at hVn hJn
    have h := graphBound_add_rare (graphBound_smul_rare (s n : ℂ) hVn)
      (graphBound_smul_rare (b n : ℂ) hJn)
    rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at h
    apply graphBound_radius_rare h
    rw [add_mul, mul_comm (_ + ‖y‖), mul_comm (_ + ‖z‖)]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (by positivity))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (by positivity))
  let η := min (1/2 : ℝ) (c₀/(2*M))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hc (by positivity))
  have hη₁ : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hηc : M*η < c₀ := by
    have h := (le_div_iff₀ (show 0 < 2*M by positivity)).mp (min_le_right (1/2 : ℝ) (c₀/(2*M)))
    change η*(2*M) ≤ c₀ at h
    nlinarith only [h,hc]
  have hGraph := closingList_ideal_graph (x := x) E hPos hsmall.1 hρ hη hη₁ hηc
    hC (hp.2.le.trans (by norm_num)) hpP hRange hQuietA hLead hNorm (δ/3) (by positivity)
  filter_upwards [hGraph,hSingle p hp (δ/3) (by positivity),hPair p hp (δ/3) (by positivity),
    closingRareScale_pos hsmall] with n hGn hSn hJn hρn
  let α := ((s n/ρ n : ℝ) : ℂ)
  let β := ((b n/ρ n : ℝ) : ℂ)
  have hα : ‖α‖ ≤ 1 := (leading_ratios_le hρn).1
  have hβ : ‖β‖ ≤ 1 := (leading_ratios_le hρn).2
  have hBoth := graphBound_add_rare (graphBound_add_rare hGn
    (graphBound_smul_rare α hSn)) (graphBound_smul_rare β hJn)
  have hEq : ((ρ n : ℂ)⁻¹) • (a n-lead n) + α • (v n-v₀) + β • (J n-u) =
      closingRareDifference w d L b q n - normalizedLeading L b v₀ u n := by
    have hA : α • (v n-v₀) = ((ρ n : ℂ)⁻¹) • ((s n : ℂ) • (v n-v₀)) := by
      simp only [α, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, smul_smul, mul_comm]
    have hB : β • (J n-u) = ((ρ n : ℂ)⁻¹) • ((b n : ℂ) • (J n-u)) := by
      simp only [β, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, smul_smul, mul_comm]
    rw [hA,hB,← smul_add,← smul_add]
    dsimp only [closingRareDifference, normalizedLeading, ρ, a]
    rw [← smul_sub]
    congr 1
    simp only [lead, s, smul_sub]
    abel
  rw [hEq] at hBoth
  exact graphBound_radius_rare hBoth (by
    have hα' := mul_le_of_le_one_left (by positivity : 0 ≤ δ/3) hα
    have hβ' := mul_le_of_le_one_left (by positivity : 0 ≤ δ/3) hβ
    linarith)

end QG.Scalar.Dynamics.Radiation
