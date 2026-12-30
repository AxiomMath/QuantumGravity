import QG.Scalar.Measurements.Stations.Cells.StationCellSourcePath
import QG.Scalar.Measurements.Stations.Optics.StationLaunchCutEstimate

/-! Approximation of the physical source by smooth data separated from the launch face. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem launchCut_path {g h : ℝ × ℝ → ℝ} (hg : HasCompactSupport g)
    (hh : ContDiff ℝ ∞ h) (hSub : tsupport h ⊆ tsupport g) {b : ℝ}
    (hz : ∀ j ≤ 8, ∀ x, iteratedDeriv j (fun t => h (t,x)) b = 0)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hSmall : ∀ j ≤ 8, ∀ x t, t < b → ‖iteratedDeriv j (fun s => h (s,x)) t‖ ≤ δ) :
    let K := stationCellShear ⁻¹' tsupport g
    let T := Prod.fst '' K
    let S := Prod.snd '' K
    let hK : IsCompact K := stationCellShear.isCompact_preimage.mpr hg
    let hS : IsCompact S := hK.image continuous_snd
    let M := indicatorConstLp (μ := volume) 2 hS.isClosed.measurableSet hS.measure_lt_top.ne (1:ℝ)
    ∃ U : ℝ → Lp ℝ 2 (volume : Measure ℝ),
      ContDiff ℝ 8 U ∧ tsupport U ⊆ T ∧
      (∀ s, ⇑(U s) =ᵐ[volume] fun x => -stationCellPhysicalSource b h (s,x)) ∧
      ∀ j ≤ 8, (∫ s : ℝ, ‖iteratedDeriv j U s‖^2) ≤ volume.real T * (δ * ‖M‖)^2 := by
  intro K T S hK hS M
  have hT : IsCompact T := hK.image continuous_fst
  have hc : HasCompactSupport h := hg.of_isClosed_subset (isClosed_tsupport h) hSub
  obtain ⟨P, hP⟩ := stationCellSourcePath hh hc (d := 9) (b := b) (fun j hj => hz j (by omega))
  have hJet (j : ℕ) (hj : j < 9) : iteratedDeriv j (P 0) = P j := by
    induction j with
    | zero => rw [iteratedDeriv_zero]
    | succ j ih =>
      rw [iteratedDeriv_succ, ih (by omega)]
      exact funext fun s => ((hP j (by omega)).2.2.2.2.2 hj s).deriv
  have hSmooth : ContDiff ℝ 8 (P 0) := by
    apply (contDiff_nat_iff_iteratedDeriv (n := 8)).mpr
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [hJet j (by omega)]
      exact (hP j (by omega)).1
    · rw [hJet j (by omega)]
      exact fun s => ((hP j (by omega)).2.2.2.2.2 (by omega) s).differentiableAt
  have hZero (j : ℕ) (hj : j < 9) (s : ℝ) (hs : s ∉ T) : P j s = 0 := by
    apply (hP j hj).2.2.2.2.1 s
    intro x hx
    exact hs ⟨(s,x), hSub hx, rfl⟩
  refine ⟨fun s => -P 0 s, hSmooth.neg, ?_, ?_, ?_⟩
  · refine closure_minimal (fun s hs => ?_) hT.isClosed
    by_contra hout
    exact hs (by simp [hZero 0 (by decide) s hout])
  · intro s
    filter_upwards [Lp.coeFn_neg (P 0 s), (hP 0 (by decide)).2.2.2.1 s] with x hn hp
    simpa only [iteratedDeriv_zero, stationCellPhysicalSource, stationCellZeroTime] using
      hn.trans (congrArg Neg.neg hp)
  · intro j hj
    have hNorm (s : ℝ) : ‖P j s‖ ≤ δ * ‖M‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(hP j (by omega)).2.2.2.1 s,
        (show (M : ℝ → ℝ) =ᵐ[volume] S.indicator (fun _ => 1) from indicatorConstLp_coeFn)]
        with x hp hm
      rw [hp, hm]
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, norm_one, mul_one]
        split_ifs with ht
        · exact hSmall j hj x (s+x) ht
        · simpa only [norm_zero] using hδ
      · have hOutside : (fun t => h (t,x)) = (0 : ℝ → ℝ) := by
          funext t
          apply image_eq_zero_of_notMem_tsupport
          intro ht
          exact hx ⟨(t-x,x), by change (t-x+x,x) ∈ tsupport g; simpa using hSub ht, rfl⟩
        simp [hOutside, indicator_of_notMem hx]
    simp only [iteratedDeriv_fun_neg, hJet j (by omega), norm_neg]
    let F := T.indicator (fun _ => (δ * ‖M‖)^2)
    calc
      _ ≤ ∫ s : ℝ, F s := by
        have hInt : Integrable F volume :=
          (integrableOn_const (C := (δ * ‖M‖)^2) hT.measure_lt_top.ne).integrable_indicator
            hT.isClosed.measurableSet
        apply integral_mono_of_nonneg (Eventually.of_forall fun s => sq_nonneg ‖P j s‖) hInt
        apply Eventually.of_forall
        intro s
        by_cases hs : s ∈ T
        · simp only [F, indicator_of_mem hs]
          exact pow_le_pow_left₀ (norm_nonneg _) (hNorm s) 2
        · simp [F, indicator_of_notMem hs, hZero j (by omega) s hs]
      _ = _ := by simp only [F, integral_indicator hT.isClosed.measurableSet, setIntegral_const, smul_eq_mul]

theorem stationLaunchCut {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {b : ℝ} (hz : ∀ j ≤ 8, ∀ x, iteratedDeriv j (fun t => g (t,x)) b = 0) :
    ∀ ε > (0:ℝ), ∃ f : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ stationCellShear ⁻¹' tsupport g ∧
      (∀ a ∈ tsupport f, a.1+a.2 < b) ∧ ∃ U : ℝ → Lp ℝ 2 (volume : Measure ℝ),
        ContDiff ℝ 8 U ∧ tsupport U ⊆ Prod.fst '' (stationCellShear ⁻¹' tsupport g) ∧
        (∀ s, ⇑(U s) =ᵐ[volume] fun x => f (s,x) - stationCellPhysicalSource b g (s,x)) ∧
        (∀ j ≤ 8, (∫ s : ℝ, ‖iteratedDeriv j U s‖^2) ≤ ε) := by
  intro ε hε
  obtain ⟨C, hC, hJet⟩ := stationLaunchCut_jet_bound hg hc hz
  let K := stationCellShear ⁻¹' tsupport g
  let T := Prod.fst '' K
  let S := Prod.snd '' K
  have hK : IsCompact K := stationCellShear.isCompact_preimage.mpr hc
  have hS : IsCompact S := hK.image continuous_snd
  let M := indicatorConstLp (μ := volume) 2 hS.isClosed.measurableSet hS.measure_lt_top.ne (1:ℝ)
  let A := volume.real T * (C * ‖M‖)^2
  have hA : 0 ≤ A := by positivity
  let r := min 1 (ε / (1+A))
  have hr : 0 < r := lt_min (by norm_num) (div_pos hε (by positivity))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrA : r * (1+A) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let χ := stationLaunchCutTransition b r
  let h (z : ℝ × ℝ) := χ z.1 * g z
  let f₀ (z : ℝ × ℝ) := (1-χ z.1) * g z
  let f := f₀ ∘ stationCellShear
  have hχ : ContDiff ℝ ∞ (fun z : ℝ × ℝ => χ z.1) :=
    (stationLaunchCutTransition_smooth b r).comp contDiff_fst
  have hf : ContDiff ℝ ∞ f :=
    ((contDiff_const.sub hχ).mul hg).comp ((contDiff_fst.add contDiff_snd).prodMk contDiff_snd)
  have hfSub : tsupport f ⊆ K := by
    rw [show f = f₀ ∘ stationCellShear from rfl, tsupport_comp_eq_preimage]
    exact preimage_mono tsupport_mul_subset_right
  have hfOff (z : ℝ × ℝ) (hz : b-r/2 ≤ z.1+z.2) : f z = 0 := by
    change (1-χ (z.1+z.2)) * g (z.1+z.2,z.2) = 0
    rw [show χ (z.1+z.2) = 1 from stationLaunchCutTransition_one hr hz, sub_self, zero_mul]
  have hfFace : tsupport f ⊆ {z : ℝ × ℝ | z.1+z.2 ≤ b-r/2} := by
    refine closure_minimal (fun z hz => ?_) (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
    exact le_of_not_gt fun hz' => hz (hfOff z hz'.le)
  have hhZ (j : ℕ) (hj : j ≤ 8) (x : ℝ) : iteratedDeriv j (fun s => h (s,x)) b = 0 := by
    have hNear : (fun s => h (s,x)) =ᶠ[𝓝 b] (fun s => g (s,x)) := by
      filter_upwards [lt_mem_nhds (show b-r/2 < b by linarith)] with s hs
      change χ s * g (s,x) = g (s,x)
      rw [show χ s = 1 from stationLaunchCutTransition_one hr hs.le, one_mul]
    exact (hNear.iteratedDeriv_eq j).trans (hz j hj x)
  obtain ⟨U, hU, hUSub, hURep, hUEnergy⟩ := launchCut_path hc (hχ.mul hg)
    tsupport_mul_subset_right hhZ (mul_nonneg hC hr.le) (hJet r hr hr1)
  refine ⟨f, hf, hK.of_isClosed_subset (isClosed_tsupport f) hfSub, hfSub,
    fun z hz => (hfFace hz).trans_lt (by linarith), U, hU, hUSub, ?_, ?_⟩
  · intro s
    filter_upwards [hURep s] with x hx
    rw [hx]
    change -(if s+x < b then χ (s+x) * g (s+x,x) else 0) =
      (1-χ (s+x)) * g (s+x,x) - (if s+x < b then g (s+x,x) else 0)
    split_ifs with ht
    · ring
    · rw [show χ (s+x) = 1 from stationLaunchCutTransition_one hr (by linarith [le_of_not_gt ht])]
      ring
  · intro j hj
    have hE : (∫ s : ℝ, ‖iteratedDeriv j U s‖^2) ≤ volume.real T * (C*r*‖M‖)^2 :=
      hUEnergy j hj
    calc
      _ ≤ A * r^2 := hE.trans_eq (by dsimp [A]; ring)
      _ ≤ r * (1+A) := by
        have hr2 : r^2 ≤ r := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
        calc
          A * r^2 ≤ A * r := mul_le_mul_of_nonneg_left hr2 hA
          _ ≤ r * (1+A) := by nlinarith
      _ ≤ ε := hrA

end QG.Scalar.Measurements.Stations
