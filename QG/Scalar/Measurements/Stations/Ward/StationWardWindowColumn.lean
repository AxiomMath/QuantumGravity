import QG.Scalar.Measurements.Stations.Ward.StationWardColumnDecay
import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow
import QG.Scalar.Measurements.Stations.Waves.StationWaveTimePair

/-! Uniform Fourier decay for a time slice localized by a station window. -/

noncomputable section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

set_option maxHeartbeats 1000000 in
theorem stationWardWindowColumn {T b : ℝ} (ht : 0 < T)
    {ψ : ℝ × ℝ → ℝ} (cut : StationWaveWindow 0 T b ψ) (n : ℕ) :
    ∃ A > (0:ℝ), ∀ {r : ℝ}, 0 < r → ∀ {W : ℝ × ℝ → ℝ} {M : ℝ}, 0 ≤ M →
      (∀ t : ℝ, (t,r) ∈ tsupport ψ →
        ContDiffAt ℝ ∞ (fun s => W (s,r)) t ∧
          ∀ j ≤ n, |iteratedDeriv j (fun s => W (s,r)) t| ≤ M) →
      ∀ k : ℤ, (1+|(k:ℝ)|)^n * ‖stationWaveTimeColumn T (fun t => ψ (t,r)) W k r‖ ≤ A*M := by
  classical
  have hCompact : IsCompact (tsupport ψ) := cut.compact
  have hJetContinuous (j : ℕ) : Continuous (stationWaveTime ψ j) :=
    continuous_iff_continuousAt.mpr fun p =>
      (stationWaveTime_regular j 0 (cut.smooth.contDiffAt.of_le (by simp))).continuousAt
  have hEach (j : ℕ) : ∃ K : ℝ, ∀ p ∈ tsupport ψ, ‖stationWaveTime ψ j p‖ ≤ K :=
    hCompact.exists_bound_of_continuousOn (hJetContinuous j).continuousOn
  choose K hK using hEach
  let D := 1 + ∑ j ∈ Finset.range (n+1), max (K j) 0
  have hD : 0 < D :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => le_max_right (K j) 0)
  have hCut (r t : ℝ) (h : (t,r) ∈ tsupport ψ) (j : ℕ) (hj : j ≤ n) :
      ‖iteratedDeriv j (fun s => ψ (s,r)) t‖ ≤ D := by
    calc
      _ ≤ K j := hK j (t,r) h
      _ ≤ max (K j) 0 := le_max_left _ _
      _ ≤ ∑ i ∈ Finset.range (n+1), max (K i) 0 :=
        Finset.single_le_sum (fun i _ => le_max_right (K i) 0)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      _ ≤ D := le_add_of_nonneg_left zero_le_one
  let C := (2 : ℝ)^n * D
  have hC : 0 < C := mul_pos (by positivity) hD
  obtain ⟨A, hA, hDecay⟩ := stationWardColumnDecay ht n
  refine ⟨A * C, mul_pos hA hC, ?_⟩
  intro r _ W M hM hW k
  let v (t : ℝ) := ψ (t,r) * W (t,r)
  let f (t : ℝ) : ℂ := (v t : ℂ)
  have hSlice : ContDiff ℝ ∞ (fun t : ℝ => ψ (t,r)) :=
    cut.smooth.comp (contDiff_id.prodMk contDiff_const)
  have hGerm {t : ℝ} (h : (t,r) ∉ tsupport ψ) : v =ᶠ[𝓝 t] fun _ => 0 := by
    have hMap : Tendsto (fun s : ℝ => (s,r)) (𝓝 t) (𝓝 (t,r)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto hMap] with s hs
    change ψ (s,r) = 0 at hs
    simp only [v, hs, zero_mul]
  have hv : ContDiff ℝ ∞ v := contDiff_iff_contDiffAt.mpr fun t => by
    by_cases h : (t,r) ∈ tsupport ψ
    · exact hSlice.contDiffAt.mul (hW t h).1
    · exact contDiffAt_const.congr_of_eventuallyEq (hGerm h)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hv
  have hSupport : tsupport f ⊆ Ioo 0 T := by
    intro t ht'
    by_contra h
    have hOff : (t,r) ∉ tsupport ψ := fun hp => h ⟨(cut.support _ hp).1, (cut.support _ hp).2.1⟩
    have hZero : f =ᶠ[𝓝 t] fun _ => 0 := (hGerm hOff).mono fun s hs => by
      simp only [f, hs, Complex.ofReal_zero]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hZero) ht'
  have hDeriv (j : ℕ) (hj : j ≤ n) (t : ℝ) (_ : t ∈ Icc 0 T) :
      ‖iteratedDeriv j f t‖ ≤ C * M := by
    have hCast : iteratedDeriv j f t = ((iteratedDeriv j v t : ℝ) : ℂ) := by
      have he := Complex.ofRealCLM.iteratedFDeriv_comp_left
        (show ContDiffAt ℝ j v t from hv.contDiffAt.of_le (by simp)) le_rfl
      exact congrArg (fun d : ℝ [×j]→L[ℝ] ℂ => d (fun _ => 1)) he
    rw [hCast, Complex.norm_real]
    by_cases h : (t,r) ∈ tsupport ψ
    · change ‖iteratedDeriv j (fun s => ψ (s,r) * W (s,r)) t‖ ≤ C * M
      rw [iteratedDeriv_fun_mul
        (hSlice.contDiffAt.of_le (by simp)) ((hW t h).1.of_le (by simp))]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * D * M := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          have hWi : ‖iteratedDeriv (j-i) (fun s => W (s,r)) t‖ ≤ M := by
            rw [Real.norm_eq_abs]
            exact (hW t h).2 (j-i) ((Nat.sub_le _ _).trans hj)
          simp only [norm_mul, Real.norm_natCast]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (hCut r t h i (hi'.trans hj)) (Nat.cast_nonneg _))
            hWi (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hD.le)
        _ = (2 : ℝ)^j * D * M := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
          norm_num
        _ ≤ C * M :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hD.le) hM
    · have hZero : iteratedDeriv j v t = 0 := by
        rw [(hGerm h).iteratedDeriv_eq j]
        simp
      rw [hZero, norm_zero]
      exact mul_nonneg hC.le hM
  simpa only [stationWaveTimeColumn, f, v, mul_assoc] using
    hDecay hf hSupport (mul_nonneg hC.le hM) hDeriv k

end QG.Scalar.Measurements.Stations
