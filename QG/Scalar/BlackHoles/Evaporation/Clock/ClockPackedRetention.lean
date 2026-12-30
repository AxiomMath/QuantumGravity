import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PackedRadialSpectrum
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PackedRadialBins

/-! Retention for the actual finite clock keys, independent of the choice
of basis used to construct the half-threshold spectral space. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Evaporation.ClockPackedRetention

open QG.Scalar.Microscopic TerminalRadialWindow
open private physicalStock packedRadialRead_eq packedRadialCap_eq waveGram_of_stock
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PackedRadialSpectrum

variable {s : IdleLaw.Setting}

/-- The projection associated to the exact keys used in the packed chart. -/
def keySpan (K : PackedRadialKeys s) : Submodule ℂ LineL2 :=
  Submodule.span ℂ (Set.range K.vector)

instance (K : PackedRadialKeys s) : FiniteDimensional ℂ (keySpan K) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range K.vector)

theorem keys_orthonormal (K : PackedRadialKeys s) (hs : 0 < reserve s) :
    Orthonormal ℂ K.vector := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [← waveGram_of_stock s hs _ _ (K.support i), K.unit]

/-- The orthogonal projection is the finite sum actually read by the
resident polygon coefficients. -/
theorem projection_eq (K : PackedRadialKeys s) (hs : 0 < reserve s) (v : LineL2) :
    (keySpan K).starProjection v = ∑ j, waveGram (K.vector j) v • K.vector j := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ <|
      Submodule.subset_span (Set.mem_range_self j)
  · have hOrtho : ∀ i, ⟪K.vector i, v - ∑ j, waveGram (K.vector j) v • K.vector j⟫_ℂ = 0 := by
      intro i
      simp only [inner_sub_right, inner_sum, inner_smul_right, orthonormal_iff_ite.mp
        (keys_orthonormal K hs), mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single i]
      · simp only [ite_true, waveGram_of_stock s hs _ _ (K.support i), sub_self]
      · intro j _ h
        simp [Ne.symm h]
      · simp
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (fun u hu => ?_) (by simp)
      (fun u w _ _ hu hw => by rw [inner_add_left, hu, hw, add_zero])
      (fun a u _ hu => by rw [inner_smul_left, hu, mul_zero]) hu
    obtain ⟨i, rfl⟩ := hu
    exact hOrtho i

/-- Any supplied half-threshold key list for the literal cap pays only the
loss of the original clipped clock analysis. -/
theorem projection_loss (K : PackedRadialKeys s) (hs : 0 < reserve s) (v : LineL2) :
    ‖v - (keySpan K).starProjection v‖ ^ 2 ≤
      2 * (‖v‖ ^ 2 - ‖packedRadialRead s hs v‖ ^ 2) := by
  let window : Set ℝ := Icc (-r s.1 ^ 4) (r s.1 ^ 4)
  have hwindow : MeasurableSet window := measurableSet_Icc
  obtain ⟨ι, b, keep, w, hEigen, hkeep, _, hLoss⟩ := exists_halfThreshold
    (physicalStock s hs) hwindow (show volume window < ∞ from isCompact_Icc.measure_lt_top)
  have hKept (i : ι) (hi : i ∈ keep) : b i ∈ keySpan K := by
    have hEig : packedRadialCap s hs (b i) = (w i : ℂ) • b i := by
      rw [packedRadialCap_eq]
      exact hEigen i
    have hScalar : radialCap s packingTaper (b i) =ᵐ[volume] w i • (b i : Wave) := by
      have hc := (packedRadialCap_ae s hs (b i)).symm
      rw [hEig] at hc
      filter_upwards [hc.trans (Lp.coeFn_smul (w i : ℂ) (b i))] with k hk
      change radialCap s packingTaper (b i) k = (w i : ℂ) • (b i) k at hk
      change radialCap s packingTaper (b i) k = w i • (b i) k
      simpa only [smul_eq_mul, Complex.real_smul] using hk
    obtain ⟨v, hv⟩ := K.full (b i) (Lp.memLp _) (w i) ((hkeep i).mp hi) hScalar
    have he : b i = ∑ j, v j • K.vector j := by
      apply Lp.ext
      filter_upwards [hv, Lp.coeFn_finsetSum Finset.univ (fun j => v j • K.vector j),
        ae_all_iff.mpr (fun j => Lp.coeFn_smul (v j) (K.vector j))] with k h₁ h₂ h₃
      simpa only [h₂, Finset.sum_apply, h₃] using h₁
    rw [he]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ <|
      Submodule.subset_span (Set.mem_range_self j)
  have ht : QG.Witness.truncate b keep v ∈ keySpan K := by
    rw [QG.Witness.truncateApply]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (hKept i hi)
  rw [packedRadialRead_eq]
  have hmin : ‖v - (keySpan K).starProjection v‖ ≤ ‖v - QG.Witness.truncate b keep v‖ := by
    simpa only [dist_eq_norm] using
      (show dist v ((keySpan K).starProjection v) ≤ dist v (QG.Witness.truncate b keep v) by
        rw [Submodule.dist_starProjection_eq_infDist]
        exact Metric.infDist_le_dist_of_mem ht)
  exact (pow_le_pow_left₀ (norm_nonneg _) hmin 2).trans (hLoss v)

/-- On the literal plateau band the key projection error is paid by the
omitted time-window tail of the actual positive-frequency analysis. -/
theorem projection_loss_of_plateau (K : PackedRadialKeys s) (hs : 0 < reserve s)
    (v : LineL2) (hband : ∀ᵐ k ∂volume,
      k ∉ Icc (4 / 5 * reserve s) (6 / 5 * reserve s) → v k = 0) :
    ‖v - (keySpan K).starProjection v‖ ^ 2 ≤
      2 * ∫ t in (Icc (-r s.1 ^ 4) (r s.1 ^ 4))ᶜ, ‖Driven.Bplus v t‖ ^ 2 := by
  have hPlateau : weighted (physicalStock s hs) v =ᵐ[volume] v := by
    filter_upwards [hband] with k hk
    change (scaledPackingTaper s k : ℂ) * v k = v k
    by_cases h : k ∈ Icc (4 / 5 * reserve s) (6 / 5 * reserve s)
    · have hd : k / reserve s ∈ Icc (0.8 : ℝ) 1.2 :=
        ⟨(le_div_iff₀ hs).mpr (by linarith [h.1]), (div_le_iff₀ hs).mpr (by linarith [h.2])⟩
      rw [scaledPackingTaper, packingTaper_window.2.2.1 _ hd, Complex.ofReal_one, one_mul]
    · rw [hk h, mul_zero]
  have he : Driven.Bplus (weighted (physicalStock s hs) v) = Driven.Bplus v := by
    funext t
    unfold Driven.Bplus
    congr 1
    exact integral_congr_ae (hPlateau.mono fun k hk => congrArg (fun w => cis (t * k) * w) hk)
  have hBound := projection_loss K hs v
  rw [packedRadialRead_eq, tail_energy_eq _ _ _ _ hPlateau, he] at hBound
  exact hBound

/-- Enlarge the clock estimate by an arbitrary finite orthogonal
spectator family. Every component uses the same packed projection. -/
theorem projection_loss_with_spectators {ι : Type*} [Fintype ι]
    (K : PackedRadialKeys s) (hs : 0 < reserve s) (v : PiLp 2 (fun _ : ι => LineL2)) :
    let P : PiLp 2 (fun _ : ι => LineL2) :=
      WithLp.toLp 2 (fun j => (keySpan K).starProjection (v j))
    let C : PiLp 2 (fun _ : ι => LineL2) :=
      WithLp.toLp 2 (fun j => packedRadialRead s hs (v j))
    ‖v - P‖ ^ 2 ≤ 2 * (‖v‖ ^ 2 - ‖C‖ ^ 2) := by
  intro P C
  simp only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, P, C]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => projection_loss K hs (v j)

/-- The resident bins recover the whole finite key section, with each
Hilbert spectator coefficient carried unchanged. The half-open endpoint
at the top of the literal packing window is null. -/
theorem bins_recover_keys
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : PackedRadialKeys s) (h : PackedRadialBins.Margin s) (a : Fin K.n → E) :
    ∀ᵐ η ∂volume,
      (∑ j, (PackedRadialBins.interval s j).indicator (fun q => ∑ i, K.vector i q • a i) η) =
        ∑ i, K.vector i η • a i := by
  let F (η : ℝ) := ∑ i, K.vector i η • a i
  have htop : ∀ᵐ η ∂(volume : Measure ℝ), η ≠ 2 * reserve s := by
    rw [ae_iff]
    simpa only [not_ne_iff, ofPred_eq_eq_singleton] using
      (measure_singleton (μ := (volume : Measure ℝ)) (2 * reserve s))
  filter_upwards [htop, ae_all_iff.mpr K.support] with η hη hSupp
  change (∑ j, (PackedRadialBins.interval s j).indicator F η) = F η
  by_cases hBand : η ∈ Ico (reserve s / 2) (2 * reserve s)
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ((PackedRadialBins.union_intervals h).symm ▸ hBand)
    rw [Finset.sum_eq_single j, indicator_of_mem hj]
    · intro k _ hkj
      rw [indicator_of_notMem (fun hk => Set.disjoint_left.mp
        (PackedRadialBins.disjoint_intervals h hkj) hk hj)]
    · simp
  · have hClosed : η ∉ Icc (reserve s / 2) (2 * reserve s) := fun hh =>
      hBand ⟨hh.1, lt_of_le_of_ne hh.2 hη⟩
    have hZero : F η = 0 := by
      unfold F
      exact Finset.sum_eq_zero fun i _ => by rw [hSupp i hClosed, zero_smul]
    rw [hZero]
    exact Finset.sum_eq_zero fun i _ => indicator_of_notMem
      (fun hi => hBand ((PackedRadialBins.union_intervals h) ▸ Set.mem_iUnion.mpr ⟨i, hi⟩)) _

end QG.Scalar.Evaporation.ClockPackedRetention
