import QG.Scalar.BlackHoles.Evaporation.Clock.ClockHilbertPlancherel

/-! The finite clock read on an arbitrary original recoil section.
The spectral taper and the clipped time window have separate costs. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Evaporation.ClockTaperedRetention

open QG.Scalar.Microscopic ClockPackedRetention
open ClockPackedVectorRetention (projected)
open TerminalRadialWindow (weighted)
open private weighted_congr read_norm_sq from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialWindow
open private radialWindow projected_memLp projected_inner integral_parseval transform_inner
  from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedVectorRetention
open private oldLp_integral_sq from QG.Scalar.BlackHoles.Evaporation.Observations.OldAxisPlancherel
open private physicalStock packedRadialRead_eq from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PackedRadialSpectrum
open private countable_clockHilbertBasis from QG.Scalar.BlackHoles.Records.Outgoing.ClockParseval

variable {s : IdleLaw.Setting} {H : Hilbert}

private theorem scalar_loss (K : PackedRadialKeys s) (hs : 0 < reserve s)
    {u : Wave} (hu : MemLp u 2 volume) :
    (∫ k, ‖u k - ∑ j, waveGram (K.vector j) u * K.vector j k‖ ^ 2) ≤
      2 * ((∫ k, ‖u k‖ ^ 2) -
        ∫ t in radialWindow s, ‖Driven.Bplus (fun k => (scaledPackingTaper s k : ℂ) * u k) t‖ ^ 2) := by
  let v : LineL2 := hu.toLp u
  have hv : v =ᵐ[volume] u := hu.coeFn_toLp
  have hc (j : Fin K.n) : waveGram (K.vector j) v = waveGram (K.vector j) u := by
    unfold waveGram
    apply integral_congr_ae
    exact (show v =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] u from
      ae_mono Measure.restrict_le_self hv).mono
      (fun k hk => congrArg (fun w => conj (K.vector j k) * w) hk)
  have hP : (keySpan K).starProjection v =ᵐ[volume]
      fun k => ∑ j, waveGram (K.vector j) u * K.vector j k := by
    rw [projection_eq K hs]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => waveGram (K.vector j) v • K.vector j),
      ae_all_iff.mpr (fun j => Lp.coeFn_smul (waveGram (K.vector j) v) (K.vector j))] with k h₁ h₂
    rw [h₁]
    simp only [Finset.sum_apply, h₂, Pi.smul_apply, smul_eq_mul]
    simp only [hc]
  have hResidual :
      (v - (keySpan K).starProjection v : LineL2) =ᵐ[volume]
        fun k => u k - ∑ j, waveGram (K.vector j) u * K.vector j k := by
    filter_upwards [Lp.coeFn_sub v ((keySpan K).starProjection v), hv, hP] with k h₁ h₂ h₃
    simp only [h₁, Pi.sub_apply, h₂, h₃]
  have hn := oldLp_integral_sq (Lp.memLp (v - (keySpan K).starProjection v))
  rw [Lp.toLp_coeFn] at hn
  rw [← integral_congr_ae (hResidual.mono fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h), hn,
    oldLp_integral_sq hu]
  have hRead := projection_loss K hs v
  rw [packedRadialRead_eq, read_norm_sq] at hRead
  have ht : Driven.Bplus (weighted (physicalStock s hs) v) =
      Driven.Bplus (fun k => (scaledPackingTaper s k : ℂ) * u k) :=
    weighted_congr (physicalStock s hs) hv
  rw [ht] at hRead
  exact hRead

/-- The original packing multiplier acts on the radial coordinate
and leaves every field spectator unchanged. -/
def tapered (s : IdleLaw.Setting) (u : ℝ → H.E) : ℝ → H.E :=
  fun k => scaledPackingTaper s k • u k

private theorem taper_memLp (hs : 0 < reserve s) {u : ℝ → H.E} (hu : MemLp u 2 volume) :
    MemLp (tapered s u) 2 volume := by
  let C := physicalStock s hs
  exact (memLp_top_of_bound C.continuous.aestronglyMeasurable 1
    (ae_of_all _ fun k => by simpa only [Real.norm_eq_abs] using C.bounded k)).smul hu

private theorem taper_integrable (hs : 0 < reserve s) {u : ℝ → H.E}
    (hu : MemLp u 2 volume) : Integrable (tapered s u) := by
  let C := physicalStock s hs
  let P := tsupport C.χ
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict P) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact C.support.measure_lt_top⟩
  have hm : MeasurableSet P := (isClosed_tsupport _).measurableSet
  have hI : IntegrableOn (tapered s u) P := ((taper_memLp hs hu).restrict (s := P)).integrable (by norm_num)
  refine (hI.integrable_indicator hm).congr (ae_of_all _ fun k => ?_)
  by_cases hk : k ∈ P
  · exact indicator_of_mem hk _
  · rw [indicator_of_notMem hk]
    unfold tapered
    change 0 = C.χ k • u k
    rw [image_eq_zero_of_notMem_tsupport hk, zero_smul]

/-- Each uncut Hilbert-valued clock slice pays twice the spectral power
discarded by the original smooth taper and twice the omitted time
energy of that tapered slice. No exact plateau support is needed. -/
theorem read_error (K : PackedRadialKeys s) (hs : 0 < reserve s)
    {u read : ℝ → H.E} (hu : MemLp u 2 volume)
    (hread : read =ᵐ[volume] projected K u) :
    (∫ k, ‖u k - read k‖ ^ 2) ≤ 2 *
      ((∫ k, (1 - scaledPackingTaper s k ^ 2) * ‖u k‖ ^ 2) +
        ∫ t in (radialWindow s)ᶜ, ‖TerminalSpectatorTail.transform (tapered s u) t‖ ^ 2) := by
  let W := TerminalSpectatorTail.transform (tapered s u)
  have hI := taper_integrable hs hu
  have hPl := ClockHilbertPlancherel.transform_plancherel (taper_memLp hs hu) hI
  have hW : MemLp W 2 volume := hPl.1
  obtain ⟨I, B, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H.E)
  let : Countable I := countable_clockHilbertBasis B
  have hLeft := integral_parseval B (hu.sub (projected_memLp K u))
  have hInput := integral_parseval B hu
  have hTime := integral_parseval B (hW.restrict (s := radialWindow s))
  have hCost := (hInput.sub hTime).mul_left 2
  have hNow :
      (∫ k, ‖u k - projected K u k‖ ^ 2) ≤
        2 * ((∫ k, ‖u k‖ ^ 2) - ∫ t in radialWindow s, ‖W t‖ ^ 2) := by
    change (∫ k, ‖(u - projected K u) k‖ ^ 2) ≤ _
    rw [← hLeft.tsum_eq, ← hCost.tsum_eq]
    refine hLeft.summable.tsum_le_tsum (fun i => ?_) hCost.summable
    have hi : MemLp (fun k => ⟪B i, u k⟫_ℂ) 2 volume :=
      hu.continuousLinearMap_comp (innerSL ℂ (B i))
    have ht (t : ℝ) : ⟪B i, W t⟫_ℂ =
        Driven.Bplus (fun k => (scaledPackingTaper s k : ℂ) * ⟪B i, u k⟫_ℂ) t := by
      rw [transform_inner _ hI]
      simp only [tapered, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
      rfl
    simpa only [Pi.sub_apply, inner_sub_right, projected_inner K hu, ht] using scalar_loss K hs hi
  have hDecomp : (∫ k, (1 - scaledPackingTaper s k ^ 2) * ‖u k‖ ^ 2) =
      (∫ k, ‖u k‖ ^ 2) - ∫ k, ‖tapered s u k‖ ^ 2 := by
    rw [← integral_sub (hu.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
      ((taper_memLp hs hu).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))]
    apply integral_congr_ae
    exact ae_of_all _ fun k => by
      change (1 - scaledPackingTaper s k ^ 2) * ‖u k‖ ^ 2 =
        ‖u k‖ ^ 2 - ‖scaledPackingTaper s k • u k‖ ^ 2
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
  have hsplit := integral_add_compl (μ := (volume : Measure ℝ))
    (s := radialWindow s) measurableSet_Icc (hW.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  rw [show (∫ t, ‖W t‖ ^ 2) = ∫ k, ‖tapered s u k‖ ^ 2 from hPl.2] at hsplit
  rw [integral_congr_ae (hread.mono fun k hk => congrArg (fun w => ‖u k - w‖ ^ 2) hk),
    hDecomp, ← hsplit]
  linarith

end QG.Scalar.Evaporation.ClockTaperedRetention
