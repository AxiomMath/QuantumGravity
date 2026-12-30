import QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedVectorRetention

/-! Plancherel for the original radial Fourier transform with the
full clock spectator Hilbert space. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Scalar.Microscopic (PackedRadialKeys)
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Evaporation.ClockHilbertPlancherel

open private transform_inner radialWindow packingPlateau from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedVectorRetention
open private positive_plancherel from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialWindow
open private countable_clockHilbertBasis clockHilbertBasis_hasSum
  from QG.Scalar.BlackHoles.Records.Outgoing.ClockParseval

variable {H : Hilbert}

private theorem lintegral_parseval {I : Type*} [Countable I] (B : HilbertBasis I ℂ H.E)
    {f : ℝ → H.E} (hf : AEStronglyMeasurable f volume) :
    (∫⁻ k, ENNReal.ofReal (‖f k‖ ^ 2)) =
      ∑' i, ∫⁻ k, ENNReal.ofReal (‖⟪B i, f k⟫_ℂ‖ ^ 2) := by
  calc
    _ = ∫⁻ k, ∑' i, ENNReal.ofReal (‖⟪B i, f k⟫_ℂ‖ ^ 2) := by
      apply lintegral_congr
      intro k
      have h : HasSum (fun i => ‖⟪B i, f k⟫_ℂ‖ ^ 2) (‖f k‖ ^ 2) :=
        clockHilbertBasis_hasSum B (f k)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable, h.tsum_eq]
    _ = _ := by
      apply lintegral_tsum
      intro i
      have hi : AEStronglyMeasurable (fun k => ⟪B i, f k⟫_ℂ) volume :=
        (innerSL ℂ (B i)).continuous.comp_aestronglyMeasurable hf
      exact (hi.norm.pow 2).aemeasurable.ennreal_ofReal

/-- Positive-frequency Fourier analysis preserves the original radial
Lebesgue energy without any finite-dimensional spectator restriction. -/
theorem transform_plancherel {u : ℝ → H.E} (hu : MemLp u 2 volume) (hI : Integrable u) :
    MemLp (TerminalSpectatorTail.transform u) 2 volume ∧
      (∫ t, ‖TerminalSpectatorTail.transform u t‖ ^ 2) = ∫ k, ‖u k‖ ^ 2 := by
  let T := TerminalSpectatorTail.transform u
  have hT : AEStronglyMeasurable T volume :=
    (TerminalSpectatorTail.transform_continuous hI).aestronglyMeasurable
  obtain ⟨I, B, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H.E)
  let : Countable I := countable_clockHilbertBasis B
  have hL : (∫⁻ t, ENNReal.ofReal (‖T t‖ ^ 2)) = ∫⁻ k, ENNReal.ofReal (‖u k‖ ^ 2) := by
    rw [lintegral_parseval B hT, lintegral_parseval B hu.aestronglyMeasurable]
    apply tsum_congr
    intro i
    let f (k : ℝ) := ⟪B i, u k⟫_ℂ
    have hf : MemLp f 2 volume := hu.continuousLinearMap_comp (innerSL ℂ (B i))
    have hfi : Integrable f volume := (innerSL ℂ (B i)).integrable_comp hI
    have hFS : Integrable (fun k => ‖f k‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    have hF := positive_plancherel hfi hf
    simp_rw [show ∀ t, ⟪B i, T t⟫_ℂ = Driven.Bplus f t from transform_inner u hI (B i)]
    rw [← ofReal_integral_eq_lintegral_ofReal hF.1 (Eventually.of_forall fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hFS (Eventually.of_forall fun _ => sq_nonneg _), hF.2]
  have huS : Integrable (fun k => ‖u k‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hTS : Integrable (fun t => ‖T t‖ ^ 2) volume := by
    refine ⟨hT.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _), hL]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mp huS.hasFiniteIntegral
  refine ⟨(memLp_two_iff_integrable_sq_norm hT).mpr hTS, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      hTS.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _) huS.aestronglyMeasurable, hL]

open ClockPackedVectorRetention (projected vector_loss)

variable {s : BH.IdleLaw.Setting}

private theorem integrable_of_plateau {u : ℝ → H.E} (hu : MemLp u 2 volume)
    (hband : ∀ᵐ k ∂volume, k ∉ packingPlateau s → u k = 0) : Integrable u := by
  let P := packingPlateau s
  have hPc : IsCompact P := isCompact_Icc
  have hPm := hPc.measurableSet
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict P) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hPc.measure_lt_top⟩
  have hi : IntegrableOn u P := (hu.restrict (s := P)).integrable (by norm_num)
  refine ((integrable_indicator_iff hPm).mpr hi).congr ?_
  filter_upwards [hband] with k hk
  by_cases h : k ∈ P
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h, hk h]

/-- An actual radial read equal almost everywhere to the packed synthesis
pays twice the omitted Fourier-time energy. Square integrability and
support on the finite packing plateau supply both transform hypotheses. -/
theorem read_error (K : PackedRadialKeys s) (hs : 0 < IdleLaw.reserve s)
    {u read : ℝ → H.E} (hu : MemLp u 2 volume)
    (hband : ∀ᵐ k ∂volume, k ∉ packingPlateau s → u k = 0)
    (hread : read =ᵐ[volume] projected K u) :
    (∫ k, ‖u k - read k‖ ^ 2) ≤
      2 * ∫ t in (radialWindow s)ᶜ, ‖TerminalSpectatorTail.transform u t‖ ^ 2 := by
  have hi := integrable_of_plateau hu hband
  have htime := (transform_plancherel hu hi).1.restrict (s := (radialWindow s)ᶜ)
  have he :
      (fun k => ‖u k - read k‖ ^ 2) =ᵐ[volume] fun k => ‖u k - projected K u k‖ ^ 2 :=
    hread.mono fun k hk => congrArg (fun w => ‖u k - w‖ ^ 2) hk
  rw [integral_congr_ae he]
  exact vector_loss K hs hu hi hband htime

end QG.Scalar.Evaporation.ClockHilbertPlancherel
