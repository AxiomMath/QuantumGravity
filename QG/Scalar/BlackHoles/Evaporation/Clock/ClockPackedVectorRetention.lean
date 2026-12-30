import QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedRetention
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockPolygonPlaces
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalSpectatorTail
import QG.Scalar.BlackHoles.Records.Outgoing.ClockParseval

/-! The radial half-threshold estimate on the actual Hilbert spectator
section, with the Bochner clock reads used by the signed polygon. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Evaporation.ClockPackedVectorRetention

open QG.Scalar.Microscopic ClockPackedRetention
open ClockPolygonPlaces (moment inner_moment)
open private integrable_pair from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPolygonPlaces
open private oldLp_integral_sq from QG.Scalar.BlackHoles.Evaporation.Observations.OldAxisPlancherel
open private countable_clockHilbertBasis clockHilbertBasis_hasSum
  from QG.Scalar.BlackHoles.Records.Outgoing.ClockParseval

variable {s : IdleLaw.Setting}

private abbrev radialWindow (s : IdleLaw.Setting) : Set ℝ := Icc (-r s.1 ^ 4) (r s.1 ^ 4)
private abbrev packingPlateau (s : IdleLaw.Setting) : Set ℝ := Icc (4 / 5 * reserve s) (6 / 5 * reserve s)

/-- The literal radial section reconstructed from the finite signed keys. -/
def projected (K : PackedRadialKeys s) {H : Hilbert} (u : ℝ → H.E) (k : ℝ) : H.E :=
  ∑ j, K.vector j k • moment (K.vector j) u

private theorem scalar_loss (K : PackedRadialKeys s) (hs : 0 < reserve s)
    {u : Wave} (hu : MemLp u 2 volume)
    (hband : ∀ᵐ k ∂volume, k ∉ packingPlateau s → u k = 0) :
    (∫ k, ‖u k - ∑ j, waveGram (K.vector j) u * K.vector j k‖ ^ 2) ≤
      2 * ∫ t in (radialWindow s)ᶜ, ‖Driven.Bplus u t‖ ^ 2 := by
  let v : LineL2 := hu.toLp u
  have hv : v =ᵐ[volume] u := hu.coeFn_toLp
  have hvband : ∀ᵐ k ∂volume, k ∉ packingPlateau s → v k = 0 := by
    filter_upwards [hv, hband] with k he hh hk
    rw [he, hh hk]
  have hc (j : Fin K.n) : waveGram (K.vector j) v = waveGram (K.vector j) u := by
    unfold waveGram
    apply integral_congr_ae
    exact (show v =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] u from ae_mono Measure.restrict_le_self hv).mono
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
  have hTime : Driven.Bplus v = Driven.Bplus u := by
    funext t
    unfold Driven.Bplus
    congr 1
    exact integral_congr_ae (hv.mono fun k hk => congrArg (fun w => cis (t * k) * w) hk)
  have hn := oldLp_integral_sq (Lp.memLp (v - (keySpan K).starProjection v))
  rw [Lp.toLp_coeFn] at hn
  rw [← integral_congr_ae (hResidual.mono fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h), hn,
    ← hTime]
  exact projection_loss_of_plateau K hs v hvband

variable {H : Hilbert}

private theorem transform_inner (u : ℝ → H.E) (hu : Integrable u) (z : H.E) (t : ℝ) :
    ⟪z, TerminalSpectatorTail.transform u t⟫_ℂ = Driven.Bplus (fun k => ⟪z, u k⟫_ℂ) t := by
  let C : H.E →L[ℂ] ℂ := innerSL ℂ z
  have hc : Continuous (fun k : ℝ => cis (t * k)) := by unfold cis; fun_prop
  have hI : Integrable (fun k => cis (t * k) • u k) volume :=
    hu.bdd_smul 1 hc.aestronglyMeasurable (ae_of_all _ fun k => by rw [cis, Complex.norm_exp_I_mul_ofReal])
  unfold TerminalSpectatorTail.transform Driven.Bplus
  change C ((Real.sqrt (2 * Real.pi))⁻¹ • (∫ k, cis (t * k) • u k)) = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, ← C.integral_comp_comm hI]
  simp only [C, innerSL_apply_apply, inner_smul_right, smul_eq_mul, div_eq_inv_mul]
  exact congrArg (fun a : ℂ => a * ∫ k, cis (t * k) * ⟪z, u k⟫_ℂ)
    (map_inv₀ Complex.ofRealHom _)

private theorem projected_inner (K : PackedRadialKeys s) {u : ℝ → H.E}
    (hu : MemLp u 2 volume) (z : H.E) (k : ℝ) :
    ⟪z, projected K u k⟫_ℂ = ∑ j, waveGram (K.vector j) (fun q => ⟪z, u q⟫_ℂ) * K.vector j k := by
  unfold projected
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, inner_moment _ _ _ (integrable_pair (Lp.memLp (K.vector j)) hu), mul_comm]

private theorem projected_memLp (K : PackedRadialKeys s) (u : ℝ → H.E) :
    MemLp (projected K u) 2 volume := by
  apply memLp_finsetSum Finset.univ
  intro j _
  exact (Lp.memLp (K.vector j)).continuousLinearMap_comp
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (moment (K.vector j) u))

private theorem integral_parseval {I : Type*} [Countable I] (B : HilbertBasis I ℂ H.E)
    {μ : Measure ℝ} {f : ℝ → H.E} (hf : MemLp f 2 μ) :
    HasSum (fun i => ∫ k, ‖⟪B i, f k⟫_ℂ‖ ^ 2 ∂μ) (∫ k, ‖f k‖ ^ 2 ∂μ) := by
  have hsum (k : ℝ) : HasSum (fun i => ‖⟪B i, f k⟫_ℂ‖ ^ 2) (‖f k‖ ^ 2) :=
    clockHilbertBasis_hasSum B (f k)
  have hfi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  refine hasSum_integral_of_dominated_convergence (fun i k => ‖⟪B i, f k⟫_ℂ‖ ^ 2)
    (fun i => ((hf.continuousLinearMap_comp (innerSL ℂ (B i))).aestronglyMeasurable.norm).pow 2)
    ?_ (ae_of_all _ fun k => (hsum k).summable) ?_ (ae_of_all _ hsum)
  · intro i
    exact ae_of_all _ (fun _ => Real.norm_of_nonneg (sq_nonneg _) |>.le)
  · exact hfi.congr (ae_of_all _ fun k => (hsum k).tsum_eq.symm)

/-- On the plateau the unprojected spectator section is compared with its
literal key synthesis. It pays twice the whole Hilbert-valued missed
time energy, with no factor for the number of keys or spectators. -/
theorem vector_loss
    (K : PackedRadialKeys s) (hs : 0 < reserve s)
    {u : ℝ → H.E} (hu : MemLp u 2 volume) (hI : Integrable u)
    (hband : ∀ᵐ k ∂volume, k ∉ packingPlateau s → u k = 0)
    (hTime : MemLp (TerminalSpectatorTail.transform u) 2 (volume.restrict (radialWindow s)ᶜ)) :
    (∫ k, ‖u k - projected K u k‖ ^ 2) ≤
      2 * ∫ t in (radialWindow s)ᶜ, ‖TerminalSpectatorTail.transform u t‖ ^ 2 := by
  obtain ⟨I, B, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H.E)
  let : Countable I := countable_clockHilbertBasis B
  have hres : MemLp (u - projected K u) 2 volume := hu.sub (projected_memLp K u)
  have hL := integral_parseval B hres
  have hR := (integral_parseval B hTime).mul_left 2
  change (∫ k, ‖(u - projected K u) k‖ ^ 2) ≤ _
  rw [← hL.tsum_eq, ← hR.tsum_eq]
  refine hL.summable.tsum_le_tsum ?_ hR.summable
  intro i
  have hi : MemLp (fun k => ⟪B i, u k⟫_ℂ) 2 volume :=
    hu.continuousLinearMap_comp (innerSL ℂ (B i))
  have hbi : ∀ᵐ k ∂volume, k ∉ packingPlateau s → ⟪B i, u k⟫_ℂ = 0 := by
    filter_upwards [hband] with k hk h
    rw [hk h, inner_zero_right]
  simpa only [Pi.sub_apply, inner_sub_right, projected_inner K hu,
    transform_inner u hI] using scalar_loss K hs hi hbi

end QG.Scalar.Evaporation.ClockPackedVectorRetention
