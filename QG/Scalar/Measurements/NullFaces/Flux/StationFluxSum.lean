import QG.Scalar.Measurements.NullFaces.Flux.StationFluxRadialBound
import QG.Scalar.BlackHoles.Barriers.Apertures.Modes
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Absolute integration of the mode pairing through the punctured vertex. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Bondi polarGauge tangentBlock)
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private stationFlux_radial_modes_bound from QG.Scalar.Measurements.NullFaces.Flux.StationFluxRadialBound

set_option autoImplicit false
set_option maxHeartbeats 1200000

local instance stationFluxSumSpeciesCountable : Countable Species :=
  Function.Injective.countable (f := fun s : Species =>
    match s with | .scalar => (0 : ℕ) | .odd => 1 | .polar => 2)
    (fun {s t} h => by cases s <;> cases t <;> simp_all)

local instance stationFluxSumCountable : Countable ModeIndex :=
  Countable.of_equiv _ QG.Scalar.Barriers.modeEquiv

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {b τ : ℝ} {χ : Test} {θ : Param}

/-- The unnormalized angular density on a cut, integrated in solid angle. -/
def stationFluxSolid (D : QG.Canonical.Null.Diamond e b z) (u v : Source) (r : ℝ) : ℝ :=
  let ψu (s : ℝ) (n : Space3) := u.2 (radialMap D.q (0,s) n)
  let ψv (s : ℝ) (n : Space3) := v.2 (radialMap D.q (0,s) n)
  let Tu (s : ℝ) := tangentBlock D u.1 (0,s)
  let Tv (s : ℝ) := tangentBlock D v.1 (0,s)
  ∫ n : Angle,
    r^2 * (ψu r n.val * deriv (fun s => ψv s n.val) r -
      deriv (fun s => ψu s n.val) r * ψv r n.val) +
    (dot3 (Tu r n.val) (deriv (fun s => Tv s n.val) r) -
      dot3 (deriv (fun s => Tu s n.val) r) (Tv r n.val)) / (2 * c.gamma * r^2) ∂solid

private theorem stationFlux_cutoff_tendsto {B : ℝ} (hB : 0 < B) {Q : ℝ → ℝ}
    (hQ : IntegrableOn Q (Ioc 0 B)) :
    Tendsto (fun s => ∫ t in s..B, Q t) (𝓝[>] 0) (𝓝 (∫ t in Ioc 0 B, Q t)) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 B)
  have hIdentity : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    nhdsWithin_le_nhds
  have hCover : AECover μ (𝓝[>] (0 : ℝ)) (fun s => Ioc s B) :=
    aecover_Ioc_of_Ioc hIdentity tendsto_const_nhds
  apply (hCover.integral_tendsto_of_countably_generated hQ).congr'
  have hNear : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc 0 B := by
    filter_upwards [self_mem_nhdsWithin, show (Iio B : Set ℝ) ∈ 𝓝[>] (0 : ℝ) from
      nhdsWithin_le_nhds (Iio_mem_nhds hB)] with s hs hsB
    exact ⟨hs,hsB.le⟩
  filter_upwards [hNear] with s hs
  have hSub : Ioc s B ⊆ Ioc 0 B := fun _ ht => ⟨hs.1.trans ht.1,ht.2⟩
  dsimp only [μ]
  rw [intervalIntegral.integral_of_le hs.2, Measure.restrict_restrict_of_subset hSub]

private theorem stationFlux_norm_skew_le (a b da db : ℝ) :
    ‖a * db - da * b‖ ≤ a^2 + db^2 + (da^2 + b^2) := by
  have hPair (p q : ℝ) : |p*q| ≤ p^2 + q^2 := by
    rw [abs_mul]
    have h := sq_nonneg (|p| - |q|)
    have hp := sq_abs p
    have hq := sq_abs q
    nlinarith only [h,hp,hq,sq_nonneg p,sq_nonneg q]
  exact (norm_sub_le _ _).trans (add_le_add (hPair a db) (hPair da b))

private theorem stationFlux_summable_of_finite_abs_bound {J : Type} [Countable J] {B : ℝ}
    (hB : 0 < B) {F : J → ℝ → ℝ} {Q : ℝ → ℝ} (C : ℝ)
    (hMeas : ∀ j, AEStronglyMeasurable (F j) (volume.restrict (Ioc 0 B)))
    (hBound : ∀ S : Finset J, ∀ t ∈ Ioc 0 B, ∑ j ∈ S, ‖F j t‖ ≤ C)
    (hPair : ∀ t ∈ Ioc 0 B, HasSum (fun j => F j t) (Q t)) :
    (∀ j, IntegrableOn (F j) (Ioc 0 B)) ∧
      Summable (fun j => ∫ t in Ioc 0 B, ‖F j t‖) ∧
      HasSum (fun j => ∫ t in Ioc 0 B, F j t) (∫ t in Ioc 0 B, Q t) ∧
      Tendsto (fun s => ∫ t in s..B, Q t) (𝓝[>] 0) (𝓝 (∫ t in Ioc 0 B, Q t)) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 B)
  let : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hAE : ∀ᵐ t ∂μ, t ∈ Ioc 0 B := ae_restrict_mem measurableSet_Ioc
  have hInt (j : J) : Integrable (F j) μ :=
    Integrable.of_bound (hMeas j) C (hAE.mono fun t ht => by simpa using hBound {j} t ht)
  have hAbs : Summable (fun j => ∫ t, ‖F j t‖ ∂μ) := by
    refine summable_of_sum_le (c := ∫ _ : ℝ, C ∂μ)
      (fun j => integral_nonneg fun t => norm_nonneg _) fun S => ?_
    rw [← integral_finsetSum S (fun j _ => (hInt j).norm)]
    exact integral_mono_ae (integrable_finsetSum S (fun j _ => (hInt j).norm)) (integrable_const _)
      (hAE.mono fun t ht => hBound S t ht)
  have hAEeq : (fun t => ∑' j, F j t) =ᵐ[μ] Q :=
    hAE.mono fun t ht => (hPair t ht).tsum_eq
  have hQmeas : AEStronglyMeasurable Q μ := by
    refine aestronglyMeasurable_of_tendsto_ae (f := fun S : Finset J => fun t => ∑ j ∈ S, F j t)
      atTop (fun S => (integrable_finsetSum S fun j _ => hInt j).aestronglyMeasurable) ?_
    exact hAE.mono hPair
  have hQ : Integrable Q μ := Integrable.of_bound hQmeas C (hAE.mono fun t ht => by
    have hSum := (hPair t ht).norm
    apply le_of_tendsto hSum
    exact Eventually.of_forall fun S => (norm_sum_le _ _).trans (hBound S t ht))
  refine ⟨hInt,hAbs,?_,stationFlux_cutoff_tendsto hB hQ⟩
  rw [← integral_congr_ae hAEeq]
  exact hasSum_integral_of_summable_integral_norm hInt hAbs

/-- The actual skew mode integrals are absolutely summable. The angular
sum integrated over punctured cones converges to that same signed sum. -/
theorem SeedDiamondRawInputs.signedGreen_stationFluxMode_integral_hasSum
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source},
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ {ξ η : Four → Four},
        let u := movePoints D.g D.field (Au-Ru) ξ
        let v := movePoints D.g D.field (Av-Rv) η
        polarGauge D.q D.patch ξ u → polarGauge D.q D.patch η v →
        Bondi D u.1 → Bondi D v.1 →
        let F (j : ModeIndex) (r : ℝ) :=
          stationFluxMode D u j r * deriv (stationFluxMode D v j) r -
          deriv (stationFluxMode D u j) r * stationFluxMode D v j r
        (∀ j, IntegrableOn (F j) (Ioc 0 D.rim)) ∧
          Summable (fun j => ∫ r in Ioc 0 D.rim, |F j r|) ∧
          HasSum (fun j => ∫ r in Ioc 0 D.rim, F j r)
            (∫ r in Ioc 0 D.rim, stationFluxSolid D u v r) ∧
          Tendsto (fun s => ∫ r in s..D.rim, stationFluxSolid D u v r)
            (𝓝[>] 0) (𝓝 (∑' j, ∫ r in Ioc 0 D.rim, F j r)) := by
  intro D Ju Ru Au Jv Rv Av hRu hAu hRv hAv ξ η u v hGaugeU hGaugeV hBondiU hBondiV F
  obtain ⟨hu,C,_,hC⟩ := stationFlux_radial_modes_bound P hχ hz hRu hAu hGaugeU hBondiU
  obtain ⟨hv,K,_,hK⟩ := stationFlux_radial_modes_bound P hχ hz hRv hAv hGaugeV hBondiV
  let μ := (volume : Measure ℝ).restrict (Ioc 0 D.rim)
  have hMeas (j : ModeIndex) : AEStronglyMeasurable (F j) μ :=
    ((hu j).aestronglyMeasurable measurableSet_Ioc |>.mul
      (measurable_deriv (stationFluxMode D v j)).aestronglyMeasurable).sub
      ((measurable_deriv (stationFluxMode D u j)).aestronglyMeasurable.mul
        ((hv j).aestronglyMeasurable measurableSet_Ioc))
  have hBound (S : Finset ModeIndex) (r : ℝ) (hr : r ∈ Ioc 0 D.rim) :
      ∑ j ∈ S, ‖F j r‖ ≤ 2*C + 2*K := by
    refine (Finset.sum_le_sum fun j _ => stationFlux_norm_skew_le
      (stationFluxMode D u j r) (stationFluxMode D v j r)
      (deriv (stationFluxMode D u j) r) (deriv (stationFluxMode D v j) r)).trans ?_
    simp only [Finset.sum_add_distrib]
    linarith only [(hC S r hr).1,(hC S r hr).2,(hK S r hr).1,(hK S r hr).2]
  have hPair (r : ℝ) (hr : r ∈ Ioc 0 D.rim) : HasSum (fun j => F j r) (stationFluxSolid D u v r) :=
    P.signedGreen_stationFluxMode_hasSum hχ hz hRu hAu hRv hAv hGaugeU hGaugeV hBondiU hBondiV r hr
  obtain ⟨hInt,hAbs,hSum,hLimit⟩ := stationFlux_summable_of_finite_abs_bound
    (B := D.rim) (F := F) (Q := stationFluxSolid D u v) P.rim_pos (2*C + 2*K) hMeas hBound hPair
  rw [hSum.tsum_eq]
  exact ⟨hInt,by simpa only [Real.norm_eq_abs] using hAbs,hSum,hLimit⟩

end QG.Scalar.Laboratory
