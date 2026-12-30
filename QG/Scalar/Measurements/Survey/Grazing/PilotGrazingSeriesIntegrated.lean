import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesPath
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecificLimits.Basic

/-! The actual grazing series defect and its physical-volume L² bound. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open private grazingSchwartz_smooth from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSchwartz
open private faceFlatComplexFourier_apply from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality
open private fourierFactor from QG.Boson.Labels.Fourier

set_option autoImplicit false
set_option maxHeartbeats 1400000

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission MvPolynomial Set MeasureTheory Filter
open scoped Classical ContDiff Matrix InnerProductSpace SchwartzMap Topology ENNReal
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Phase" => Space3 × Space3
local notation "Poly" => MvPolynomial (Fin 3) ℂ
local notation "coeff " m:arg p:arg => AddMonoidAlgebra.coeff p m

def pilotGrazingSeriesDefect {τ : Type} [Fintype τ] [DecidableEq τ]
    (l : ℝ) (y p : ℝ → Space3) (Z : ℝ → Mat) (q : ℝ → ℕ → τ → Poly) (k : ℕ)
    (F : Phase → ℂ) (G : τ → τ → Phase → ℂ) (g : ℕ → τ → 𝓢(Space3, ℂ))
    (t : ℝ) (a : τ) (z : Space3) : ℂ :=
  let X := l • (z-y t)
  let phase := ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p t) (z-y t)
  let op := phase * ∑ i ∈ Finset.range (k+1), ((l⁻¹:ℝ):ℂ)^i *
    pilotGrazingEnvelopeAction l F G (g i) a X
  Complex.I * deriv (fun s => pilotGrazingSeries l (y s) (p s) (Z s) (q s) k a z) t - op

private theorem grazingIntegrated_carrier_continuous (ξ y : Space3) :
    Continuous (fun z : Space3 => grazingCarrierPhase ξ (z-y)) := by
  unfold grazingCarrierPhase
  fun_prop

private theorem grazingIntegrated_series_continuous {τ : Type} (l : ℝ) (y p : Space3)
    (Z : Mat) (q : ℕ → τ → Poly) (k : ℕ) (a : τ) :
    Continuous (pilotGrazingSeries l y p Z q k a) := by
  unfold pilotGrazingSeries
  apply continuous_finsetSum _ fun i _ => ?_
  have hEval : Continuous (fun X : Space3 => pilotGrazingEval Z (q i a) (fun j => X j)) :=
    (grazingSchwartz_smooth Z (q i a)).continuous
  have hScale : Continuous (fun z : Space3 => l • (z-y)) := by fun_prop
  have hPhase := grazingIntegrated_carrier_continuous (l^2 • p) y
  unfold pilotGrazingWave
  exact continuous_const.mul ((continuous_const.mul hPhase).mul (hEval.comp hScale))

private theorem grazingIntegrated_measurable_deriv {W : ℝ → Space3 → ℂ}
    (hW : ∀ s, Continuous (W s)) (t : ℝ)
    (hD : ∀ z, DifferentiableAt ℝ (fun s => W s z) t) :
    Measurable (fun z => deriv (fun s => W s z) t) := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hStep : Tendsto δ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show 0 < δ n by dsimp [δ]; positivity⟩
  refine measurable_of_tendsto_metrizable
    (f := fun n z => (δ n)⁻¹ • (W (t + δ n) z - W t z)) ?_ (tendsto_pi_nhds.mpr ?_)
  · intro n
    exact (((hW _).sub (hW t)).const_smul ((δ n)⁻¹ : ℝ)).measurable
  · intro z
    exact (hD z).hasDerivAt.tendsto_slope_zero_right.comp hStep

private theorem grazingIntegrated_temperate {l c : ℝ} (hl : 1 ≤ l) {k d : ℕ}
    {m : ℕ → ℕ} {T : ℕ → ℝ} (hT : ∀ i, 0 ≤ T i) (F : Phase → ℂ)
    (hF : PilotGrazingSymbolBounds l c k d m T F) : F.HasTemperateGrowth := by
  refine ⟨hF.1, fun n => ⟨d+k+1, l^(m n) * T n, fun r => ?_⟩⟩
  rcases le_total ‖r.2‖ c with h | h
  · refine (hF.2.1 n r h).trans ?_
    have hScale : 1 ≤ l^(m n) := one_le_pow₀ hl
    have hWeight : 1 ≤ (1+‖r‖)^(d+k+1) :=
      one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    calc
      T n = 1 * T n * 1 := by simp
      _ ≤ l^(m n) * T n * (1+‖r‖)^(d+k+1) := by
        have hTn := hT n
        gcongr
  · exact hF.2.2 n r h

private theorem grazingIntegrated_scaled_slice (l : ℝ) (d : ℕ) (F : Phase → ℂ)
    (hF : F.HasTemperateGrowth) (X : Space3) :
    (fun z : Space3 => pilotGrazingScaledSymbol l d F (X,z)).HasTemperateGrowth := by
  have hSlice : (fun z : Space3 => (X,z)).HasTemperateGrowth := by
    have h := (Function.HasTemperateGrowth.const (X,(0 : Space3))).add
      (ContinuousLinearMap.inr ℝ Space3 Space3).hasTemperateGrowth
    change (fun z : Space3 => (X, (0 : Space3)) + ContinuousLinearMap.inr ℝ Space3 Space3 z).HasTemperateGrowth at h
    simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using h
  have hScale : (fun z : Space3 => l⁻¹ • (X,z)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const l⁻¹).smul hSlice
  exact (Function.HasTemperateGrowth.const (l^d)).smul (hF.comp hScale)

private theorem grazingIntegrated_fourier_measurable (R : Phase → ℂ) (hR : Continuous R)
    (hGrowth : ∀ X, (fun z : Space3 => R (X,z)).HasTemperateGrowth)
    (g : 𝓢(Space3, ℂ)) : Measurable (fun X : Space3 =>
      faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ (fun z => R (X,z))
        (faceFlatComplexFourier g)) (-X)) := by
  let kernel (s : Phase) : ℂ :=
    Complex.exp (-Complex.I * ⟪-s.1,s.2⟫_ℝ) * (R s * faceFlatComplexFourier g s.2)
  have hg : Continuous (fun z : Space3 => faceFlatComplexFourier g z) :=
    (faceFlatComplexFourier g).continuous
  have hKernel : Continuous kernel := by
    dsimp only [kernel]
    fun_prop
  have hRep (X : Space3) :
      faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ (fun z => R (X,z))
        (faceFlatComplexFourier g)) (-X) = (fourierFactor : ℂ) * ∫ z, kernel (X,z) := by
    rw [faceFlatComplexFourier_apply]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun z => by
      simp only [kernel, SchwartzMap.smulLeftCLM_apply_apply (hGrowth X), smul_eq_mul])
  simp_rw [hRep]
  exact measurable_const.mul hKernel.measurable.stronglyMeasurable.integral_prod_right'.measurable

private theorem grazingIntegrated_action_measurable {τ : Type} [Fintype τ] [DecidableEq τ]
    (l : ℝ) (F : Phase → ℂ) (G : τ → τ → Phase → ℂ)
    (hF : F.HasTemperateGrowth) (hG : ∀ a d, (G a d).HasTemperateGrowth)
    (g : τ → 𝓢(Space3, ℂ)) (a : τ) :
    Measurable (pilotGrazingEnvelopeAction l F G g a) := by
  unfold pilotGrazingEnvelopeAction
  apply Finset.measurable_sum _ fun d _ => ?_
  let P : Phase → ℂ := if a = d then F else 0
  have hP : P.HasTemperateGrowth := by
    by_cases had : a = d
    · simpa only [P, ite_eq_left had] using hF
    · rw [show P = (fun _ : Phase => (0 : ℂ)) from ite_eq_right had]
      exact Function.HasTemperateGrowth.zero
  let R (s : Phase) := pilotGrazingScaledSymbol l 2 P s + pilotGrazingScaledSymbol l 0 (G a d) s
  have hR : Continuous R := by
    have hPcont := hP.1.continuous
    have hGcont := (hG a d).1.continuous
    unfold R pilotGrazingScaledSymbol
    fun_prop
  exact grazingIntegrated_fourier_measurable R hR (fun X =>
    (grazingIntegrated_scaled_slice l 2 P hP X).add
      (grazingIntegrated_scaled_slice l 0 (G a d) (hG a d) X)) (g d)

theorem pilotGrazingSeries_integrated (τ : Type) [Fintype τ] [DecidableEq τ] :
    ∃ C ≥ (1:ℝ), ∀ {l c B : ℝ} {k : ℕ} {m : ℕ → ℕ} {T : ℕ → ℝ},
    1 ≤ l → 0 < c → (∀ i, 0 ≤ T i) → 0 ≤ B →
    ∀ (y p : ℝ → Space3) (Z : ℝ → Mat) (q : ℝ → ℕ → τ → Poly)
      (F : Phase → ℂ) (G : τ → τ → Phase → ℂ) (g : ℕ → τ → 𝓢(Space3, ℂ))
      (t : ℝ) (a : τ),
    PilotGrazingSymbolBounds l c k 2 m T F →
    (∀ a d, PilotGrazingSymbolBounds l c k 0 m T (G a d)) →
    let f := pilotGrazingSeriesDefect l y p Z q k F G g t a
    (∀ z, DifferentiableAt ℝ (fun s => pilotGrazingSeries l (y s) (p s) (Z s) (q s) k a z) t ∧
      (1+‖l • (z-y t)‖)^3 * ‖f z‖ ≤ (l * Real.sqrt l) * B) →
    ∃ h : MemLp f 2 volume, ‖h.toLp f‖ ≤ C*B := by
  obtain ⟨C, hC, bound⟩ := pilotGrazingSeries_L2
  refine ⟨C, hC, ?_⟩
  intro l c B k m T hl hc hT hB y p Z q F G g t a hF hG f hResidual
  let W (s : ℝ) := pilotGrazingSeries l (y s) (p s) (Z s) (q s) k a
  have hDeriv := grazingIntegrated_measurable_deriv (W := W)
    (fun s => grazingIntegrated_series_continuous l (y s) (p s) (Z s) (q s) k a)
    t (fun z => (hResidual z).1)
  have hFgrowth := grazingIntegrated_temperate hl hT F hF
  have hGgrowth (a d : τ) := grazingIntegrated_temperate hl hT (G a d) (hG a d)
  have hX : Measurable (fun z : Space3 => l • (z-y t)) := by fun_prop
  have hAction (i : ℕ) :
      Measurable (fun z : Space3 => pilotGrazingEnvelopeAction l F G (g i) a (l • (z-y t))) :=
    (grazingIntegrated_action_measurable l F G hFgrowth hGgrowth (g i) a).comp hX
  have hSum : Measurable (fun z : Space3 => ∑ i ∈ Finset.range (k+1), ((l⁻¹:ℝ):ℂ)^i *
      pilotGrazingEnvelopeAction l F G (g i) a (l • (z-y t))) :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (hAction i)
  have hPhase : Measurable (fun z : Space3 => ((l * Real.sqrt l : ℝ) : ℂ) *
      grazingCarrierPhase (l^2 • p t) (z-y t)) :=
    measurable_const.mul (grazingIntegrated_carrier_continuous (l^2 • p t) (y t)).measurable
  have hf : Measurable f := (measurable_const.mul hDeriv).sub (hPhase.mul hSum)
  exact bound (zero_lt_one.trans_le hl) hB (y t) f hf.aestronglyMeasurable (fun z => (hResidual z).2)

end QG.Scalar.Measurements.Stations
