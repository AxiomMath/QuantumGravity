import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentumJet
import QG.Scalar.Fields.Flight.Columns.FlightFrameSpectralIntegral

/-! `sp:III:frame-composition` for a compactly localized momentum multiplier. The input is
arbitrary L². All spatial dependence in this estimate enters through one weighted L¹ moment
of its Fourier coefficient. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

def flightFrameCompositionError (a : Space3 → ℂ) (N : ℕ) (s : ℝ) (k q : Space3) : ℂ :=
  a (s • k) - ∑ j ∈ Finset.range (N+1), ∑ v : Fin j → Axis,
    (s:ℂ)^j * (flightFrameMomentumJet a j v (s • (k-q)) * ∏ r, ((q (v r) : ℂ) * Complex.I))

theorem flight_frame_composition_error {a : Space3 → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (N : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {s : ℝ}, 0 ≤ s → ∀ {d u : Space3 → ℂ}, Measurable d →
    Measurable u → MemLp u 2 volume →
    let h := fun q : Space3 => (1+‖q‖)^(N+1) * ‖d q‖
    let K := fun k q => flightFrameCompositionError a N s k q * d q * u (k-q)
    let R := fun k => (radialAngularFactor:ℂ) * ∫ q, K k q
    Integrable h → MemLp R 2 volume ∧
      lpNorm R 2 volume ≤ C * lpNorm h 1 volume * lpNorm u 2 volume * s^(N+1) := by
  obtain ⟨B,hB,hTaylor⟩ := flight_frame_momentum_taylor ha hc N
  have hB₀ := zero_le_one.trans hB
  refine ⟨‖radialAngularFactor‖ * B,by positivity,?_⟩
  intro s hs d u hd hu hu₂ h K R hi
  have hh : Measurable h := ((measurable_const.add measurable_norm).pow_const _).mul hd.norm
  have hE : Continuous (fun x : Space3 × Space3 => flightFrameCompositionError a N s x.1 x.2) := by
    unfold flightFrameCompositionError
    refine Continuous.sub ?_ ?_
    · exact ha.continuous.comp (show Continuous (fun x : Space3 × Space3 => s • x.1) by fun_prop)
    refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun v _ => ?_
    have hJet := (flight_frame_momentum_jet ha hc j v).1.continuous
    refine Continuous.mul continuous_const (Continuous.mul ?_ ?_)
    · exact hJet.comp (show Continuous (fun x : Space3 × Space3 => s • (x.1-x.2)) by fun_prop)
    exact continuous_finsetProd _ fun r _ => by fun_prop
  have hK : Measurable (fun x : Space3 × Space3 => K x.1 x.2) :=
    (hE.measurable.mul (hd.comp measurable_snd)).mul (hu.comp (measurable_fst.sub measurable_snd))
  have he (k q : Space3) : ‖flightFrameCompositionError a N s k q‖ ≤
      B*s^(N+1) * (1+‖q‖)^(N+1) := by
    have hT := hTaylor (s • (k-q)) q s hs
    rw [← smul_add,sub_add_cancel,mul_pow,← mul_assoc] at hT
    exact hT.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg q)
      (le_add_of_nonneg_left zero_le_one) _) (by positivity))
  have hdom (k q : Space3) : ‖K k q‖ ≤ B*s^(N+1) * h q * ‖u (k-q)‖ := by
    dsimp only [K,h]
    rw [norm_mul,norm_mul,← mul_assoc (B*s^(N+1))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (he k q)
      (norm_nonneg _)) (norm_nonneg _)
  obtain ⟨_,hR,hPrice⟩ := flight_frame_spectral_integral hu hu₂ hh hi hK (by positivity) hdom
  exact ⟨hR,hPrice.trans_eq (by ring)⟩

end QG.Scalar.Fields
