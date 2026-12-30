import QG.Scalar.Measurements.Stations.Pulses.StationPulseExpansion
import QG.Scalar.Measurements.Stations.Pulses.StationPulseFrozen

/-! Prefix estimates and the common final phase of the occupied exchange. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Shares
open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert} {σ r : ℝ} {h : ℝ → ℝ}

/-- The same eight action estimates hold on the other flag level with
the transformed odd and even columns. -/
theorem StationPulseVariation.flip {F : Unitary H H} (hF : ∀ w, F (F w) = w)
    {B : Op H} {v x y z : H.E} {t : ℝ} (he : StationPulseVariation F B v x y z σ t r) :
    StationPulseVariation F B (F v) (-F x) (-F y) (F z) σ t r := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := he
  simp only [neg_smul] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  unfold StationPulseVariation
  simp only [map_neg, hF, smul_neg, neg_smul, neg_neg, norm_neg]
  refine ⟨?_, ?_, ?_, ?_, h₆, h₅, h₈, h₇⟩
  · simpa only [neg_smul, sub_eq_add_neg] using h₂
  · simpa only [sub_neg_eq_add] using h₁
  · rw [← neg_add', norm_neg]
    simpa only [neg_smul, sub_neg_eq_add] using h₄
  · rw [← neg_sub_neg, neg_neg, neg_neg, norm_sub_rev]
    exact h₃

/-- Choose the frozen evolution before the column and the mean. A single
mean on a whole input space consequently gives a single phase there. -/
theorem stationPulseCompare (hp : pulse h σ)
    (F : Unitary H H) (hF : ∀ w, F (F w) = w) (B : ℝ → Op H)
    (U : ℝ → Unitary H H) (h₀ : ∀ w, U (-σ) w = w)
    (hU : ∀ t ∈ Icc (-σ) σ, ∀ w, HasDerivAt (fun s => U s w)
      ((-Complex.I*(h t:ℂ)) • (U t w + B t (U t w))) t) :
    let f := stationPulseTurn h σ
    let a := stationPulseLinear h σ
    let b := stationPulseQuadratic h σ σ
    ∃ R : ℝ → Unitary H H,
      (∀ w, R (-σ) w = w) ∧
      (∀ t w, HasDerivAt (fun s => R s w)
        ((-Complex.I*(h t:ℂ)) • (R t w + F (R t w))) t) ∧
      (∀ t w, R t w = conj (f t) • stationPulsePlus F w + stationPulseMinus F w) ∧
      ∀ (v x y z : H.E) {r : ℝ}, 0 ≤ r →
        (∀ t ∈ Icc (-σ) σ, StationPulseVariation F (B t) v x y z σ t r) →
        let e := 15*(2122*r)
        let q := 60*σ^2*‖y‖ + 2000*σ^2*‖z‖
        (∀ t ∈ Icc (-σ) σ,
          let j := conj (f t) • (a t • stationPulsePlus F x) -
            conj (a t) • stationPulseMinus F x
          ‖U t v - (R t v + j)‖ ≤ e + q ∧
          ‖U t v - R t v‖ ≤ e + (60*σ*‖x‖ + q)) ∧
        ∀ m : ℝ, ‖U σ v + cis (b.im * m) • F v‖ ≤
          e + (30*σ^2*‖y - (m:ℂ) • v‖ + 2*(30*σ^2*|m|)^2*‖v‖) := by
  intro f a b
  obtain ⟨hf,hl,hd,_⟩ := stationPulseMoments hp
  have hn (t : ℝ) : ‖f t‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hu (t : ℝ) : f t * conj (f t) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one]
  obtain ⟨R,hR,_,hR'⟩ := stationPulseFrozen F hF h f hu hf
  have hStart (w : H.E) : R (-σ) w = w := by
    change f (-σ) = 1 at hl
    rw [hR, hl, map_one, one_smul]
    module
  refine ⟨R,hStart,hR',hR,?_⟩
  intro v x y z r hr he e q
  have hex := stationPulseExpansion hp F hF B U h₀ hU v x y z hr he
  constructor
  · intro t ht j
    have hErr := hex t ht
    obtain ⟨ha,hb,hd⟩ := (stationPulseIntegral h σ hp).2 t ht
    obtain ⟨h₁,h₂⟩ := stationPulseTruncate F v x y z (f t) (a t)
      (stationPulseQuadratic h σ t) (stationPulseOrdered h σ t) (hn t) ha hb hd
    rw [hR]
    exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hErr h₁),
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hErr h₂)⟩
  · intro m
    obtain ⟨ha,hb,hord⟩ := stationPulseEndpoint hp
    have hend := hex σ ⟨by linarith only [hp.1], le_rfl⟩
    change stationPulseTurn h σ σ = -1 at hd
    rw [hd, ha, hord] at hend
    unfold stationPulsePlus stationPulseMinus at hend
    rw [(stationPulseFinish F v x y z (stationPulseQuadratic h σ σ) hb).2] at hend
    let phase := cis (b.im*m)
    have hphase : ‖-F (v + b • y) - -(phase • F v)‖ ≤
        30*σ^2*‖y - (m:ℂ) • v‖ + 2*(30*σ^2*|m|)^2*‖v‖ := by
      rw [neg_sub_neg, norm_sub_rev, ← map_smul, ← map_sub, F.norm_map]
      exact stationPulsePhase hp v y m
    rw [← sub_neg_eq_add]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hend hphase)

end QG.Scalar.Measurements.Stations
