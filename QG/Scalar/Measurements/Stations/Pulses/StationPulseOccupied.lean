import QG.Scalar.Measurements.Stations.Pulses.StationPulseGraph

/-! The complete and stopped pulse errors under the scaled moment estimates. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Shares
open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert} {σ r : ℝ} {h : ℝ → ℝ}

/-- The scale ε is the sum of inverse square root group size and
misalignment. The constant phase precedes every bare input. -/
theorem stationPulseOccupied (hp : pulse h σ)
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
      ∀ (K ε m : ℝ), 0 ≤ K → 0 ≤ ε → ε ≤ 1 → σ^2 * |m| ≤ K*ε^2 →
        ∀ v x y z : H.E, ‖v‖ ≤ 1 → σ*‖x‖ ≤ K*ε → σ^2*(‖y‖+‖z‖) ≤ K*ε^2 →
        σ^2*‖y - (m:ℂ) • v‖ ≤ K*ε^3 →
        (∀ t ∈ Icc (-σ) σ, StationPulseVariation F (B t) v x y z σ t (K*ε^3)) →
        ‖U σ v + cis (b.im*m) • F v‖ ≤ (40000*K + 1800*K^2)*ε^3 ∧
        ∀ (i : Bool) (t : ℝ), t ∈ Icc (-σ) σ →
          let u := if i then F v else v
          let w := if i then -F x else x
          let j := conj (f t) • (a t • stationPulsePlus F w) -
            conj (a t) • stationPulseMinus F w
          ‖U t u - R t u‖ ≤ 40000*K*ε ∧ ‖U t u - (R t u + j)‖ ≤ 40000*K*ε^2 := by
  intro f a b
  obtain ⟨R,hR,hd,hform,h⟩ := stationPulseCompare hp F hF B U h₀ hU
  refine ⟨R,hR,hd,hform,?_⟩
  intro K ε m hK hε hsmall hm v x y z hv hx hy hz he
  have hr : 0 ≤ K*ε^3 := by positivity
  have h32 : K*ε^3 ≤ K*ε^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε hsmall (by decide)) hK
  have h21 : K*ε^2 ≤ K*ε := by
    exact mul_le_mul_of_nonneg_left (sq_le hε hsmall) hK
  have hquad : 60*σ^2*‖y‖ + 2000*σ^2*‖z‖ ≤ 2000*(K*ε^2) := by
    linarith only [hy,mul_nonneg (sq_nonneg σ) (norm_nonneg y)]
  constructor
  · have hm' : 2*(30*σ^2*|m|)^2*‖v‖ ≤ 1800*K^2*ε^3 := by
      calc
        _ ≤ 2*(30*(K*ε^2))^2*1 := by
          rw [mul_assoc 30]
          gcongr
        _ = 1800*K^2*ε^4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε hsmall (by decide))
          (by positivity)
    exact ((h v x y z hr he).2 m).trans (by linarith only [hz,hm',hr])
  · intro i t ht u w j
    let y' := if i then -F y else y
    let z' := if i then F z else z
    have hvar (s : ℝ) (hs : s ∈ Icc (-σ) σ) :
        StationPulseVariation F (B s) u w y' z' σ s (K*ε^3) := by
      cases i
      · exact he s hs
      · exact (he s hs).flip hF
    have ht₀ := (h u w y' z' hr hvar).1 t ht
    have hw : ‖w‖ = ‖x‖ := by cases i <;> simp [w]
    have hy' : ‖y'‖ = ‖y‖ := by cases i <;> simp [y']
    have hz' : ‖z'‖ = ‖z‖ := by cases i <;> simp [z']
    dsimp only at ht₀
    rw [hw,hy',hz'] at ht₀
    exact ⟨ht₀.2.trans (by linarith only [hx,hquad,h32,h21,hr]),
      ht₀.1.trans (by linarith only [hquad,h32,hr])⟩

end QG.Scalar.Measurements.Stations
