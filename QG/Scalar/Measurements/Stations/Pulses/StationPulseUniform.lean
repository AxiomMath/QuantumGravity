import QG.Scalar.Measurements.Stations.Pulses.StationPulseFinite
import QG.Scalar.Measurements.Stations.Pulses.StationPulseOccupied
import QG.Scalar.Measurements.Stations.Pulses.StationPulseSample

/-! A single phase on the entire bare space, with simultaneous stopped tests for both flags. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Shares
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert} {F : Unitary H H} {σ ε K t : ℝ} {h : ℝ → ℝ}

/-- Keep the linear term of the moving cut for the applied work test. -/
private theorem pulseCutLinear {B : Op H} {v x y z : H.E}
    (hvar : StationPulseVariation F B v x y z σ t (K*ε^3))
    (ht : |t| ≤ σ) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hsmall : ε ≤ 1)
    (hy : σ^2*‖y‖ ≤ K*ε^2) (hz : σ^2*‖z‖ ≤ K*ε^2) :
    ‖B v - F v - (2*Complex.I*(t:ℂ)) • F x‖ ≤ 5*K*ε^2 := by
  let E := (-Complex.I) • (B - unitaryOp F)
  let p := (2*(t:ℂ)) • F x
  let q := (2*(t:ℂ)^2) • F y
  let r := (2*Complex.I*(t:ℂ)^2) • F z
  have hq : ‖q‖ ≤ 2*(K*ε^2) := by
    dsimp only [q]
    rw [norm_smul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, F.norm_map, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht 2)
        (norm_nonneg _)).trans hy) (by norm_num)
  have hr : ‖r‖ ≤ 2*(K*ε^2) := by
    dsimp only [r]
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, F.norm_map, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht 2)
        (norm_nonneg _)).trans hz) (by norm_num)
  have h₃ : K*ε^3 ≤ K*ε^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε hsmall (by decide)) hK
  have heq : B v - F v - (2*Complex.I*(t:ℂ)) • F x = Complex.I • (E v - p) := by
    change _ = Complex.I • ((-Complex.I) • (B v - F v) - (2*(t:ℂ)) • F x)
    rw [smul_sub, smul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul,
      mul_left_comm Complex.I, mul_assoc]
  rw [heq, norm_smul, Complex.norm_I, one_mul]
  calc
    _ ≤ ‖E v - (p+q+r)‖ + ‖p+q+r-p‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ K*ε^3 + (‖q‖+‖r‖) := add_le_add hvar.1 (by
      rw [show p+q+r-p = q+r by abel]
      exact norm_add_le _ _)
    _ ≤ _ := by linarith only [hq,hr,h₃]

/-- Each finite set may use a different chart. The scalar precedes the
choice of bare input. The linear term is orthogonal to every test in T. -/
theorem stationPulseUniform (hp : pulse h σ) (hF : ∀ w, F (F w) = w) (B : ℝ → Op H)
    (U : ℝ → Unitary H H) (h₀ : ∀ w, U (-σ) w = w)
    (hU : ∀ t ∈ Icc (-σ) σ, ∀ w, HasDerivAt (fun s => U s w)
      ((-Complex.I*(h t:ℂ)) • (U t w + B t (U t w))) t)
    (A T : Set H.E) (hA : ∀ v ∈ A, ‖v‖ ≤ 1)
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hsmall : ε ≤ 1)
    (hJ : ∀ J : Finset ℝ, (↑J : Set ℝ) ⊆ Icc (-σ) σ →
      ∃ m : ℝ, σ^2 * |m| ≤ K*ε^2 ∧ ∀ v ∈ A, ∃ x y z : H.E,
        σ*‖x‖ ≤ K*ε ∧ σ^2*‖y‖ ≤ K*ε^2 ∧ σ^2*‖z‖ ≤ K*ε^2 ∧
        σ^2*‖y - (m:ℂ) • v‖ ≤ K*ε^3 ∧ (∀ u ∈ T, ⟪u,x⟫_ℂ = 0) ∧
        ∀ t ∈ J, StationPulseVariation F (B t) v x y z σ t (K*ε^3)) :
    let f := stationPulseTurn h σ
    let a := stationPulseLinear h σ
    ∃ (R : ℝ → Unitary H H) (q : ℂ), ‖q‖ = 1 ∧
      (∀ t w, R t w = conj (f t) • stationPulsePlus F w + stationPulseMinus F w) ∧
      ∀ v ∈ A, ‖U σ v - q • F v‖ ≤ (80000*K+7200*K^2)*ε^3 ∧
        ∃ x : H.E, σ*‖x‖ ≤ K*ε ∧ (∀ u ∈ T, ⟪u,x⟫_ℂ = 0) ∧
        ∀ (i : Bool) (t : ℝ), t ∈ Icc (-σ) σ →
          let u := if i then F v else v
          let w := if i then -F x else x
          let j := conj (f t) • (a t • stationPulsePlus F w) -
            conj (a t) • stationPulseMinus F w
          ‖B t u - F u - (2*Complex.I*(t:ℂ)) • F w‖ ≤ 5*K*ε^2 ∧
          ‖U t u - R t u‖ ≤ 80000*K*ε ∧ ‖U t u - (R t u + j)‖ ≤ 80000*K*ε^2 := by
  intro f a
  obtain ⟨m,hm,hcol⟩ := stationPulseFinite F B A T hp.1 hJ
  obtain ⟨R,_,_,hform,hocc⟩ := stationPulseOccupied hp F hF B U h₀ hU
  let q := -cis ((stationPulseQuadratic h σ σ).im * m)
  have hkk : K ≤ 2*K := by linarith only [hK]
  have h₃ := mul_le_mul_of_nonneg_right hkk (pow_nonneg hε 3)
  refine ⟨R,q,?_,hform,?_⟩
  · dsimp only [q]
    rw [norm_neg]
    exact Complex.norm_exp_I_mul_ofReal _
  intro v hv
  obtain ⟨x,y,z,hx,hy,hz,hc,hort,hvar⟩ := hcol v hv
  obtain ⟨hfull,hstop⟩ := hocc (2*K) ε m (by positivity) hε hsmall
    (hm.trans (mul_le_mul_of_nonneg_right hkk (sq_nonneg _))) v x y z (hA v hv)
    (hx.trans (mul_le_mul_of_nonneg_right hkk hε))
    (by linarith only [hy,hz]) (hc.trans h₃) (fun t ht => (hvar t ht).mono h₃)
  refine ⟨?_,x,hx,hort,?_⟩
  · dsimp only [q]
    rw [neg_smul, sub_neg_eq_add]
    exact hfull.trans_eq (by ring)
  intro i t ht u w j
  have ht' : |t| ≤ σ := abs_le.mpr ht
  have hlin : ‖B t u - F u - (2*Complex.I*(t:ℂ)) • F w‖ ≤ 5*K*ε^2 := by
    cases i
    · exact pulseCutLinear (hvar t ht) ht' hK hε hsmall hy hz
    · exact pulseCutLinear ((hvar t ht).flip hF) ht' hK hε hsmall
        (by simpa only [norm_neg, F.norm_map] using hy) (by simpa only [F.norm_map] using hz)
  obtain ⟨h₁,h₂⟩ := hstop i t ht
  exact ⟨hlin,h₁.trans_eq (by ring),h₂.trans_eq (by ring)⟩

end QG.Scalar.Measurements.Stations
