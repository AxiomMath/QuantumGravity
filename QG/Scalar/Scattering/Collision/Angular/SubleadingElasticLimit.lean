import QG.Scalar.Scattering.Collision.Angular.SubleadingPhasePrice
import QG.Scalar.Scattering.Collision.Angular.SubleadingElasticOperator
import QG.Scalar.Scattering.Collision.Angular.SubleadingTensorSquare
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The elastic exponential, supplemented by exactly the second-order
tensor Gram term, has the required loop asymptotics. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

theorem continuous_subleadingTensorSquare : Continuous subleadingTensorSquare := by
  have hc : Continuous (fun x : ℝ => x^3*Real.log x) := by
    refine ((continuous_id.pow 2).mul Real.continuous_mul_log).congr fun x => ?_
    change x^2 * (x * Real.log x) = _
    ring
  exact ((show Continuous (fun r : ℝ => (1 + 39*r*(1-r))/15) by fun_prop).add
    (continuous_const.mul (hc.add (hc.comp (continuous_const.sub continuous_id)))))

def subleadingApproximation (c : Constants) (A : CollisionData) (ξ : ℝ) (b a : Angle) : ℂ :=
  subleadingElasticSeries (subleadingElasticRow c A ξ) b a +
    Complex.I * Complex.ofReal (Real.pi*ξ^2*subleadingTensorSquare (subleadingAngle b a))

private theorem subleadingElasticPower_one (c : Constants) (A : CollisionData) {ξ : ℝ}
    (hξ : 0 < ξ) (b a : Angle) :
    let R := subleadingElasticRow c A ξ
    let H (u l : Angle) := subleadingRow c A ξ (subleadingAngle u l)
    Complex.I/2 * subleadingElasticPower R 1 b a = Complex.I *
      Complex.ofReal (Real.pi*ξ^2*(8*Real.pi*(∫ l, H b l*H a l ∂phaseTwo))) := by
  intro R H
  have he (u l : Angle) : R u l = Complex.ofReal (4*Real.pi*ξ*H u l) := by
    simp only [R,H,subleadingElasticRow,subleadingRow,
      mul_div_cancel₀ _ (show 4*Real.pi*ξ ≠ 0 by positivity)]
  have hprod (l : Angle) : R b l * R l a =
      Complex.ofReal ((4*Real.pi*ξ)^2 * (H b l*H a l)) := by
    rw [show R l a = R a l from subleadingElasticRow_comm c A ξ l a,he,he,
      ← Complex.ofReal_mul]
    congr 1
    ring
  change Complex.I/2 * (∫ l, R b l*R l a ∂phaseTwo) = _
  simp_rw [hprod]
  rw [integral_complex_ofReal, integral_const_mul]
  push_cast
  ring

private theorem subleading_target (c : Constants) (A : CollisionData) {ξ r : ℝ} (hξ : 0 < ξ)
    (hr : r ∈ Ioo 0 1) (hreal : angularSS c A ξ r =
      4*Real.pi*ξ*subleadingBorn r + (loopInput ξ r A.μ A.contact).re) :
    Complex.ofReal (4*Real.pi*ξ*subleadingBorn r) + loopInput ξ r A.μ A.contact =
      (angularSS c A ξ r : ℂ) + Complex.I *
        Complex.ofReal (Real.pi*ξ^2*(subleadingScalarSquare r + subleadingTensorSquare r)) := by
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,sub_zero,add_zero,zero_add,hreal,loopInput_im A.contact hξ hr A.small.1]

private theorem subleading_price_sum {ξ ε : ℝ} (hξ : 0 < ξ) (L f S T P : ℝ)
    (A R : ℂ)
    (h₁ : ‖A - R - Complex.I*Complex.ofReal (Real.pi*ξ^2*P)‖ < ε/3 * ξ^2)
    (h₂ : |P - 4*L*f - S| < ε/3/Real.pi)
    (h₃ : let Y := R + Complex.I * Complex.ofReal (Real.pi*ξ^2*(S+T))
          ‖cis (ξ*L)*Y - (Y + Complex.I*Complex.ofReal (4*Real.pi*ξ^2*L*f))‖ < ε/3 * ξ^2) :
    ‖cis (-ξ*L)*(A + Complex.I*Complex.ofReal (Real.pi*ξ^2*T)) -
      (R + Complex.I*Complex.ofReal (Real.pi*ξ^2*(S+T)))‖ < ε*ξ^2 := by
  let X := A + Complex.I*Complex.ofReal (Real.pi*ξ^2*T)
  let Y := R + Complex.I*Complex.ofReal (Real.pi*ξ^2*(S+T))
  let Z := Y + Complex.I*Complex.ofReal (4*Real.pi*ξ^2*L*f)
  have hmid : ‖Complex.I*Complex.ofReal (Real.pi*ξ^2*(P-4*L*f-S))‖ < ε/3*ξ^2 := by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by positivity : 0 < Real.pi*ξ^2)]
    exact (mul_lt_mul_of_pos_left h₂ (by positivity : 0 < Real.pi*ξ^2)).trans_eq (by
      field_simp)
  have he : X-Z = A-R-Complex.I*Complex.ofReal (Real.pi*ξ^2*P) +
      Complex.I*Complex.ofReal (Real.pi*ξ^2*(P-4*L*f-S)) := by
    unfold X Z Y
    push_cast
    ring
  have hm : cis (ξ*L) * cis (-ξ*L) = 1 := by
    rw [cis,cis,← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  change ‖cis (-ξ*L)*X - Y‖ < _
  rw [← one_mul ‖_‖,← Complex.norm_exp_I_mul_ofReal (ξ*L),← norm_mul]
  change ‖cis (ξ*L)*(cis (-ξ*L)*X-Y)‖ < _
  rw [mul_sub,← mul_assoc,hm,one_mul,← sub_sub_sub_cancel_right X (cis (ξ*L)*Y) Z,he]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add ((norm_add_le _ _).trans_lt
    (add_lt_add h₁ hmid)) h₃).trans_eq (by ring))

/-- Uniform angular expansion for the scalar exponential and the first
tensor conversion. The complex loop uses the prescribed logarithm branch. -/
theorem subleadingApproximation_uniform (c : Constants) (A : CollisionData)
    (K : Set ℝ) (hK : IsCompact K) (hk : K ⊆ Ioo 0 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ ξ in 𝓝[>] (0:ℝ), ∀ b a : Angle, subleadingAngle b a ∈ K →
      let r := subleadingAngle b a
      ‖cis (-ξ*commonPhase c A ξ)*subleadingApproximation c A ξ b a -
        Complex.ofReal (4*Real.pi*ξ*subleadingBorn r) - loopInput ξ r A.μ A.contact‖ < ε*ξ^2 := by
  have hthird : 0 < ε/3 := by positivity
  apply subleading_of_pow_eight
  filter_upwards [eventually_mem_nhdsWithin,subleadingElasticRow_remainder c A K hK hk _ hthird,
    subleading_tendsto_pow_eight.eventually
      (subleadingScalarSquare_uniform c A K hK hk (ε/3/Real.pi) (by positivity)),
    subleading_tendsto_pow_eight.eventually (subleading_phase_expand c A K hK hk _ hthird),
    subleading_tendsto_pow_eight.eventually (angularSS_hard c A hK hk)] with t ht h₁ h₂ h₃ h₄
  intro b a hab r
  have hξ := pow_pos (show 0 < t from ht) 8
  rw [sub_sub,subleading_target c A hξ (hk hab) (h₄ _ hab)]
  have hpow := h₁ b a hab
  dsimp only at hpow
  have he := subleadingElasticPower_one c A hξ b a
  dsimp only at he
  rw [he] at hpow
  exact subleading_price_sum hξ _ _ _ _ _ _ _ hpow (h₂ b a hab) (h₃ _ hab)

end QG.Scalar.Scattering
