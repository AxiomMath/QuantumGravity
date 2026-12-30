import QG.Approximation.Symbols.GramWords
import QG.Approximation.Symbols.Amplitudes

/-! Scale all momenta together. The arity, derivative orders and index pairings are fixed before the scale tends to infinity. -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Geometry

variable {n d A K : ℕ} {R : ℝ}

def modified (A K : ℕ) (R : ℝ) (a : SourceTensor) (v : Label) (k : Space3) : Entries :=
  (R^K * (-‖k‖^2)^A) • channel a v (R • k)

theorem signed_scale (A : ℕ) (k : Space3) (hr : 0 < R) :
    (-‖R • k‖^2)^A = R^(2*A) * (-‖k‖^2)^A := by
  rw [norm_smul,Real.norm_of_nonneg hr.le,mul_pow,← mul_neg,mul_pow,pow_mul]

theorem modify_amplitude (h : K ≤ 2*A) (hr : 0 < R)
    (c : Constants) (a : SourceTensor) (v : Label) (k w : Space3) :
    amplitude c a k w (modified A K R a v k) =
      ↑(R⁻¹^(2*A+sourcePower a-K)) *
        (↑((-‖R • k‖^2)^A) * sourceFactor c a v (R • k) (R • w)) := by
  have hl : K ≤ 2*A+sourcePower a := by omega
  have hs := amplitude_scale c a k w 1 (R^K * (-‖k‖^2)^A) zero_le_one
    (channel a v (R • k))
  have hp := amplitude_scale c a k w R 1 hr.le (channel a v (R • k))
  simp only [one_smul,one_pow,one_mul,mul_one] at hs hp
  rw [modified,hs,source_amplitude,hp,signed_scale A k hr,inv_pow,pow_sub₀ _ hr.ne' hl,
    pow_add]
  push_cast
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp

namespace Pattern
variable (F : Pattern n) (t : Fin n → Fin n)

/-- Slot normalization absorbs the original columns with a high radial
power before taking the product. -/
def response (c : Constants) (f : Fin n → Space3 → Entries) (k : Momenta n) : ℂ :=
  ∏ i, amplitude c (F.field i) (k i) (k (t i)) (f i (k i))

def scaled (A K : ℕ) (R : ℝ) (v : Fin n → Label) :=
  fun i => modified A K R (F.field i) (v i)

def raw (c : Constants) (v : Fin n → Label) (A : ℕ) (l : List (Edge n))
    (k : Momenta n) : ℂ :=
  (wordValue l (gram k) : ℂ) * ∏ i, ((-‖k i‖^2)^A : ℝ) *
    sourceFactor c (F.field i) (v i) (k i) (k (t i))

def exponent (A K : ℕ) (l : List (Edge n)) :=
  2*l.length + ∑ i, (2*A+sourcePower (F.field i)-K)

theorem response_scale (h : K ≤ 2*A) (hr : 0 < R) (c : Constants) (v : Fin n → Label)
    (l : List (Edge n)) (k : Momenta n) :
    ↑(wordValue l (gram k)) * F.response t c (F.scaled A K R v) k =
      ↑(R⁻¹^(F.exponent A K l)) * F.raw t c v A l (R • k) := by
  simp only [response,scaled,modify_amplitude h hr,exponent,raw,gram_scale,
    Pi.smul_apply,Complex.ofReal_mul,pow_add,Complex.ofReal_pow,Complex.ofReal_inv]
  rw [prod_mul_distrib,← prod_pow_eq_pow_sum]
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [inv_pow]
  field_simp

variable (G : Pattern (d+1)) (u : Fin (d+1) → Fin (d+1))

def coefficient (A K : ℕ) (l : List (Edge (d+1))) (R : ℝ) : ℝ :=
  R⁻¹^(G.exponent A K l + Module.finrank ℝ (Momenta d)) * angularVolume ^ d

theorem coefficient_limit (h : K ≤ 2*A) (l : List (Edge (d+1))) :
    Tendsto (G.coefficient A K l) atTop (𝓝 0) := by
  have hp (a : SourceTensor) : 0 < 2*A+sourcePower a-K := by
    have : 0 < sourcePower a := by cases a <;> decide
    omega
  have hn : 0 < G.exponent A K l + Module.finrank ℝ (Momenta d) :=
    Nat.add_pos_left (Nat.add_pos_right _ (sum_pos (fun i _ => hp (G.field i)) univ_nonempty)) _
  unfold coefficient
  simpa only [zero_pow hn.ne',zero_mul] using
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (G.exponent A K l +
      Module.finrank ℝ (Momenta d))).mul_const (angularVolume^d)

theorem scaled_realization (hd : 2 ≤ d+1) (h : K ≤ 2*A) (l : List (Edge (d+1))) :
    ∃ ν : Contraction (d+1), Floor (2*A) ν ∧
      ∀ R : ℝ, 0 < R → ∀ c v, (∫ k : Momenta d, (wordValue l (gram (polygon k)) : ℂ) *
        G.response u c (G.scaled A K R v) (polygon k)) =
          ↑(G.coefficient A K l R * flatIntegral c ν hd v) := by
  obtain ⟨ν,hν,he⟩ := G.realize u hd A l
  refine ⟨ν,hν,fun R hr c v => ?_⟩
  have hν' : (∫ k : Momenta d, G.raw u c v A l (polygon k)) =
      (angularVolume:ℂ)^d * ↑(flatIntegral c ν hd v) := he c v
  simp_rw [G.response_scale u h hr,← polygon_smul]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
    (fun k : Momenta d => G.raw u c v A l (polygon k)) R (hR := hr.le),hν',Complex.real_smul,
    coefficient,pow_add,inv_pow R (Module.finrank _ _)]
  push_cast
  ring

end Pattern
end QG.Approximation
