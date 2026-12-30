import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentumWindow

/-! A bounded raw multiplier and its rescaled symbol on both carrier
annuli. They are compared before or after the convolution as dictated
by the order of the actual operator and its transpose. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped ComplexConjugate

def FlightFrameBandMultiplier (A a : Space3 → ℂ) (n : ℕ) : Prop :=
  Measurable A ∧ (∃ C : ℝ, ∀ k, ‖A k‖ ≤ C) ∧ ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
  ∀ l : ℝ, 2 ≤ l → ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    ∀ k : Space3, ‖(l^2)⁻¹ • k - p‖ ≤ 1/4 →
      A k = ((l:ℂ)⁻¹)^(2*n) * a ((l^2)⁻¹ • k)

theorem FlightFrameBandMultiplier.mate {A a : Space3 → ℂ} {n : ℕ} (h : FlightFrameBandMultiplier A a n) :
    FlightFrameBandMultiplier (fun k => conj (A (-k))) (fun k => conj (a (-k))) n := by
  obtain ⟨hm,⟨C,hC⟩,ha,hc,he⟩ := h
  refine ⟨Complex.continuous_conj.measurable.comp (hm.comp measurable_neg),
    ⟨C,fun k => by simpa using hC (-k)⟩,Complex.conjCLE.contDiff.comp (ha.comp contDiff_id.neg),
    ?_,?_⟩
  · refine HasCompactSupport.intro ((show IsCompact (tsupport a) from hc).image continuous_neg)
      (fun k hk => ?_)
    have hz : -k ∉ tsupport a := fun h => hk ⟨-k,h,neg_neg k⟩
    rw [image_eq_zero_of_notMem_tsupport hz,map_zero]
  intro l hl p hp hp' k hk
  have hclose : ‖(l^2)⁻¹ • -k - -p‖ ≤ 1/4 := by
    rw [smul_neg,show -((l^2)⁻¹ • k) - -p = -((l^2)⁻¹ • k - p) by abel,norm_neg]
    exact hk
  dsimp only
  rw [he l hl (-p) (by rwa [norm_neg]) (by rwa [norm_neg]) _ hclose,smul_neg]
  simp only [map_mul,map_pow,map_inv₀,Complex.conj_ofReal]

theorem FlightFrameBandMultiplier.conjugate {A a : Space3 → ℂ} {n : ℕ} (h : FlightFrameBandMultiplier A a n) :
    FlightFrameBandMultiplier (fun k => conj (A k)) (fun k => conj (a k)) n := by
  obtain ⟨hm,⟨C,hC⟩,ha,hc,he⟩ := h
  refine ⟨Complex.continuous_conj.measurable.comp hm,⟨C,fun k => by simpa using hC k⟩,
    Complex.conjCLE.contDiff.comp ha,hc.comp_left (g := conj) (map_zero _),?_⟩
  intro l hl p hp hp' k hk
  dsimp only
  rw [he l hl p hp hp' k hk]
  simp only [map_mul,map_pow,map_inv₀,Complex.conj_ofReal]

theorem FlightFrameBandMultiplier.mul {A a B b : Space3 → ℂ} {n m : ℕ}
    (h : FlightFrameBandMultiplier A a n) (g : FlightFrameBandMultiplier B b m) :
    FlightFrameBandMultiplier (A * B) (a * b) (n+m) := by
  obtain ⟨hA,⟨C,hC⟩,ha,hc,he⟩ := h
  obtain ⟨hB,⟨D,hD⟩,hb,_,hd⟩ := g
  refine ⟨hA.mul hB,⟨C*D,?_⟩,ha.mul hb,hc.mul_right,?_⟩
  · intro k
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (hC _) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC k))
  intro l hl p hp hp' k hk
  rw [Pi.mul_apply,Pi.mul_apply,he l hl p hp hp' k hk,hd l hl p hp hp' k hk,
    mul_add,pow_add,mul_mul_mul_comm]

end QG.Scalar.Fields
