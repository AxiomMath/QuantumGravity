import QG.Approximation.Symbols.ShapeTopology

/-! Unitary Jacobian pullback on the complex Schwartz space. Bounds
hold for every order on any fixed compact code family. -/

noncomputable section
open Set Filter SchwartzMap
open scoped ContDiff Topology
namespace QG.Approximation
open ScalarModel

namespace SpatialChange
variable {f g : SpatialFamily} (h : SpatialChange f g) (i : SpatialChange g f)

def substitute (t : Code) : SpectrumTest →L[ℝ] SpectrumTest :=
  compCLM ℝ (h.exterior.temperate h.smooth t) (by
    obtain ⟨C,_,hc⟩ := h.loss i (isCompact_singleton (x := t))
    exact ⟨1,C,fun x => by simpa only [pow_one] using hc t rfl x⟩)

def multiply (t : Code) : SpectrumTest →L[ℝ] SpectrumTest :=
  smulLeftCLM ℂ (multiplier f t)

theorem substitute_apply (t : Code) (u : SpectrumTest) (x : Space3) :
    h.substitute i t u x = u (f t x) := rfl

include h i in
theorem multiply_apply (t : Code) (u : SpectrumTest) (x : Space3) :
    multiply (f := f) t u x = multiplier f t x • u x :=
  smulLeftCLM_apply_apply (h.multiplier_exterior.temperate (h.multiplier_smooth i) _) _ _

theorem substitute_bound : UniformBound (h.substitute i) := by
  intro K hK k n
  obtain ⟨C,hC,hf⟩ := h.exterior.bounds h.smooth hK n
  obtain ⟨L,hL,hl⟩ := h.loss i hK
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hL' : 0 < L := zero_lt_one.trans_le hL
  refine ⟨fun u => (1+L)^(k+n) * (C^n * (n.factorial:ℝ) * 2^(k+n) * envelope (k+n) n u),
    continuous_const.mul (continuous_const.mul (continuous_envelope _ _)),
    by simp, fun t ht u x => ?_⟩
  have hu (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j u (f t x)‖ ≤
        (2^(k+n) * envelope (k+n) n u) / (1 + ‖f t x‖) ^ (k+n) :=
    (le_div_iff₀' (by positivity)).mpr (envelope_bound u _ _ hj _)
  have hg (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n) :
      ‖iteratedFDeriv ℝ j (f t) x‖ ≤ (C * (1 + ‖x‖))^j := by
    have hu' := hf t ht j hj' x
    rw [pow_one] at hu'
    exact hu'.trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hC (by simp)) (by omega))
  have hb := norm_iteratedFDeriv_comp_le (u.smooth ⊤) (h.smooth.slice t) (by simp) x hu hg
  have hx : (1 + ‖x‖)^(k+n) / (1 + ‖f t x‖)^(k+n) ≤ (1+L)^(k+n) := by
    rw [← div_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hl t ht x, norm_nonneg (f t x)]
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (u ∘ f t) x‖ ≤ _
  have h0 := apply_nonneg (envelope (k+n) n) u
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
    (le_add_of_nonneg_left zero_le_one) k) hb (norm_nonneg _) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right hx
    (show 0 ≤ C^n * (n.factorial:ℝ) * 2^(k+n) * envelope (k+n) n u by positivity))
  rw [mul_pow C, pow_add (1 + ‖x‖)]
  exact le_of_eq (by ring)

include h i in
theorem multiply_bound : UniformBound (multiply (f := f)) := by
  intro K hK k n
  obtain ⟨C,hC,hb⟩ := h.multiplier_exterior.bounds (h.multiplier_smooth i) hK n
  have hc : 0 < C := zero_lt_one.trans_le hC
  refine ⟨fun u => ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * C * (2^k * envelope k n u),
    continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_const.mul
      (continuous_envelope _ _)), by simp, fun t ht u x => ?_⟩
  have hs := (h.multiplier_smooth i).slice t
  rw [show ⇑(multiply (f := f) t u) = fun y => multiplier f t y • u y from
    funext (h.multiply_apply i t u)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_smul_le hs (u.smooth ⊤) x (by simp : (n:ℕ∞ω) ≤ ∞)) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have he := hb t ht j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) x
  rw [pow_zero,mul_one] at he
  rw [mul_left_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity))
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (le_add_of_nonneg_left zero_le_one) _) (norm_nonneg _)).trans
      (envelope_bound u _ _ (Nat.sub_le _ _) _)) (by positivity) (by positivity)

def pull (t : Code) : SpectrumTest →L[ℝ] SpectrumTest :=
  (multiply (f := f) t).comp (h.substitute i t)

theorem pull_apply (t : Code) (u : SpectrumTest) (x : Space3) :
    h.pull i t u x = multiplier f t x • u (f t x) :=
  h.multiply_apply i t (h.substitute i t u) x

theorem pull_inverse (t : Code) (u : SpectrumTest) : h.pull i t (i.pull h t u) = u := by
  ext x
  rw [pull_apply, pull_apply, h.inverse, smul_smul, mul_comm, h.multiplier_inverse i, one_smul]

theorem continuous_pull {T : Type} [TopologicalSpace T] [CompactSpace T]
    {e : T → Code} (he : Continuous e) :
    Continuous (fun z : T × SpectrumTest => h.pull i (e z.1) z.2) := by
  have hs (u : SpectrumTest) : SmoothFamily fun t => ⇑(h.substitute i t u) :=
    (u.smooth ⊤).comp (show ContDiff ℝ ∞ (Function.uncurry f) from h.smooth)
  have hm (u : SpectrumTest) : SmoothFamily fun t => ⇑(multiply (f := f) t u) := by
    change ContDiff ℝ ∞ (fun p : Code × Space3 => multiply (f := f) p.1 u p.2)
    simp_rw [h.multiply_apply i]
    exact (show ContDiff ℝ ∞ (Function.uncurry (multiplier f)) from h.multiplier_smooth i).smul
      ((u.smooth ⊤).comp contDiff_snd)
  exact ((h.multiply_bound i).continuous hm he).comp
    (continuous_fst.prodMk ((h.substitute_bound i).continuous hs he))

end SpatialChange
end QG.Approximation
