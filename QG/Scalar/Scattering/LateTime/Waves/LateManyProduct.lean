import QG.Scalar.Scattering.LateTime.Waves.LateManyAction
import QG.Scalar.Scattering.LateTime.Waves.LateManySum

/-! Propagate an amplitude bound forward and a target variation
bound backward along a composition of bounded letters. -/

noncomputable section
open Filter Set ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering.LateManyAction
open ScalarModel

variable {c : Constants} {x : Realized c} {N M J : ℕ} {T V : Op x.H}

theorem one : LateManyAction x N N 1 := by
  intro F hF
  refine ⟨F,hF,fun p _ => ⟨p,fun b => ⟨b,fun _ _ => ?_⟩⟩⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs t _ u hu
  exact ⟨u,by rw [one_apply_eq_self,sub_self,norm_zero]; exact pow_nonneg hs.1.le _,hu⟩

theorem count (h : LateManyAction x N M T) {n m : ℕ} (hn : n ≤ N) (hm : M ≤ m) :
    LateManyAction x n m T := by
  intro F hF
  obtain ⟨E,hE,ha⟩ := h F hF
  refine ⟨E,hE,?_⟩
  intro p k
  obtain ⟨q,hq⟩ := ha p k
  refine ⟨q,?_⟩
  intro b
  obtain ⟨l,hl⟩ := hq b
  refine ⟨l,fun H hH => ?_⟩
  filter_upwards [hl H hH,Ioc_mem_nhdsGT one_pos] with s hs hs₀ t ht u hu
  have hpos : 0 < s := hs₀.1
  obtain ⟨v,hv,hw⟩ := hs t ht u (hu.count hn (by positivity) (by positivity))
  exact ⟨v,hv,hw.count hm (by positivity) (by positivity)⟩

/-- First choose the energy caps from the output backwards, then
the size bounds from the input forwards. Finally choose how much
gain in variation is required of the first input. -/
theorem mul (hV : LateManyAction x M J V) (hT : LateManyAction x N M T) :
    LateManyAction x N J (V*T) := by
  intro F hF
  obtain ⟨A,hA,h₂⟩ := hV F hF
  obtain ⟨E,hE,h₁⟩ := hT A hA
  refine ⟨E,hE,?_⟩
  intro p k
  obtain ⟨r,hr⟩ := h₁ p (k+1)
  obtain ⟨q,hq⟩ := h₂ r (k+1)
  refine ⟨q,?_⟩
  intro b
  obtain ⟨m,hm⟩ := hq b
  obtain ⟨l,hl⟩ := hr m
  refine ⟨max l m,?_⟩
  intro H hH
  have hsum : 0 < ‖V‖+1 := by positivity
  filter_upwards [hl H ((le_max_left _ _).trans hH),hm H ((le_max_right _ _).trans hH),
    Ioc_mem_nhdsGT (div_pos one_pos hsum),Ioc_mem_nhdsGT one_pos]
    with s h₁ h₂ hsmall hs t ht u hu
  have hsu := hs.1
  obtain ⟨v,he,hv⟩ := h₁ t ht u (hu.mono le_rfl le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hsu.le hs.2 (le_max_left _ _)) (abs_nonneg _)))
  obtain ⟨w,he',hw⟩ := h₂ t ht v hv
  refine ⟨w,?_,hw⟩
  rw [mul_apply_eq_comp]
  calc
    _ ≤ ‖V (T u)-V v‖ + ‖V v-w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖V‖ * s^(k+1) + s^(k+1) := by
      rw [← map_sub]
      exact add_le_add ((V.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))) he'
    _ = s^k*(s*(‖V‖+1)) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_of_le_one_right (pow_nonneg hsu.le _) ((le_div_iff₀ hsum).mp hsmall.2)

end QG.Scalar.Scattering.LateManyAction
