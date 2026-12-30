import QG.Scalar.Scattering.LateTime.Angles.LateAngularPull
import QG.Scalar.Scattering.LateTime.Angles.LateAngularTerm
import QG.Scalar.Scattering.LateTime.Angles.LateAngularBoost
import QG.Scalar.Scattering.LateTime.Angles.LateAngularChord

/-! Uniform bounds on the amplitude when two incident slots are
resampled on their physical sphere. The phase is kept separate. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

set_option synthInstance.maxHeartbeats 100000

variable {m l n : ℕ} {c : Constants} {K : KernelRS (2+m) (2+l)}
    {δ e E D L J ε B : ℝ} {q : Shell (2+l)} {f : Shell n × Shell (2+m) → ℂ}

theorem late_angular_resample_dist {Q : Four} (hQ : Q ∈ futureCone) (he : Q.1 ≤ 1)
    {a b : Fin (2+m)} {p : Angle → Shell (2+m)}
    (ha : ∀ x, p x a = boostedRestPair Q x 0) (hb : ∀ x, p x b = boostedRestPair Q x 1)
    (hfix : ∀ x y k, k ≠ a → k ≠ b → p x k = p y k) (x y : Angle) :
    ‖p x - p y‖ ≤ ‖x.val-y.val‖ := by
  obtain ⟨_,_,_,h⟩ := late_angular_boost hQ he y 0
  obtain ⟨h₁,h₂,_⟩ := h x
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_
  rw [Pi.sub_apply]
  by_cases hk : k = a
  · rw [hk,ha,ha]
    exact h₁
  by_cases hl : k = b
  · rw [hl,hb,hb,h₂,norm_neg]
    exact h₁
  rw [hfix x y k hk hl,sub_self,norm_zero]
  exact norm_nonneg _

private theorem late_angular_amplitude_local
    (hε : ε ∈ Ioc (0:ℝ) 1) (hh : ε ≤ c.hbar) (hd : δ ≤ ε^3)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hJ : 0 ≤ J) (hB : 1 ≤ B) (hhB : c.hbar⁻¹ ≤ B)
    (hK : LateAngularBound K δ e J) (hq : LateLabRegion δ e q)
    (hf : LateGroupProfile c E D L f) (hr : ∀ k, f k ≠ 0 → LateGroupRegular ε (lateGroupLabel k))
    (i : Spins (2+m)) (j : Spins (2+l)) (w : Shell n)
    {p : Shell (2+m)} (hp : total p = total q) :
    let F (v : Shell (2+m)) := K v q i j * f (w,c.hbar⁻¹ • v)
    ‖F p‖ ≤ J*B*D ∧
      ∀ᶠ v in 𝓝 p, total v = total q → ‖F p-F v‖ ≤ J*B*(D+L)*‖p-v‖ := by
  intro F
  have hB₀ := zero_le_one.trans hB
  by_cases hleg : ∀ a, δ ≤ ‖p a‖
  · obtain ⟨h₁,h₂⟩ := hK _ _ hp hq hleg i j
    have hJB := le_mul_of_one_le_right hJ hB
    have hd' (v : Shell (2+m)) :
        ‖(w,c.hbar⁻¹ • p)-(w,c.hbar⁻¹ • v)‖ ≤ B*‖p-v‖ := by
      simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero]
      rw [max_eq_right (norm_nonneg _),← smul_sub,norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr c.quantum.le)]
      exact mul_le_mul_of_nonneg_right hhB (norm_nonneg _)
    refine ⟨?_,?_⟩
    · dsimp only [F]
      rw [norm_mul]
      exact mul_le_mul (h₁.trans hJB) (hf.size _) (norm_nonneg _) (by positivity)
    filter_upwards [h₂] with v hv ht
    have hfv := (hf.lip (w,c.hbar⁻¹ • p) (w,c.hbar⁻¹ • v)).trans
      (mul_le_mul_of_nonneg_left (hd' v) hL)
    rw [show F p - F v = (K p q i j - K v q i j)*f (w,c.hbar⁻¹ • v) +
      K p q i j*(f (w,c.hbar⁻¹ • p) - f (w,c.hbar⁻¹ • v)) by unfold F; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have hg := (hv ht).trans (mul_le_mul_of_nonneg_right hJB (norm_nonneg _))
    exact (add_le_add (mul_le_mul hg (hf.size _) (norm_nonneg _) (by positivity))
      (mul_le_mul h₁ hfv (norm_nonneg _) hJ)).trans_eq (by ring)
  push Not at hleg
  obtain ⟨a,ha⟩ := hleg
  have hz : ∀ᶠ v in 𝓝 p, F v = 0 := by
    filter_upwards [(continuous_apply a).continuousAt.norm.eventually_lt continuousAt_const ha] with v hv
    exact mul_eq_zero_of_right _ (by
      by_contra hn
      exact hv.not_ge (hd.trans ((late_angular_margin hf hr hε hh hn).leg a)))
  rw [hz.self_of_nhds,norm_zero]
  refine ⟨by positivity,?_⟩
  filter_upwards [hz] with v hv _
  rw [hv,sub_zero,norm_zero]
  positivity

set_option maxHeartbeats 650000 in
theorem late_angular_amplitude (hε : ε ∈ Ioc (0:ℝ) 1) (hh : ε ≤ c.hbar) (hd : δ ≤ ε^3)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hJ : 0 ≤ J) (hB : 1 ≤ B) (hhB : c.hbar⁻¹ ≤ B)
    (hK : LateAngularBound K δ e J) (hq : LateLabRegion δ e q)
    (hf : LateGroupProfile c E D L f) (hr : ∀ k, f k ≠ 0 → LateGroupRegular ε (lateGroupLabel k))
    (i : Spins (2+m)) (j : Spins (2+l)) (w : Shell n)
    {p : Angle → Shell (2+m)} (ht : ∀ x, total (p x) = total q)
    (hp : ∀ x y, ‖p x-p y‖ ≤ ‖x.val-y.val‖) :
    let F (x) := K (p x) q i j * f (w,c.hbar⁻¹ • p x)
    (∀ x, ‖F x‖ ≤ J*B*D) ∧
      ∀ x y, ‖F x-F y‖ ≤ 8*(J*B)*(D+L)*‖x.val-y.val‖ := by
  intro F
  have hB₀ := zero_le_one.trans hB
  have hc : Continuous p := by
    suffices LipschitzWith 1 p from this.continuous
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one,one_mul,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
    exact hp x y
  have h (x) := late_angular_amplitude_local hε hh hd hD hL hJ hB hhB hK hq hf hr i j w (ht x)
  have hs : ∀ x, ‖F x‖ ≤ J*B*D := fun x => (h x).1
  have hl (x) : ∀ᶠ y in 𝓝 x, ‖F x-F y‖ ≤ J*B*(D+L)*‖x.val-y.val‖ := by
    filter_upwards [hc.continuousAt.eventually (h x).2] with y hy
    exact (hy (ht y)).trans (mul_le_mul_of_nonneg_left (hp x y) (by positivity))
  refine ⟨hs,fun x y => (late_angular_chord (by positivity) (by positivity) hs hl x y).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith only [show 0 ≤ J*B*L by positivity]

end QG.Scalar.Scattering
