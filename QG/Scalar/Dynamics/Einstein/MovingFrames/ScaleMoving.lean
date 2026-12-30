import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleMotion
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleAlgebra

/-! The two derivatives of a free-clock change of coordinates after
removing its scalar action. Phases of successive changes multiply.
Each inverse uses the conjugate of the very same phase. -/

noncomputable section
open Filter
open scoped ComplexConjugate Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {U V : ℕ → ℝ → Unitary H H}

private theorem scaleStrong_congr {A B : ℝ → Op H} (h : ResponseStrong A)
    (he : A =ᶠ[𝓝 0] B) : ResponseStrong B := by
  intro F v hv
  rw [← he.eq_of_nhds]
  apply (h hv).congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  rw [ht]

theorem ScaleMotion.congr {A B : ℕ → ℝ → Op H} (h : ScaleMotion E s A)
    (he : ∀ᶠ n in atTop, A n =ᶠ[𝓝 0] B n) : ScaleMotion E s B := by
  refine ⟨(h.1.and he).mono fun _ k => scaleStrong_congr k.1 k.2, fun p u hu => ?_⟩
  obtain ⟨d,y,h₀,h₁,h₂,hx⟩ := h.2 p u hu
  refine ⟨d,y,h₀.congr ?_,h₁,h₂,?_⟩
  · filter_upwards [he] with n hn
    rw [hn.eq_of_nhds]
  · filter_upwards [he,hx] with n hn h
    exact h.congr (hn.mono fun _ ht => by simp only [ht])

theorem ScaleMotion.mul {A B : ℕ → ℝ → Op H} (h : ScaleMotion E s A)
    (g : ScaleMotion E s B) : ScaleMotion E s (fun n t => A n t * B n t) := by
  apply ScaleJet.motion
  simpa only [one_mul] using h.jet.product g.jet

/-- The action is independent of the column. Its absolute value is
fixed even when its derivatives grow at the macroscopic scale. -/
def ScaleMoving (E : Spectrum H) (s : ResponseScale) (U : ℕ → ℝ → Unitary H H) : Prop :=
  ∃ c : ℕ → ℝ → ℂ, (∀ n t, ‖c n t‖ = 1) ∧
    ScaleMotion E s (fun n t => c n t • unitaryOp (U n t)) ∧
    ScaleMotion E s (fun n t => conj (c n t) • unitaryOp (U n t).symm)

theorem ScaleMoving.congr (h : ScaleMoving E s U) (he : ∀ᶠ n in atTop, U n =ᶠ[𝓝 0] V n) :
    ScaleMoving E s V := by
  obtain ⟨c,hc,h₁,h₂⟩ := h
  refine ⟨c,hc,h₁.congr ?_,h₂.congr ?_⟩
  all_goals
    filter_upwards [he] with n hn
    filter_upwards [hn] with t ht
    rw [ht]

theorem ScaleMoving.trans (h : ScaleMoving E s U) (g : ScaleMoving E s V) :
    ScaleMoving E s (fun n t => (U n t).trans (V n t)) := by
  obtain ⟨c,hc,h₁,h₂⟩ := h
  obtain ⟨d,hd,g₁,g₂⟩ := g
  refine ⟨fun n t => d n t * c n t,fun n t => by rw [norm_mul,hd,hc,one_mul],
    (g₁.mul h₁).congr ?_,(h₂.mul g₂).congr ?_⟩
  · exact .of_forall fun n => .of_forall fun t => by
      dsimp only
      rw [smul_mul_assoc,mul_smul_comm,smul_smul]
      rfl
  · exact .of_forall fun n => .of_forall fun t => by
      dsimp only
      rw [smul_mul_assoc,mul_smul_comm,smul_smul,map_mul,mul_comm (conj (d n t))]
      rfl

theorem ScaleMoving.fixed {A : ℕ → Unitary H H} (h : ScaleTransport E s A A) :
    ScaleMoving E s (fun n _ => A n) := by
  have hr := s.range.mono fun _ hn => zero_le_one.trans hn.1
  refine ⟨fun _ _ => 1, fun _ _ => norm_one, ?_, ?_⟩
  · simp only [one_smul]
    apply ScaleJet.motion
    apply ScaleJet.constant hr (.of_forall fun _ => zero_le_one)
    intro p u v hp
    rw [one_mul]
    exact h.forward hp
  · simp only [map_one,one_smul]
    apply ScaleJet.motion
    apply ScaleJet.constant hr (.of_forall fun _ => zero_le_one)
    intro p u v hp
    rw [one_mul]
    exact h.backward hp

/-- A common scalar kick requires no variation estimate of its action. -/
theorem ScaleMoving.phase (E : Spectrum H) (s : ResponseScale)
    (h : ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0 : ℝ), ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ v, U n t v = z • v) :
    ScaleMoving E s U := by
  classical
  let P (n : ℕ) (t : ℝ) (z : ℂ) := ‖z‖ = 1 ∧ ∀ v, U n t v = z • v
  let z (n : ℕ) (t : ℝ) := if a : ∃ z, P n t z then a.choose else 1
  have hz (n t) : ‖z n t‖ = 1 := by
    unfold z
    split
    · next a => exact a.choose_spec.1
    · exact norm_one
  have he : ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0 : ℝ), P n t (z n t) := by
    filter_upwards [h] with n hn
    filter_upwards [hn] with t ht
    simpa only [z,dite_eq_left (show ∃ a, P n t a from ht)] using ht.choose_spec
  have hId : ScaleMotion E s (fun _ _ => 1) :=
    (ScaleJet.one E s (s.range.mono fun _ hn => zero_le_one.trans hn.1)
      (.of_forall fun _ => zero_le_one)).motion
  refine ⟨fun n t => conj (z n t), fun n t => by rw [Complex.norm_conj,hz],
    hId.congr ?_,hId.congr ?_⟩
  · filter_upwards [he] with n hn
    filter_upwards [hn] with t ht
    apply ContinuousLinearMap.ext
    intro v
    change v = conj (z n t) • U n t v
    rw [ht.2,smul_smul,Complex.conj_mul',ht.1]
    norm_num
  · filter_upwards [he] with n hn
    filter_upwards [hn] with t ht
    apply ContinuousLinearMap.ext
    intro v
    change v = conj (conj (z n t)) • (U n t).symm v
    rw [starRingEnd_self_apply, ← ht.2, LinearIsometryEquiv.apply_symm_apply]

end QG.Scalar.Fields
