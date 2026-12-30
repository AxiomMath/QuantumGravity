import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleProduct
import QG.Scalar.Dynamics.Einstein.MovingFrames.ExpansionCalculus

/-! Time reversal, constant frame changes and restoring a fitted scalar
after the two frame variations have acted on the centred probe. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {k a b r : ℕ → ℝ} {U V U' V' : ℕ → ℝ → Op H}

private theorem strong_neg {A : ℝ → Op H} (h : ResponseStrong A) :
    ResponseStrong (fun t => A (-t)) := by
  have ht : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [neg_zero] using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t hn
      exact neg_ne_zero.mpr hn
  intro F v hF
  simpa only [Function.comp_def,neg_neg,neg_zero] using (h (hF.comp ht)).comp ht

theorem ScaleJet.reverse (h : ScaleJet E s k a b U V) :
    ScaleJet E s k a b (fun n t => U n (-t)) (fun n t => V n (-t)) := by
  refine ⟨h.rate,h.strong.mono fun _ g => ⟨strong_neg g.1,strong_neg g.2⟩,?_⟩
  intro p u v hp
  obtain ⟨d,e,y,z,h₀,h₁,h₂,hx⟩ := h.expand hp
  refine ⟨fun n => -d n,fun n => -e n,y,z,by simpa only [neg_zero] using h₀,?_,h₂,
    hx.mono fun _ g => ⟨g.1.neg_time,g.2.neg_time⟩⟩
  simpa only [neg_smul,one_smul] using
    h₁.smul (a := fun _ => -1) (norm_nonneg _) (.of_forall fun _ => le_rfl)

theorem ScaleJet.add (h : ScaleJet E s k a b U V) (g : ScaleJet E s k a b U' V') :
    ScaleJet E s k a b (fun n t => U n t + U' n t) (fun n t => V n t + V' n t) := by
  refine ⟨h.rate,?_,?_⟩
  · filter_upwards [h.strong,g.strong] with n hn gn
    exact ⟨fun {_ _} ht => (hn.1 ht).add (gn.1 ht),fun {_ _} ht => (hn.2 ht).add (gn.2 ht)⟩
  intro p u v hp
  obtain ⟨d,e,y,z,h₀,h₁,h₂,hx⟩ := h.expand hp
  obtain ⟨d',e',y',z',g₀,g₁,g₂,gx⟩ := g.expand hp
  refine ⟨_,_,_,_,h₀.add g₀,h₁.add g₁,h₂.add g₂,?_⟩
  filter_upwards [hx,gx] with n hn gn
  exact ⟨hn.1.add gn.1, hn.2.add gn.2⟩

theorem ScaleJet.enlarge (h : ScaleJet E s k a b U V) (ha : a ≤ᶠ[atTop] r) :
    ScaleJet E s k r b U V := by
  refine ⟨h.rate,h.strong,?_⟩
  intro p u v hp
  obtain ⟨d,e,y,z,h₀,h₁,h₂,hx⟩ := h.expand hp
  refine ⟨d,e,y,z,h₀.mono ?_,h₁,h₂,hx⟩
  filter_upwards [ha,hp.actual.1] with n hn hpn
  exact mul_le_mul_of_nonneg_right hn hpn

theorem ScaleJet.restore {q : ℕ → ℂ} (hq : ∀ᶠ n in atTop, ‖q n‖ ≤ 1)
    (h : ScaleJet E s k s.probe s.probe
      (fun n t => U n t - q n • 1) (fun n t => V n t - q n • 1)) :
    ScaleJet E s k 1 s.probe U V := by
  let A (n : ℕ) (_ : ℝ) := q n • (1 : Op H)
  have hf : ScaleJet E s k 1 s.probe A A := by
    apply ScaleJet.constant h.rate (s.probe_bounds.mono fun _ hn => hn.1)
    intro p u v hp
    rw [one_mul]
    exact hp.smul zero_le_one hq
  simpa only [A, sub_add_cancel] using
    (h.enlarge (r := 1) (s.probe_bounds.mono fun _ hn => hn.2)).add hf

theorem ScaleJet.pull {A B : ℕ → Unitary H H}
    (h : ScaleJet E s k a a U V) (f : ScaleTransport E s A B) :
    ScaleJet E s k a a (fun n t => pullOp (A n) (U n t)) (fun n t => pullOp (B n) (V n t)) := by
  have hIn : ScaleJet E s k 1 1 (fun n _ => unitaryOp (A n)) (fun n _ => unitaryOp (B n)) := by
    apply ScaleJet.constant h.rate (.of_forall fun _ => zero_le_one)
    intro p u v hp
    rw [one_mul]
    exact f.forward hp
  have hOut : ScaleJet E s k 1 1 (fun n _ => unitaryOp (A n).symm)
      (fun n _ => unitaryOp (B n).symm) := by
    apply ScaleJet.constant h.rate (.of_forall fun _ => zero_le_one)
    intro p u v hp
    rw [one_mul]
    exact f.backward hp
  simpa only [pullOp,one_mul,mul_one,mul_assoc] using (hOut.product h).product hIn

end QG.Scalar.Fields
