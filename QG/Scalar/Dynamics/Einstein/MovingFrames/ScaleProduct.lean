import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleJet

/-! Quadratic product rule on paired columns. Two derivatives may
fall on different marks, including marks taken at the same date. -/

noncomputable section
open Filter

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {k a b r q l : ℕ → ℝ} {U V U' V' : ℕ → ℝ → Op H}

private theorem double_pair {p : ℕ → ℝ} {u v : ℕ → H.E} (h : ScalePair E s p u v) :
    ScalePair E s p (fun n => (2 : ℝ) • u n) (fun n => (2 : ℝ) • v n) := by
  simpa only [Complex.coe_smul] using h.smul (a := fun _ => ((2 : ℝ) : ℂ))
    (norm_nonneg _) (.of_forall fun _ => le_rfl)

/-- Leibniz for the two experiments. l bounds all three possible
products of a differentiated weight with the other factor's weight. -/
theorem ScaleJet.mul (h : ScaleJet E s k a b U V) (g : ScaleJet E s k r q U' V')
    (h₁ : b * r ≤ᶠ[atTop] l) (h₂ : a * q ≤ᶠ[atTop] l) (h₃ : b * q ≤ᶠ[atTop] l) :
    ScaleJet E s k (a*r) l (fun n t => U n t * U' n t) (fun n t => V n t * V' n t) := by
  refine ⟨h.rate, ?_, ?_⟩
  · filter_upwards [h.strong,g.strong] with n hA hB
    exact ⟨fun {_ _} ht => hA.1 (hB.1 ht),fun {_ _} ht => hA.2 (hB.2 ht)⟩
  intro p u v hp
  obtain ⟨d,e,y,z,hv,hd,hy,hg⟩ := g.expand hp
  obtain ⟨d₀,e₀,y₀,z₀,hv₀,hd₀,hy₀,ht₀⟩ := h.expand hv
  obtain ⟨d₁,e₁,_,_,hv₁,hd₁,_,ht₁⟩ := h.expand hd
  obtain ⟨_,_,_,_,hv₂,_⟩ := h.expand hy
  have hFirst {f : ℕ → ℝ} (hf : f ≤ᶠ[atTop] l) : k * (f*p) ≤ᶠ[atTop] k * (l*p) := by
    filter_upwards [h.rate,hf,hp.actual.1] with n hk hn hn'
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hn') hk
  have hSecond {f : ℕ → ℝ} (hf : f ≤ᶠ[atTop] l) :
      k * (k * (f*p)) ≤ᶠ[atTop] k * (k * (l*p)) := by
    filter_upwards [h.rate,hFirst hf] with n hk hn
    exact mul_le_mul_of_nonneg_left hn hk
  rw [← mul_assoc a r] at hv₀
  rw [← mul_assoc b r] at hd₀ hy₀
  rw [mul_left_comm a k, ← mul_assoc a q] at hv₁
  rw [mul_left_comm b k, ← mul_assoc b q] at hd₁
  rw [mul_left_comm a k, mul_left_comm a k, ← mul_assoc a q] at hv₂
  refine ⟨_,_,_,_,hv₀,(hd₀.mono (hFirst h₁)).add (hv₁.mono (hFirst h₂)),
    ((hy₀.mono (hSecond h₁)).add (double_pair (hd₁.mono (hSecond h₃)))).add
      (hv₂.mono (hSecond h₂)),?_⟩
  filter_upwards [h.strong,hg,ht₀,ht₁] with n hA hB ha hb
  exact ⟨hB.1.comp hA.1 ha.1 hb.1, hB.2.comp hA.2 ha.2 hb.2⟩

theorem ScaleJet.product (h : ScaleJet E s k a a U V) (g : ScaleJet E s k r r U' V') :
    ScaleJet E s k (a*r) (a*r) (fun n t => U n t * U' n t) (fun n t => V n t * V' n t) :=
  h.mul g .rfl .rfl .rfl

theorem ScaleJet.marks (h : ScaleJet E s k 1 s.probe U V)
    (g : ScaleJet E s k 1 s.probe U' V') :
    ScaleJet E s k 1 s.probe (fun n t => U n t * U' n t) (fun n t => V n t * V' n t) := by
  have hsq : s.probe * s.probe ≤ᶠ[atTop] s.probe :=
    s.probe_bounds.mono fun _ hn => mul_le_of_le_one_right hn.1 hn.2
  simpa only [one_mul] using h.mul g (by rw [mul_one])
    (by rw [one_mul]) hsq

end QG.Scalar.Fields
