import QG.Scalar.Fields.Flight.Ward.FlightFrameWardExpansion

/-! After clearing one power of the radius, the entire Ward
reading is a finite sum of smooth weighted physical moments.
The scalar mode costs are independent of the cut parameters. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192


variable {ι : Type} {D : FlightFrameWardField ι}
  {f g : ι → ModeIndex → Label → QuotientPoint → ℝ}

inductive FlightFrameWardSum (D : FlightFrameWardField ι) :
    (ι → ModeIndex → Label → QuotientPoint → ℝ) → Prop where
  | zero : FlightFrameWardSum D (fun _ _ _ _ => 0)
  | entry {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {K : Set E} (hK : IsCompact K) (p : ι → ModeIndex → E) (hp : ∀ i j, p i j ∈ K)
      (g : E × QuotientPoint × Space3 → ℝ)
      (hg : ∀ x ∈ K, ∀ q ∈ D.U, ∀ n, ContDiffAt ℝ ∞ g (x,q,n))
      (l : Option (Index × Index)) (a : Option ScalarModel.Four) (d : Option (Axis × Option Axis))
      (A : ModeIndex → ℝ) (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
      (hA : ∀ j, |A j| ≤ C * (1+(j.degree:ℝ))^m) :
      FlightFrameWardSum D (fun i j w q => A j * ∫ n : Angle,
        g (p i j,q,n.val) *
          flightFrameWardEntry (D.field (D.mark i) w) l a (D.point (D.mark i,q,n.val)) *
          flightFrameWardHarmonic j d n.val ∂solid)
  | add {f g : ι → ModeIndex → Label → QuotientPoint → ℝ}
      (hf : FlightFrameWardSum D f) (hg : FlightFrameWardSum D g) :
      FlightFrameWardSum D (fun i j w q => f i j w q + g i j w q)

namespace FlightFrameWardSum

theorem scale (hf : FlightFrameWardSum D f)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (p : ι → ModeIndex → E) (hp : ∀ i j, p i j ∈ K)
    (g : E × QuotientPoint → ℝ) (hg : ∀ x ∈ K, ∀ q ∈ D.U, ContDiffAt ℝ ∞ g (x,q)) :
    FlightFrameWardSum D (fun i j w q => g (p i j,q) * f i j w q) := by
  induction hf with
  | zero => simpa only [mul_zero] using (FlightFrameWardSum.zero (D := D))
  | @entry F _ _ S hS s hs u hu l a d A m C hC hA =>
    let b (x : (E × F) × QuotientPoint × Space3) := g (x.1.1,x.2.1) * u (x.1.2,x.2)
    have hb (x) (hx : x ∈ K ×ˢ S) (q) (hq : q ∈ D.U) (n) :
        ContDiffAt ℝ ∞ b (x,q,n) :=
      ((hg _ hx.1 q hq).comp (f := fun z : (E × F) × QuotientPoint × Space3 =>
        (z.1.1,z.2.1)) (x,q,n) (contDiffAt_fst.fst.prodMk contDiffAt_snd.fst)).mul
      ((hu _ hx.2 q hq n).comp (f := fun z : (E × F) × QuotientPoint × Space3 =>
        (z.1.2,z.2)) (x,q,n) (contDiffAt_fst.snd.prodMk contDiffAt_snd))
    have H := FlightFrameWardSum.entry (D := D) (hK.prod hS) (fun i j => (p i j,s i j))
      (fun i j => ⟨hp i j,hs i j⟩) b hb l a d A m hC hA
    simp only [b,mul_assoc (g _),integral_const_mul] at H
    simpa only [mul_left_comm (g _)] using H
  | add _ _ ih jh =>
    simp only [mul_add]
    exact ih.add jh

theorem mode (hf : FlightFrameWardSum D f) (g : ModeIndex → ℝ)
    (k : ℕ) {B : ℝ} (hB : 0 ≤ B) (hg : ∀ j, |g j| ≤ B * (1+(j.degree:ℝ))^k) :
    FlightFrameWardSum D (fun i j w q => g j * f i j w q) := by
  induction hf with
  | zero => simpa only [mul_zero] using (FlightFrameWardSum.zero (D := D))
  | @entry F _ _ S hS s hs u hu l a d A m C hC hA =>
    have h (j) : |g j * A j| ≤ B*C * (1+(j.degree:ℝ))^(k+m) := by
      rw [abs_mul,pow_add,mul_mul_mul_comm B C]
      exact mul_le_mul (hg _) (hA _) (abs_nonneg _) (by positivity)
    simpa only [mul_assoc (g _) (A _)] using
      (FlightFrameWardSum.entry (D := D) hS s hs u hu l a d
        (fun j => g j * A j) (k+m) (mul_nonneg hB hC) h)
  | add _ _ ih jh =>
    simp only [mul_add]
    exact ih.add jh

theorem radius (hf : FlightFrameWardSum D f) (k : ℕ) :
    FlightFrameWardSum D (fun i j w q => q.2^k * f i j w q) :=
  hf.scale D.compact (fun i _ => D.mark i) (fun i _ => D.site i)
    (fun p => p.2.2^k) (fun _ _ _ _ => contDiffAt_snd.snd.pow k)

end FlightFrameWardSum

end QG.Scalar.Fields
