import QG.Scalar.Scattering.LateTime.Angles.LateAngularLegs
import QG.Scalar.Scattering.LateTime.Angles.LateBoxSpin

/-! A physical angular integrand on a moving shell. Both spin pulls
are finite. The input is weighted by the incoming half density and
the rest row carries the compensating active mass power. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands

def lateAngularLine (ϑ : Cutoff) {m l : ℕ} (K : KernelRS (2+m) (2+l))
    (p : Shell (2+m)) (q : Shell (2+l)) (i : Spins (2+m)) (j : Spins (2+l))
    (v : Space3) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  let M := massAt ϑ y
  let P := momentumAt ϑ v y
  ((M^(m+l) : ℝ) : ℂ) * K (shellAt p M P) (shellAt q M P) i j * f y

private theorem late_spin_product_price (a b : ℕ) (κ I J δ G D r s : ℝ) :
    r * (s * (2*(J/(κ*δ^9)^b)*(2*(I/δ^a)*(2*G*D)))) =
      (8*r*s*J*I/κ^b)*D/δ^(a+9*b)*G := by
  rw [mul_pow,← pow_mul,pow_add]
  ring

set_option maxHeartbeats 1100000 in
theorem late_angular_line (A : CollisionData) (c : Constants) (ϑ : Cutoff)
    (hR : A.Rs ≤ 1/2) (m l : ℕ) :
    ∃ κ ∈ Ioc (0 : ℝ) 1, ∃ b : ℕ, ∃ C ≥ (0 : ℝ),
    ∀ (d : Data) (t : ℕ), let K := ActiveBands.block d A c t (2+m) (2+l)
    ∀ {n : ℕ} {k : Shell n} {v : Space3} {p : Shell (2+m)} {q : Shell (2+l)},
    total p = (1,0) → total q = (1,0) → (∀ a, p a ≠ 0) → (∀ a, q a ≠ 0) →
    OffPairPoles (2+m) (2+l) p q →
    ∀ {δ e D G : ℝ} {f : ℝ → ℂ}, δ ∈ Ioc (0 : ℝ) 1 → 0 ≤ G →
    LateRadialLine ϑ k v p δ D f → (∀ y, f y ≠ 0 → massAt ϑ y ≤ e) →
    (∀ i j, LateRestJet δ e G (lateRestCurve K p q i j)) → ∀ i j,
    LateRadialLine ϑ k v q (κ*δ^9) (C*D/δ^b*G) (lateAngularLine ϑ K p q i j v f) := by
  obtain ⟨κ,hκ,hle⟩ := late_angular_legs A c hR
  obtain ⟨a,I,hI,hi⟩ := late_incoming_spin c ϑ m
  obtain ⟨b,J,hJ,hj⟩ := late_incoming_spin c ϑ l
  let C := 8 * (Fintype.card (Spins (2+m)) : ℝ) * Fintype.card (Spins (2+l)) * J * I / κ^b
  have hk := hκ.1
  refine ⟨κ,hκ,a+9*b,C,by unfold C; positivity,?_⟩
  intro d t K n k v p q hp hq hn hn' ho δ e D G f hδ hG hf he hg i j
  have hδ' := late_output_floor_le hκ hδ
  have hη : κ*δ^9 ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos hk (pow_pos hδ.1 _),hδ'.trans hδ.2⟩
  let g (u : Spins (2+m)) (z : Spins (2+l)) (y : ℝ) :=
    lateRestCurve K p q u z (Real.log ϑ.massUnit + y) * f y
  let X {r : ℕ} (w : Shell r) (s t : Spins r) (y : ℝ) :=
    lateRestSpin (momentumAt ϑ v y) (shellAt w (massAt ϑ y) (momentumAt ϑ v y)) s t
  have hslot (u : Spins (2+m)) (z : Spins (2+l)) :
      LateRadialLine ϑ k v q (κ*δ^9) (2*(J/(κ*δ^9)^b)*(2*(I/δ^a)*(2*G*D)))
        (fun y => X q j z y * (X p i u y * g u z y)) := by
    have h₁ : LateRadialLine ϑ k v p δ (2*G*D) (g u z) :=
      hf.rest_mul hG (hg u z) he
    have h₂ : LateRadialLine ϑ k v p δ (2*(I/δ^a)*(2*G*D))
        (fun y => X p i u y * g u z y) := hi hp hn hδ h₁ u i
    apply hj hq hn' hη _ z j
    refine (h₂.weaken hδ' le_rfl).change_active ?_
    intro y hy r
    obtain ⟨_,hE,hm,_⟩ := h₂.support y hy
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.1.le hm _) hk.le).trans
      (hle d t hp hq u z ϑ v y hE (left_ne_zero_of_mul (right_ne_zero_of_mul hy)) r)
  have h := LateRadialLine.sum (fun u => LateRadialLine.sum (hslot u))
  rw [late_spin_product_price] at h
  have hr : lateAngularLine ϑ K p q i j v f =
      fun y => ∑ u, ∑ z, X q j z y * (X p i u y * g u z y) :=
    funext fun y => late_rest_curve d A c t hp hq hn hn' ho i j ϑ v y (f y)
  rw [hr]
  exact h

end QG.Scalar.Scattering
