import QG.Scalar.Scattering.LateTime.Angles.LateDensityLine
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedExitReality
import QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise

/-! The boost into the rest frame and the adjoint of the boost out of
that frame act on opposite sides of the same physical radial box. -/

noncomputable section
open Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise
open private fixedTotalSpinCoeff_real from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedExitReality

set_option maxHeartbeats 650000 in
theorem late_incoming_spin (c : Constants) (ϑ : Cutoff) (m : ℕ) :
    ∃ b : ℕ, ∃ K ≥ (0 : ℝ), ∀ {n : ℕ} {k : Shell n} {v : Space3} {q : Shell (2+m)},
    total q = (1,0) → (∀ i, q i ≠ 0) →
    ∀ {δ D : ℝ} {f : ℝ → ℂ}, δ ∈ Ioc (0 : ℝ) 1 →
    LateRadialLine ϑ k v q δ D f → ∀ i j : Spins (2+m),
    LateRadialLine ϑ k v q δ (2*(K/δ^b)*D) (fun y =>
      let P := momentumAt ϑ v y
      let p := shellAt q (massAt ϑ y) P
      (∏ l, componentTransport (rest P) (p l) (j l) (i l)) * f y) := by
  obtain ⟨C,hC,hs⟩ := late_shell_jet c ϑ (2+m)
  obtain ⟨b,K,hK,hspin⟩ := late_line_spin m hC
  refine ⟨b,K,hK,?_⟩
  intro n k v q hq hne δ D f hδ hf i j
  obtain ⟨hP,_,_,_,hdP⟩ := hs (-v) q hq hne
  obtain ⟨_,hp,_,hn,hd⟩ := hs v q hq hne
  let p := fun y => shellAt q (massAt ϑ y) (momentumAt ϑ v y)
  have he (y : ℝ) : (momentumAt ϑ (-v) y).1 = (momentumAt ϑ v y).1 := by
    simp only [momentumAt,norm_neg]
  have h := hspin hδ hf (momentumAt ϑ (-v)) p hP hp (momentumAt_future ϑ (-v)) hn
  have ht (y : ℝ) : boostTo (momentumAt ϑ (-v) y) = rest (momentumAt ϑ v y) := by
    simp only [momentumAt,norm_neg,rest]
  simp only [fixedTotalSpinCoeff,ht] at h
  apply h _ j i
  intro y hy
  obtain ⟨_,hE,hm,hleg⟩ := hf.support y hy
  have he' := (he y).le.trans hE
  refine ⟨he',by rwa [invariantMass_momentumAt],fun l => ?_,
    (hdP y he').1,(hd y hE).2.1⟩
  have hu : (total (p y)).1 ≤ 1 := by
    rw [show total (p y) = _ from total_shellAt_momentumAt ϑ q hq v y]
    exact hE
  exact ⟨(half_le_self hδ.1.le).trans (hleg l),(shell_leg_norm_le_total (p y) l).trans hu⟩

set_option maxHeartbeats 650000 in
theorem late_outgoing_spin (c : Constants) (ϑ : Cutoff) (m : ℕ) :
    ∃ b : ℕ, ∃ K ≥ (0 : ℝ), ∀ {n : ℕ} {k : Shell n} {v : Space3} {q : Shell (2+m)},
    total q = (1,0) → (∀ i, q i ≠ 0) →
    ∀ {δ D : ℝ} {f : ℝ → ℂ}, δ ∈ Ioc (0 : ℝ) 1 →
    LateRadialLine ϑ k v q δ D f → ∀ i j : Spins (2+m),
    LateRadialLine ϑ k v q δ (2*(K/δ^b)*D) (fun y =>
      star (fixedTotalSpinCoeff (momentumAt ϑ v y) q i j) * f y) := by
  obtain ⟨C,hC,hs⟩ := late_shell_jet c ϑ (2+m)
  obtain ⟨b,K,hK,hspin⟩ := late_line_spin m hC
  refine ⟨b,K,hK,?_⟩
  intro n k v q hq hne δ D f hδ hf i j
  obtain ⟨hP,_,_,_,hd⟩ := hs v q hq hne
  have hr (P : Four) : star (fixedTotalSpinCoeff P q i j) = fixedTotalSpinCoeff P q i j :=
    fixedTotalSpinCoeff_real P q i j
  simp only [hr]
  apply hspin hδ hf (momentumAt ϑ v) (fun _ => q) hP contDiff_const
    (momentumAt_future ϑ v) (fun _ => hne) _ i j
  intro y hy
  obtain ⟨_,hE,hm,hleg⟩ := hf.support y hy
  refine ⟨hE,by rwa [invariantMass_momentumAt],fun l => ?_,(hd y hE).1,by simpa using hC⟩
  have hu := shell_leg_norm_le_total q l
  rw [hq] at hu
  exact ⟨(div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by
    rw [mul_comm]
    exact (hleg l).trans ((hd y hE).2.2.2.2 l)),hu⟩

end QG.Scalar.Scattering
