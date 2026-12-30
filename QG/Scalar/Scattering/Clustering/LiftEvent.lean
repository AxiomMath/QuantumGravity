import QG.Scalar.Scattering.Collision.Generators.Core
import QG.Scalar.Scattering.SoftLimits.Packets.SharedLeg
import QG.Scalar.Scattering.PhaseSpace.Spectator
import QG.Scalar.Scattering.PhaseSpace.ShellMarginals

/-! Measurable charge projections through the finite spectator lift. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel

/-- Charge projection cuts a spectator slice by the total active and spectator momentum. -/
theorem spectator_event {c : Constants} {x : Realized c} {r n : ℕ}
    {U : Set Four} (hU : MeasurableSet U) (u : x.H.E) (i : Spins n) :
    ∀ᵐ k : Shell n ∂volume, ∀ᵐ q : Shell r ∂volume,
      spectator (r := r) x (x.F.charge.P U u) k i q =
        if total q + freeTotal c.hbar k ∈ U then spectator (r := r) x u k i q else 0 := by
  let cut (z : Shell (r + n)) : Prop :=
    x.F.wave (r + n) (x.F.charge.P U u) z =
      if freeTotal c.hbar z ∈ U then x.F.wave (r + n) u z else 0
  have hwave : ∀ᵐ z : Shell (r + n) ∂volume, cut z := x.F.particles U hU (r + n) u
  have hprod : ∀ᵐ z : Shell r × Shell n ∂(volume : Measure (Shell r)).prod volume,
      cut (Fin.append z.1 z.2) :=
    (fin_append_volume_preserving (V := Space3) r n).quasiMeasurePreserving.ae hwave
  have hswap : MeasurePreserving (Prod.swap : Shell n × Shell r → Shell r × Shell n)
      ((volume : Measure (Shell n)).prod volume) ((volume : Measure (Shell r)).prod volume) :=
    Measure.measurePreserving_swap
  refine (Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hprod)).mono fun k hk => ?_
  have hdilated := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell r))
    (inv_ne_zero c.quantum.ne')).ae hk
  filter_upwards [hdilated] with q hq
  have happend : c.hbar • Fin.append (c.hbar⁻¹ • q) k = Fin.append q (c.hbar • k) := by
    funext a
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a
    · simp only [Pi.smul_apply, Fin.append_left, smul_smul, mul_inv_cancel₀ c.quantum.ne',
        one_smul]
    · simp only [Pi.smul_apply, Fin.append_right]
  have htotal : freeTotal c.hbar (Fin.append (c.hbar⁻¹ • q) k) =
      total q + freeTotal c.hbar k := by
    rw [freeTotal_eq_total c (Fin.append _ _), happend, total_append, ← freeTotal_eq_total c k]
  change cut (Fin.append (c.hbar⁻¹ • q) k) at hq
  dsimp only [cut] at hq
  rw [htotal] at hq
  by_cases hmem : total q + freeTotal c.hbar k ∈ U
  · rw [ite_eq_left hmem] at hq ⊢
    funext j
    exact congrArg (fun f : Spins (r + n) → ℂ => (jac c q : ℂ) * f (Fin.append j i)) hq
  · rw [ite_eq_right hmem] at hq ⊢
    funext j
    change (jac c q : ℂ) * x.F.wave (r + n) (x.F.charge.P U u)
      (Fin.append (c.hbar⁻¹ • q) k) (Fin.append j i) = 0
    rw [hq]
    exact mul_zero _

private theorem lifted_event {c : Constants} {x : Realized c} (p : Packets x)
    (M : BlockLaw) (r s n : ℕ) {U : Set Four} (hU : MeasurableSet U) (u v : x.H.E) :
    lifted p M r s n (x.F.charge.P U u) v = lifted p M r s n u (x.F.charge.P U v) := by
  by_cases h : 2 ≤ r ∧ 2 ≤ s
  · simp only [lifted, ite_eq_left h]
    congr 1
    have hμ := p.coarea r s h.1 h.2
    obtain ⟨hL, hR⟩ := ae_shell_projections hμ (local_marginals hμ)
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [spectator_event (r := r) hU u i, spectator_event (r := s) hU v i]
      with k hleft hright
    apply integral_congr_ae
    filter_upwards [hμ.1, hL.ae hleft, hR.ae hright] with z hz hp hq
    rw [← hz.2.2] at hq
    by_cases hmem : total z.1 + freeTotal c.hbar k ∈ U <;>
      simp [contraction, hp, hq, hmem]
  · simp only [lifted, ite_eq_right h]

/-- Conservation moves a measurable charge projection between the slots of the finite lift. -/
theorem liftElement_event {c : Constants} {x : Realized c} (p : Packets x)
    (M : BlockLaw) (N : ℕ) {U : Set Four} (hU : MeasurableSet U) (u v : x.H.E) :
    liftElement p M N (x.F.charge.P U u) v = liftElement p M N u (x.F.charge.P U v) := by
  unfold liftElement
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact Finset.sum_congr rfl fun n _ => lifted_event p M (a - n) (b - n) n hU u v

end QG.Scalar.Scattering
