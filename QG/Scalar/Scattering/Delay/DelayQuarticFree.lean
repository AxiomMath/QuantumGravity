import QG.Scalar.Scattering.Delay.DelayMaskedQuartic

/-! Exact free-time covariance with physical momenta and arbitrary spectators. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Recognition

variable {c : Constants} {x : Realized c}

private theorem delay_free_spectator {r n : ℕ} (t : ℝ) (u : x.H.E) (i : Spins n) :
    ∀ᵐ k : Shell n ∂volume, ∀ᵐ q : Shell r ∂volume,
      spectator (r := r) x (x.F.free t u) k i q =
        forward c.hbar t (total q + freeTotal c.hbar k).1 • spectator (r := r) x u k i q := by
  have h := fock_energy_bounded_wave x.F (forwardBB c.hbar t) (r + n) u
  change ∀ᵐ z ∂volume, x.F.wave (r + n) (x.F.free t u) z =
    forward c.hbar t (freeTotal c.hbar z).1 • x.F.wave (r + n) u z at h
  have h₁ := (fin_append_volume_preserving (V := Space3) r n).quasiMeasurePreserving.ae h
  have hswap : MeasurePreserving (Prod.swap : Shell n × Shell r → Shell r × Shell n)
      ((volume : Measure (Shell n)).prod volume) ((volume : Measure (Shell r)).prod volume) :=
    Measure.measurePreserving_swap
  filter_upwards [Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae h₁)] with k hk
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Shell r))
    (inv_ne_zero c.quantum.ne')).ae hk] with q hq
  have htotal : freeTotal c.hbar (Fin.append (c.hbar⁻¹ • q) k) =
      total q + freeTotal c.hbar k := by
    have happend : c.hbar • Fin.append (c.hbar⁻¹ • q) k = Fin.append q (c.hbar • k) := by
      funext a
      refine Fin.addCases (fun j => ?_) (fun j => ?_) a
      · simp only [Pi.smul_apply, Fin.append_left, smul_smul, mul_inv_cancel₀ c.quantum.ne',
          one_smul]
      · simp only [Pi.smul_apply, Fin.append_right]
    rw [freeTotal_eq_total c (Fin.append _ _), happend, total_append, ← freeTotal_eq_total c k]
  funext a
  change (jac c q : ℂ) * x.F.wave (r + n) (x.F.free t u)
      (Fin.append (c.hbar⁻¹ • q) k) (Fin.append a i) = _
  change x.F.wave (r + n) (x.F.free t u) (Fin.append (c.hbar⁻¹ • q) k) = _ at hq
  have hq' : x.F.wave (r + n) (x.F.free t u) (Fin.append (c.hbar⁻¹ • q) k) =
      forward c.hbar t (freeTotal c.hbar (Fin.append (c.hbar⁻¹ • q) k)).1 •
        x.F.wave (r + n) u (Fin.append (c.hbar⁻¹ • q) k) := hq
  rw [hq', htotal, Pi.smul_apply, smul_eq_mul]
  change _ = forward c.hbar t (total q + freeTotal c.hbar k).1 *
    ((jac c q : ℂ) * x.F.wave (r + n) u (Fin.append (c.hbar⁻¹ • q) k) (Fin.append a i))
  ring

private theorem delay_forward_unit (hbar t e : ℝ) :
    conj (forward hbar t e) * forward hbar t e = 1 := by
  have h : star (forward hbar t) * forward hbar t = 1 := by
    rw [forwardWave, ← waveNeg, ← waveAdd, neg_add_cancel, waveZero]
  exact congrFun h e

private theorem delay_lifted_free (p : Packets x) (M : BlockLaw) (r s n : ℕ)
    (t : ℝ) (u v : x.H.E) :
    lifted p M r s n (x.F.free t u) (x.F.free t v) = lifted p M r s n u v := by
  by_cases h : 2 ≤ r ∧ 2 ≤ s
  · simp only [lifted, ite_eq_left h]
    congr 1
    have hμ := p.coarea r s h.1 h.2
    obtain ⟨hL, hR⟩ := ae_shell_projections hμ (local_marginals hμ)
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [delay_free_spectator (r := r) t u i, delay_free_spectator (r := s) t v i]
      with k hu hv
    apply integral_congr_ae
    filter_upwards [hμ.1, hL.ae hu, hR.ae hv] with z hz hleft hright
    rw [← hz.2.2] at hright
    simp only [contraction, hleft, hright, Pi.smul_apply, smul_eq_mul, map_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [show conj (forward c.hbar t (total z.1 + freeTotal c.hbar k).1) *
        conj (spectator x v k i z.2 b) * M r s z.1 z.2 a b *
        (forward c.hbar t (total z.1 + freeTotal c.hbar k).1 * spectator x u k i z.1 a) =
        (conj (forward c.hbar t (total z.1 + freeTotal c.hbar k).1) *
          forward c.hbar t (total z.1 + freeTotal c.hbar k).1) *
        (conj (spectator x v k i z.2 b) * M r s z.1 z.2 a b * spectator x u k i z.1 a) by ring,
      delay_forward_unit, one_mul]
  · simp only [lifted, ite_eq_right h]

private theorem delay_number_free_commute (N : Set ℝ) (hN : MeasurableSet N)
    (t : ℝ) (v : x.H.E) :
    x.F.number.P N (x.F.free t v) = x.F.free t (x.F.number.P N v) := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [x.F.count N hN n (x.F.free t v), x.F.count N hN n v,
    fock_energy_bounded_wave x.F (forwardBB c.hbar t) n v,
    fock_energy_bounded_wave x.F (forwardBB c.hbar t) n (x.F.number.P N v)]
    with k hc₁ hc₂ hf₁ hf₂
  change x.F.wave n (x.F.free t v) k = _ at hf₁
  change x.F.wave n (x.F.free t (x.F.number.P N v)) k = _ at hf₂
  rw [hc₁, hf₁, hf₂, hc₂]
  by_cases hn : (n : ℝ) ∈ N <;> simp [hn]

private theorem delay_free_adjoint (t : ℝ) :
    (x.F.free t).adjoint = x.F.free (-t) := by
  rw [Fock.free, Fock.free, boundedAdj x.F.energy (forwardBB _ _)]
  simpa only [neg_neg] using congrArg x.F.energy.bounded (forward_star c.hbar (-t))

private theorem delayMaskedQuartic_free_covariant (p : Packets x) (A : CollisionData)
    (W : Canonical.RadialDelay.Windows) (m : ℕ) (D t : ℝ) (u v : x.H.E) :
    ⟪x.F.free t v, delayMaskedQuartic p A W m D (x.F.free t u)⟫_ℂ =
      ⟪v, delayMaskedQuartic p A W m D u⟫_ℂ := by
  have hcomp (w : x.H.E) :
      collisionCompressionCut x D m (x.F.free t w) =
        x.F.free t (collisionCompressionCut x D m w) := by
    rw [collisionCompressionCut, mul_apply_eq_comp, mul_apply_eq_comp,
      delay_number_free_commute _ measurableSet_Iic,
      delayFreeCommutation_of_energyProjection x measurableSet_Iic]
  simp only [delayMaskedQuartic_inner, hcomp, liftElement, delay_lifted_free]

/-- The bounded masked quartic commutes exactly with free time.
Both phases use the sum of physical active energy and spectator energy. -/
theorem delayMaskedQuartic_free_commute (p : Packets x) (A : CollisionData)
    (W : Canonical.RadialDelay.Windows) (m : ℕ) (D t : ℝ) (u : x.H.E) :
    delayMaskedQuartic p A W m D (x.F.free t u) =
      x.F.free t (delayMaskedQuartic p A W m D u) := by
  refine ext_inner_left ℂ fun v => ?_
  rw [← (x.F.free t).adjoint_inner_left, delay_free_adjoint]
  have h := delayMaskedQuartic_free_covariant p A W m D t u (x.F.free (-t) v)
  rwa [delay_free_cancel] at h

end QG.Scalar.Scattering
