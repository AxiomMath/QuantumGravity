import QG.Scalar.Scattering.PhaseSpace.Spectator
import QG.Scalar.Scattering.Radial.Injections

/-! Almost-everywhere support of symmetrized packets and spectator slices. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel

/-- A nonzero symmetrized wave has a permutation in the original packet support. -/
theorem symmetrize_support {n : ℕ} {P : Set (Shell n)} {u : Sector n}
    (hu : supported P u) :
    ∀ᵐ q : Shell n ∂volume, symmetrize u q ≠ 0 →
      ∃ σ : Equiv.Perm (Fin n), q ∘ σ ∈ P := by
  classical
  have hout (σ : Equiv.Perm (Fin n)) : ∀ᵐ q : Shell n ∂volume,
      q ∘ σ ∉ P → u (q ∘ σ) = 0 :=
    (Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae hu.2
  filter_upwards [ae_all_iff.mpr hout] with q hq hne
  by_contra hP
  apply hne
  have hzero (σ : Equiv.Perm (Fin n)) : u (q ∘ σ) = 0 :=
    hq σ fun hmem => hP ⟨σ, hmem⟩
  funext i
  simp only [symmetrize, hzero, Pi.zero_apply, Finset.sum_const_zero, zero_div]

/-- A nonzero spectator slice comes from a permutation of the packet's physical momenta. -/
theorem spectator_support {c : Constants} {x : Realized c} (p : Packets x)
    {r n : ℕ} {P : Set (Shell (r+n))} {u : Sector (r+n)}
    (hu : supported P u) (hc : Ordered (cartesian c u)) (i : Spins n) :
    ∀ᵐ k : Shell n ∂volume, ∀ᵐ q : Shell r ∂volume,
      spectator (r := r) x (p.inject (r+n) u) k i q ≠ 0 →
        ∃ σ : Equiv.Perm (Fin (r+n)), (Fin.append q (c.hbar • k)) ∘ σ ∈ P := by
  have hcartesian : supported {z | c.hbar • z ∈ P} (cartesian c u) := by
    refine ⟨hc, ?_⟩
    have hout : ∀ᵐ z : Shell (r + n) ∂volume,
        c.hbar • z ∉ P → u (c.hbar • z) = 0 :=
      (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (r + n)))
        c.quantum.ne').ae hu.2
    filter_upwards [hout] with z hz hP
    funext j
    simp only [cartesian, hz hP, Pi.zero_apply, zero_div]
  have hwave : ∀ᵐ z : Shell (r + n) ∂volume,
      x.F.wave (r + n) (p.inject (r + n) u) z ≠ 0 →
        ∃ σ : Equiv.Perm (Fin (r + n)), c.hbar • (z ∘ σ) ∈ P := by
    filter_upwards [p.same (r + n) u hc, symmetrize_support hcartesian] with z hz hsupport hne
    apply hsupport
    rwa [← hz]
  have hprod : ∀ᵐ z : Shell r × Shell n ∂(volume : Measure (Shell r)).prod volume,
      x.F.wave (r + n) (p.inject (r + n) u) (Fin.append z.1 z.2) ≠ 0 →
        ∃ σ : Equiv.Perm (Fin (r + n)), c.hbar • (Fin.append z.1 z.2 ∘ σ) ∈ P :=
    (fin_append_volume_preserving (V := Space3) r n).quasiMeasurePreserving.ae hwave
  have hswap : MeasurePreserving (Prod.swap : Shell n × Shell r → Shell r × Shell n)
      ((volume : Measure (Shell n)).prod volume) ((volume : Measure (Shell r)).prod volume) :=
    Measure.measurePreserving_swap
  refine (Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hprod)).mono fun k hk => ?_
  have hdilated := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell r))
    (inv_ne_zero c.quantum.ne')).ae hk
  filter_upwards [hdilated] with q hq hne
  have hwave_ne : x.F.wave (r + n) (p.inject (r + n) u)
      (Fin.append (c.hbar⁻¹ • q) k) ≠ 0 := by
    intro hzero
    apply hne
    funext j
    change (jac c q : ℂ) * x.F.wave (r + n) (p.inject (r + n) u)
      (Fin.append (c.hbar⁻¹ • q) k) (Fin.append j i) = 0
    rw [hzero]
    exact mul_zero _
  obtain ⟨σ, hσ⟩ := hq hwave_ne
  have happend : c.hbar • Fin.append (c.hbar⁻¹ • q) k = Fin.append q (c.hbar • k) := by
    funext a
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a
    · simp only [Pi.smul_apply, Fin.append_left, smul_smul, mul_inv_cancel₀ c.quantum.ne',
        one_smul]
    · simp only [Pi.smul_apply, Fin.append_right]
  exact ⟨σ, happend ▸ hσ⟩

end QG.Scalar.Scattering
