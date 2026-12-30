import QG.Canonical.RadialForms
import QG.Scalar.Scattering.Clustering.NoSpectators
import QG.Scalar.Scattering.SoftLimits.Packets.HardCartesian
import QG.Scalar.Scattering.Collision.Angular.PairHardCoarea
import QG.Scalar.Scattering.SoftLimits.Packets.HardScale
import QG.Scalar.Scattering.PhaseSpace.SpectatorSupport

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private append_empty from QG.Scalar.Scattering.Clustering.NoSpectators

/-- The zero-spectator bare lift vanishes when the kernel vanishes on
conserving pairs from the dilated permuted packet supports. -/
theorem late_lift_zero_of_support {c : Constants} {x : Realized c} (p : Packets x)
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) {U : Set (Shell r)} {V : Set (Shell s)}
    (hard : Hard U V) {u : Sector r} {v : Sector s} (hu : supported U u)
    (hv : supported V v) {a : ℝ} (ha : 0 < a) (K : KernelRS r s)
    (hK : ∀ k ∈ permutedShellSet U, ∀ l ∈ permutedShellSet V, total k = total l →
      ∀ i j, K (a • k) (a • l) i j = 0) :
    RadialForms.lifted x (RadialForms.entry p K) 0 (p.trial a u) (p.trial a v) = 0 := by
  obtain ⟨hOrdU, hOrdV⟩ := hard_cartesian c hard hu hv
  have hSupport {n : ℕ} {P : Set (Shell n)} {f : Sector n}
      (hf : supported P f) (hOrd : Ordered (cartesian c f)) (i : Spins 0) :
      ∀ᵐ k : Shell 0 ∂volume, ∀ᵐ q : Shell n ∂volume,
        spectator (r := n) x (p.trial a f) k i q ≠ 0 →
          ∃ q₀ ∈ permutedShellSet P, a • q₀ = q := by
    have h := spectator_support (r := n) (n := 0) p (supported_rescale hf ha)
      (ordered_rescale c a ha f hOrd) i
    refine h.mono fun k hk => hk.mono fun q hq hne => ?_
    simp only [Nat.add_zero, append_empty] at hq
    obtain ⟨σ, q₀, hq₀, hEq⟩ := hq (by simpa only [Packets.trial] using hne)
    refine ⟨a⁻¹ • q, ⟨σ, ?_⟩, smul_inv_smul₀ ha.ne' q⟩
    change a⁻¹ • (q ∘ σ) ∈ P
    rw [← hEq, inv_smul_smul₀ ha.ne']
    exact hq₀
  have hμ := p.coarea r s hr hs
  obtain ⟨hLeft, hRight⟩ := ae_shell_projections hμ (local_marginals hμ)
  unfold RadialForms.lifted RadialForms.entry
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i _
  apply integral_eq_zero_of_ae
  filter_upwards [hSupport hu hOrdU i, hSupport hv hOrdV i] with b hU hV
  apply integral_eq_zero_of_ae
  filter_upwards [hμ.1, hLeft.ae hU, hRight.ae hV] with z hz hU hV
  by_cases hu₀ : spectator x (p.trial a u) b i z.1 = 0
  · simp [contraction, hu₀]
  by_cases hv₀ : spectator x (p.trial a v) b i z.2 = 0
  · simp [contraction, hv₀]
  obtain ⟨k, hk, hEqK⟩ := hU hu₀
  obtain ⟨l, hl, hEqL⟩ := hV hv₀
  have hTotal : total k = total l := by
    apply smul_right_injective Four ha.ne'
    simpa only [← total_smul a ha.le, hEqK, hEqL] using hz.2.2
  have hZero : ∀ i j, K z.1 z.2 i j = 0 := by
    rw [← hEqK, ← hEqL]
    exact hK k hk l hl hTotal
  simp only [contraction, hZero, mul_zero, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

end QG.Scalar.Scattering
