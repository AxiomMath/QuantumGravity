import QG.Scalar.Scattering.PhaseSpace.Spectator
import QG.Scalar.Scattering.PhaseSpace.ShellMarginals
import QG.Scalar.Scattering.Collision.Generators.LiftSymmetry

/-! Sector support of the exact finite-count lift. All statements apply to the
specified a.e. representatives of the Fock sections. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {r s n : ℕ}

theorem lifted_zero_wave (p : Packets x) (M : BlockLaw) (u v : x.H.E)
    (h : x.F.wave (r+n) u =ᵐ[volume] 0 ∨ x.F.wave (s+n) v =ᵐ[volume] 0) :
    lifted p M r s n u v = 0 := by
  unfold lifted
  split
  · rename_i he
    have hμ := p.coarea r s he.1 he.2
    obtain ⟨hL, hR⟩ := ae_shell_projections hμ (local_marginals hμ)
    suffices (∑ i : Spins n, ∫ k, ∫ z, contraction (M r s)
        (spectator x u k i) (spectator x v k i) z ∂p.measure r s) = 0 by
      rw [this, mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    apply integral_eq_zero_of_ae
    rcases h with h | h
    · filter_upwards [spectator_ae_zero u h i] with k hk
      apply integral_eq_zero_of_ae
      filter_upwards [hL.ae hk] with z hz
      simp [contraction, hz]
    · filter_upwards [spectator_ae_zero v h i] with k hk
      apply integral_eq_zero_of_ae
      filter_upwards [hR.ae hk] with z hz
      simp [contraction, hz]
  · rfl

theorem liftElement_inject (p : Packets x) (M : BlockLaw) (N : ℕ)
    (hr : r ≤ N) (hs : s ≤ N) {u : Sector r} {v : Sector s}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) :
    liftElement p M N (p.inject r u) (p.inject s v) =
      ∑ n ∈ Finset.range (min r s + 1), lifted p M (r-n) (s-n) n (p.inject r u) (p.inject s v) := by
  unfold liftElement
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr (by omega))]
  · rw [Finset.sum_eq_single_of_mem s (Finset.mem_range.mpr (by omega))]
    intro b _ hbs
    refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.mp hi
    exact lifted_zero_wave p M _ _ (.inr (p.others s v hv _ (by omega)))
  intro a _ har
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun i hi => ?_
  have := Finset.mem_range.mp hi
  exact lifted_zero_wave p M _ _ (.inl (p.others r u hu _ (by omega)))

theorem lifted_zero_block (p : Packets x) (M : BlockLaw) (r s n : ℕ)
    (u v : x.H.E) (h : M r s = 0) : lifted p M r s n u v = 0 := by
  simp [lifted, contraction, h]

theorem ordinaryScale_low_count (p : Packets x) (A : CollisionData)
    (d N : ℕ) (h : 2 * N < d) (u v : x.H.E) (t : ℝ) :
    liftElement p (ordinaryScale c A d t) N u v = 0 := by
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb =>
    Finset.sum_eq_zero fun n _ => ?_
  apply lifted_zero_block
  have := Finset.mem_range.mp ha
  have := Finset.mem_range.mp hb
  have hn : a - n + (b - n) ≠ d := by omega
  funext k l i j
  exact ite_eq_right hn

end QG.Scalar.Scattering
