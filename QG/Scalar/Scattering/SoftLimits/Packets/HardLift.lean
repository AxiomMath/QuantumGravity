import QG.Scalar.Scattering.Collision.Generators.FiniteLift
import QG.Scalar.Scattering.SoftLimits.Packets.HardCartesian
import QG.Scalar.Scattering.Clustering.NoSpectators
import QG.Scalar.Scattering.SoftLimits.Packets.SharedLeg
import QG.Scalar.Scattering.PhaseSpace.SpectatorSupport

/-! Positive spectator counts give exactly zero on hard supports. The
zero-spectator term has unit lift coefficient in physical coordinates. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {r s n : ℕ}

theorem lifted_hard_zero (p : Packets x) (M : BlockLaw) (hn : 0 < n)
    {P : Set (Shell (r+n))} {Q : Set (Shell (s+n))} (h : Hard P Q)
    {u : Sector (r+n)} {v : Sector (s+n)} (hu : supported P u) (hv : supported Q v) :
    lifted p M r s n (p.inject (r+n) u) (p.inject (s+n) v) = 0 := by
  unfold lifted
  split
  · rename_i he
    have hμ := p.coarea r s he.1 he.2
    obtain ⟨hL, hR⟩ := ae_shell_projections hμ (local_marginals hμ)
    obtain ⟨hc, hd⟩ := hard_cartesian c h hu hv
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i _
    apply integral_eq_zero_of_ae
    filter_upwards [spectator_support (r := r) p hu hc i, spectator_support (r := s) p hv hd i]
      with k hleft hright
    apply integral_eq_zero_of_ae
    filter_upwards [hμ.1, hL.ae hleft, hR.ae hright] with z hz hp hq
    by_cases h₁ : spectator x (p.inject (r+n) u) k i z.1 = 0
    · simp [contraction, h₁]
    by_cases h₂ : spectator x (p.inject (s+n) v) k i z.2 = 0
    · simp [contraction, h₂]
    obtain ⟨σ, hσ⟩ := hp h₁
    obtain ⟨τ, hτ⟩ := hq h₂
    exact (shared_spectator_excluded he.1 he.2 hn h z.1 z.2 (c.hbar • k) hz.2.2 σ τ hσ hτ).elim
  · rfl

private theorem lifted_hard_zero_of_eq (p : Packets x) (M : BlockLaw) (hn : 0 < n)
    {a b : ℕ} (hra : r+n = a) (hsb : s+n = b)
    {P : Set (Shell a)} {Q : Set (Shell b)} (h : Hard P Q)
    {u : Sector a} {v : Sector b} (hu : supported P u) (hv : supported Q v) :
    lifted p M r s n (p.inject a u) (p.inject b v) = 0 := by
  subst a b
  exact lifted_hard_zero p M hn h hu hv

theorem liftElement_hard (p : Packets x) (M : BlockLaw) (hr : 2 ≤ r) (hs : 2 ≤ s)
    {N : ℕ} (hrN : r ≤ N) (hsN : s ≤ N)
    {P : Set (Shell r)} {Q : Set (Shell s)} (h : Hard P Q)
    {u : Sector r} {v : Sector s} (hu : supported P u) (hv : supported Q v) :
    liftElement p M N (p.inject r u) (p.inject s v) =
      ∫ z, contraction (M r s) (symmetrize u) (symmetrize v) z ∂p.measure r s := by
  obtain ⟨hc, hd⟩ := hard_cartesian c h hu hv
  rw [liftElement_inject p M N hrN hsN hc hd,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · exact lifted_no_spectators p M hr hs hc hd
  intro n hn hn₀
  have := Finset.mem_range.mp hn
  exact lifted_hard_zero_of_eq p M (by omega) (by omega) (by omega) h hu hv

theorem generator_hard {p : Packets x} {A : CollisionData} {full : Bool}
    (g : GeneratorLaw p A full) (hr : 2 ≤ r) (hs : 2 ≤ s)
    {P : Set (Shell r)} {Q : Set (Shell s)} (h : Hard P Q)
    {u : Sector r} {v : Sector s} (hu : supported P u) (hv : supported Q v) :
    ∃ y, Graph x.K.operator (p.inject r u) y ∧
      ⟪p.inject s v, y⟫_ℂ = ∫ z, contraction (prescribedBlock A c full r s)
        (symmetrize u) (symmetrize v) z ∂p.measure r s := by
  obtain ⟨hc, hd⟩ := hard_cartesian c h hu hv
  have huc := inject_in_core p h.1 hu hc
  have hy := g.1 huc
  refine ⟨_, ⟨hy, rfl⟩, ?_⟩
  obtain ⟨_, D, huD, _⟩ := huc
  obtain ⟨_, E, hvE, _⟩ := inject_in_core p h.2.1 hv hd
  have h₁ := (boundedEnergy_iff (max D E) (p.inject r u)).mpr fun n =>
    ((boundedEnergy_iff D _).mp huD n).mono fun _ hk hgt => hk ((le_max_left D E).trans_lt hgt)
  have h₂ := (boundedEnergy_iff (max D E) (p.inject s v)).mpr fun n =>
    ((boundedEnergy_iff E _).mp hvE n).mono fun _ hk hgt => hk ((le_max_right D E).trans_lt hgt)
  have h₃ := (finiteCount_iff (max r s) (p.inject r u)).mpr fun m hm => p.others _ _ hc m (by omega)
  have h₄ := (finiteCount_iff (max r s) (p.inject s v)).mpr fun m hm => p.others _ _ hd m (by omega)
  exact (g.2.1 _ _ _ _ _ h₁ h₂ h₃ h₄ ⟨hy, rfl⟩).trans
    (liftElement_hard p _ hr hs (le_max_left _ _) (le_max_right _ _) h hu hv)

end QG.Scalar.Scattering
