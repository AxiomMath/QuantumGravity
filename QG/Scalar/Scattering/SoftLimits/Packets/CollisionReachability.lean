import QG.Scalar.Scattering.Radial.CollisionSupportTransfer
import QG.Scalar.Scattering.Collision.Angular.PairHardCoarea

/-! Compact shell supports for successive conserving blocks. -/

noncomputable section

open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private compact_permutedShellSet from QG.Scalar.Scattering.Collision.Angular.PairHardCoarea

variable {c : Constants} {r s n : ℕ}

private def activeMomenta (c : Constants) (k : Shell (r+n)) : Shell r :=
  fun i => c.hbar • k (Fin.castAdd n i)

private def spectatorMomenta (k : Shell (r+n)) : Shell n :=
  fun j => k (Fin.natAdd r j)

private theorem activeMomenta_continuous (c : Constants) : Continuous (activeMomenta (r := r) (n := n) c) := by
  apply continuous_pi
  intro i
  have hi : Continuous (fun z : Shell (r+n) => z (Fin.castAdd n i)) := continuous_apply _
  exact (continuous_const (y := c.hbar)).smul hi

private theorem spectatorMomenta_continuous : Continuous (spectatorMomenta (r := r) (n := n)) :=
  continuous_pi fun i => continuous_apply (Fin.natAdd r i)

private theorem total_continuous (n : ℕ) : Continuous (total (n := n)) := by
  unfold total nullVec
  fun_prop

/-- Replace the active input momenta by a conserving outgoing shell and
leave the Cartesian spectator momenta in place. The output is then closed
under every permutation of its slots. -/
def reachableShell (c : Constants) (r s n : ℕ) (P : Set (Shell (r+n))) : Set (Shell (s+n)) :=
  permutedShellSet
    ((fun z : Shell (r+n) × Shell s =>
      Fin.append (c.hbar⁻¹ • z.2) (spectatorMomenta z.1)) ''
      {z : Shell (r+n) × Shell s | z.1 ∈ P ∧ total (activeMomenta c z.1) = total z.2})

private theorem permutedShellSet_perm_mem {j : ℕ} (P : Set (Shell j))
    (σ : Equiv.Perm (Fin j)) (q : Shell j) :
    q ∘ σ ∈ permutedShellSet P ↔ q ∈ permutedShellSet P := by
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨τ.trans σ, hτ⟩
  · rintro ⟨τ, hτ⟩
    refine ⟨τ.trans σ.symm, ?_⟩
    convert hτ using 1
    funext i
    simp

theorem reachableShell_perm_mem (P : Set (Shell (r+n))) (σ : Equiv.Perm (Fin (s+n)))
    (q : Shell (s+n)) : q ∘ σ ∈ reachableShell c r s n P ↔ q ∈ reachableShell c r s n P :=
  permutedShellSet_perm_mem _ σ q

theorem reachableShell_intro {P : Set (Shell (r+n))} {a : Shell r} {b : Shell s} {k : Shell n}
    (hab : total a = total b) (ha : Fin.append (c.hbar⁻¹ • a) k ∈ P) :
    Fin.append (c.hbar⁻¹ • b) k ∈ reachableShell c r s n P := by
  have hactive : activeMomenta c (Fin.append (c.hbar⁻¹ • a) k) = a := by
    funext i
    simp [activeMomenta, smul_smul, c.quantum.ne']
  have hspec : spectatorMomenta (Fin.append (c.hbar⁻¹ • a) k) = k := by
    funext i
    simp [spectatorMomenta]
  refine ⟨Equiv.refl _, (Fin.append (c.hbar⁻¹ • a) k, b), ⟨ha, ?_⟩, ?_⟩
  · rw [hactive, hab]
  · simp [hspec]

theorem reachableShell_compact {P : Set (Shell (r+n))} (hP : IsCompact P) :
    IsCompact (reachableShell c r s n P) := by
  let X := Shell (r+n) × Shell s
  let R : Set X := {z | z.1 ∈ P ∧ total (activeMomenta c z.1) = total z.2}
  have hRclosed : IsClosed R := (hP.isClosed.preimage continuous_fst).inter
    (isClosed_eq ((total_continuous r).comp ((activeMomenta_continuous c).comp continuous_fst))
      ((total_continuous s).comp continuous_snd))
  let E (u : Shell (r+n)) := (total (activeMomenta c u)).1
  have hE : Continuous E := continuous_fst.comp ((total_continuous r).comp (activeMomenta_continuous c))
  obtain ⟨D, hD⟩ := hP.bddAbove_image hE.continuousOn
  let M := max D 0
  have hsub : R ⊆ P ×ˢ Metric.closedBall (0 : Shell s) M := by
    rintro ⟨u,b⟩ ⟨hu,hb⟩
    refine ⟨hu, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right D 0)]
    intro i
    have htotal : (∑ j, ‖b j‖) = E u := by
      rw [← show (total b).1 = ∑ j, ‖b j‖ by simp [total, nullVec, Prod.fst_sum], ← hb]
    exact (Finset.single_le_sum (fun j _ => norm_nonneg (b j)) (Finset.mem_univ i)).trans
      (htotal ▸ (hD (mem_image_of_mem E hu)).trans (le_max_left D 0))
  have hR : IsCompact R := (hP.prod (isCompact_closedBall _ _)).of_isClosed_subset hRclosed hsub
  have happend : Continuous (fun z : X =>
      Fin.append (c.hbar⁻¹ • z.2) (spectatorMomenta z.1)) := by
    apply continuous_pi
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [Fin.append_left, Pi.smul_apply]
      have hj : Continuous (fun b : Shell s => b j) := continuous_apply j
      exact (continuous_const (y := c.hbar⁻¹)).smul (hj.comp continuous_snd)
    · intro j
      simp only [Fin.append_right]
      exact (continuous_apply j).comp (spectatorMomenta_continuous.comp continuous_fst)
  exact compact_permutedShellSet (hR.image happend)

private def castShellSet {a b : ℕ} (h : a = b) (P : Set (Shell a)) : Set (Shell b) := h ▸ P

private theorem castShellSet_compact {a b : ℕ} (h : a = b) {P : Set (Shell a)}
    (hP : IsCompact P) : IsCompact (castShellSet h P) := by
  subst b
  exact hP

private theorem castShellSet_perm_mem {a b : ℕ} (h : a = b) {P : Set (Shell a)}
    (hP : ∀ (σ : Equiv.Perm (Fin a)) k, k ∘ σ ∈ P ↔ k ∈ P)
    (σ : Equiv.Perm (Fin b)) (k : Shell b) :
    k ∘ σ ∈ castShellSet h P ↔ k ∈ castShellSet h P := by
  subst b
  exact hP σ k

/-- The reachable set for one degree, drawn from inputs held below occupation
\(N\). Every allowed active block uses at least two slots on both sides. -/
def degreeReachable (c : Constants) (d N : ℕ) (P : ∀ n, Set (Shell n))
    (m : ℕ) : Set (Shell m) :=
  ⋃ (r : Fin (N+1)) (s : Fin (m+1)) (n : Fin (N+1)),
    ⋃ (_ : 2 ≤ r.val ∧ 2 ≤ s.val ∧ r.val + s.val = d ∧ r.val + n.val ≤ N)
      (h : s.val + n.val = m),
      castShellSet h (reachableShell c r.val s.val n.val (P (r.val+n.val)))

theorem degreeReachable_compact {P : ∀ n, Set (Shell n)} (hP : ∀ n, IsCompact (P n))
    (d N m : ℕ) : IsCompact (degreeReachable c d N P m) := by
  unfold degreeReachable
  exact isCompact_iUnion fun r => isCompact_iUnion fun s => isCompact_iUnion fun n =>
    isCompact_iUnion fun _ => isCompact_iUnion fun h =>
      castShellSet_compact h (reachableShell_compact (hP _))

theorem degreeReachable_perm_mem (P : ∀ n, Set (Shell n)) (d N m : ℕ)
    (σ : Equiv.Perm (Fin m)) (k : Shell m) :
    k ∘ σ ∈ degreeReachable c d N P m ↔ k ∈ degreeReachable c d N P m := by
  simp only [degreeReachable, mem_iUnion]
  constructor
  · rintro ⟨r, s, n, hdeg, h, hk⟩
    exact ⟨r, s, n, hdeg, h, (castShellSet_perm_mem h (reachableShell_perm_mem _) σ k).mp hk⟩
  · rintro ⟨r, s, n, hdeg, h, hk⟩
    exact ⟨r, s, n, hdeg, h, (castShellSet_perm_mem h (reachableShell_perm_mem _) σ k).mpr hk⟩

theorem degreeReachable_intro {P : ∀ n, Set (Shell n)} {d N : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hdeg : r+s = d) (hN : r+n ≤ N)
    {a : Shell r} {b : Shell s} {k : Shell n}
    (hab : total a = total b) (ha : Fin.append (c.hbar⁻¹ • a) k ∈ P (r+n)) :
    Fin.append (c.hbar⁻¹ • b) k ∈ degreeReachable c d N P (s+n) := by
  simp only [degreeReachable, mem_iUnion]
  exact ⟨⟨r, by omega⟩, ⟨s, by omega⟩, ⟨n, by omega⟩, ⟨hr, hs, hdeg, hN⟩, rfl,
    reachableShell_intro hab ha⟩

theorem degreeReachable_eq_empty {P : ∀ n, Set (Shell n)} {d N m : ℕ} (hm : N + d < m) :
    degreeReachable c d N P m = ∅ := by
  ext k
  simp only [degreeReachable, mem_iUnion, mem_empty_iff_false, iff_false]
  rintro ⟨r, s, n, ⟨_, _, hd, hN⟩, he, _⟩
  omega

/-- Transfer one fixed-degree collision form to the next compact reachable
support for all occupations on the original conserving measures. -/
theorem collisionCoreElement_degree_support {x : Realized c} (p : Packets x) (M : BlockLaw)
    {P : ∀ n, Set (Shell n)} {d N : ℕ} (hP : ∀ n, IsCompact (P n))
    (hN : ∀ n > N, P n = ∅) (hdegree : ∀ r s, M r s ≠ 0 → r+s = d)
    (u : collisionCoreSubmodule x) {y : x.H.E} (hu : CollisionWaveSupported x P u)
    (hform : ∀ v : collisionCoreSubmodule x, ⟪(v : x.H.E), y⟫_ℂ = collisionCoreElement p M u v) :
    CollisionWaveSupported x (degreeReachable c d N P) y := by
  apply collisionCoreElement_support_transfer p M u hu
    (fun m => (degreeReachable_compact hP d N m).isClosed.measurableSet)
    (degreeReachable_perm_mem P d N) hform
  intro r s n hr hs hM a b k hab ha
  by_cases hle : r+n ≤ N
  · exact degreeReachable_intro hr hs (hdegree r s hM) hle hab ha
  · rw [hN (r+n) (by omega)] at ha
    exact (notMem_empty _ ha).elim

end QG.Scalar.Scattering
