import QG.Scalar.Scattering.SoftLimits.Packets.HardHistoryReachability

/-! Vanishing of actual conserving form products at the forbidden hard degrees. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

theorem historyReachable_empty_above {C : ℕ → ℕ} {P : ∀ n, Set (Shell n)}
    (hP : ∀ n > C 0, P n = ∅) :
    ∀ {v : ℕ} (d : Fin v → ℕ), (∀ t : Fin v, C t.val + d t ≤ C (t.val+1)) →
      ∀ b > C v, historyReachable c C P d b = ∅
  | 0, _, _, b, hb => hP b hb
  | v+1, _d, hC, _b, hb =>
    degreeReachable_eq_empty ((hC (Fin.last v)).trans_lt hb)

/-- Every finite sequence of the actual conserving collision forms transfers
the physical Fock support to its iterated compact reachable shell. -/
theorem collisionDegreeHistory_support (p : Packets x) {C : ℕ → ℕ} {P : ∀ n, Set (Shell n)}
    (hP : ∀ n, IsCompact (P n)) (hP₀ : ∀ n > C 0, P n = ∅) :
    ∀ {v : ℕ} (d : Fin v → ℕ) (M : Fin v → BlockLaw)
      (u : Fin (v+1) → collisionCoreSubmodule x),
      (∀ t : Fin v, C t.val + d t ≤ C (t.val+1)) →
      (∀ t r s, M t r s ≠ 0 → r+s = d t) →
      (∀ t (z : collisionCoreSubmodule x), ⟪(z : x.H.E), (u t.succ : x.H.E)⟫_ℂ =
        collisionCoreElement p (M t) (u t.castSucc) z) →
      CollisionWaveSupported x P (u 0) →
      CollisionWaveSupported x (historyReachable c C P d) (u (Fin.last v))
  | 0, _, _, u, _, _, _, hu => by
    simpa only [historyReachable, Fin.last_zero] using hu
  | v+1, d, M, u, hC, hM, hform, hu => by
    let ds (t : Fin v) := d t.castSucc
    let us (t : Fin (v+1)) := u t.castSucc
    have hC' (t : Fin v) : C t.val + ds t ≤ C (t.val+1) := hC t.castSucc
    have hu' := collisionDegreeHistory_support p hP hP₀ ds (fun t => M t.castSucc) us
      hC' (fun t => hM t.castSucc) (fun t z => hform t.castSucc z) hu
    exact collisionCoreElement_degree_support p (M (Fin.last v))
      (historyReachable_compact hP ds) (historyReachable_empty_above hP₀ ds hC')
      (hM (Fin.last v)) _ hu' (hform (Fin.last v))

/-- Sectorwise disjoint momentum supports are orthogonal in the physical Fock space. -/
theorem collisionWaveSupported_inner_eq_zero {P Q : ∀ n, Set (Shell n)}
    {u v : x.H.E} (hu : CollisionWaveSupported x P u)
    (hv : CollisionWaveSupported x Q v) (h : ∀ n, Disjoint (P n) (Q n)) : ⟪v,u⟫_ℂ = 0 := by
  have hz (n : ℕ) : sectorInner (x.F.wave n v) (x.F.wave n u) = 0 := by
    unfold sectorInner
    rw [← integral_zero (μ := (volume : Measure (Shell n))) (G := ℂ)]
    apply integral_congr_ae
    filter_upwards [hu n, hv n] with k huk hvk
    by_cases h₀ : x.F.wave n u k = 0
    · simp [h₀]
    · have h₁ : x.F.wave n v k = 0 := by
        by_contra hn
        exact Set.disjoint_left.mp (h n) (huk h₀) (hvk hn)
      simp [h₁]
  have he : (fun n => sectorInner (x.F.wave n v) (x.F.wave n u)) = fun _ => 0 := funext hz
  exact (he ▸ x.F.inner v u).unique (show HasSum (fun _ : ℕ => (0 : ℂ)) 0 from hasSum_zero)

/-- A conserved multi-vertex coefficient below the external hard power is zero
in the actual Hilbert-space pairing. -/
theorem hard_orderedCollision_coefficient_eq_zero {C : ℕ → ℕ} {v r s : ℕ}
    (d : Fin v → ℕ) (hv : 2 ≤ v) (hr : 2 ≤ r) (hs : 2 ≤ s)
    {P Q : ∀ n, Set (Shell n)} {U : Set (Shell r)} {V : Set (Shell s)}
    (h : Hard U V) (hP : ∀ n ≠ r, P n = ∅) (hQ : ∀ n ≠ s, Q n = ∅)
    (hU : ∀ a ∈ P r, c.hbar • a ∈ U) (hV : ∀ b ∈ Q s, c.hbar • b ∈ V)
    (hprice : (∑ t, ((d t : ℤ) - 2)) < (r : ℤ) + s)
    {y z : x.H.E} (hy : CollisionWaveSupported x (historyReachable c C P d) y)
    (hz : CollisionWaveSupported x Q z) : ⟪z,y⟫_ℂ = 0 := by
  apply collisionWaveSupported_inner_eq_zero hy hz
  intro n
  by_cases hn : n = s
  · subst n
    exact hard_historyReachable_disjoint d hv hr hs h hP hU hV hprice
  · simp [hQ n hn]

/-- Iterating actual fixed-degree conserving collision forms gives a zero hard
pairing whenever the total degree power is below the external degree. -/
theorem hard_collisionDegreeHistory_inner_eq_zero (p : Packets x) {v r s : ℕ}
    (d : Fin v → ℕ) (hv : 2 ≤ v) (hr : 2 ≤ r) (hs : 2 ≤ s)
    {P Q : ∀ n, Set (Shell n)} {U : Set (Shell r)} {V : Set (Shell s)}
    (h : Hard U V) (hcompact : ∀ n, IsCompact (P n))
    (hP : ∀ n ≠ r, P n = ∅) (hQ : ∀ n ≠ s, Q n = ∅)
    (hU : ∀ a ∈ P r, c.hbar • a ∈ U) (hV : ∀ b ∈ Q s, c.hbar • b ∈ V)
    (hprice : (∑ t, ((d t : ℤ) - 2)) < (r : ℤ) + s)
    (M : Fin v → BlockLaw) (u : Fin (v+1) → collisionCoreSubmodule x)
    (hM : ∀ t k l, M t k l ≠ 0 → k+l = d t)
    (hform : ∀ t (z : collisionCoreSubmodule x),
      ⟪(z : x.H.E), (u t.succ : x.H.E)⟫_ℂ = collisionCoreElement p (M t) (u t.castSucc) z)
    (hu : CollisionWaveSupported x P (u 0)) {z : x.H.E}
    (hz : CollisionWaveSupported x Q z) : ⟪z, (u (Fin.last v) : x.H.E)⟫_ℂ = 0 := by
  let D := ∑ t, d t
  let C (j : ℕ) := r + j * D
  have hP₀ (n : ℕ) (hn : n > C 0) : P n = ∅ :=
    hP n (by simpa [C] using ne_of_gt hn)
  have hC (t : Fin v) : C t.val + d t ≤ C (t.val+1) := by
    have hd : d t ≤ D := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ t)
    dsimp only [C]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact hard_orderedCollision_coefficient_eq_zero d hv hr hs h hP hQ hU hV hprice
    (collisionDegreeHistory_support p (C := C) hcompact hP₀ d M u hC hM hform hu) hz

end QG.Scalar.Scattering
