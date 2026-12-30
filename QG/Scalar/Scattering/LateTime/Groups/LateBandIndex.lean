import QG.Scalar.Scattering.LateTime.Groups.LateLiftPrincipal

/-! Reindex the exact lower-clock band expansion by active arities and spectators. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

/-- Active arities above two and the common spectator count in a finite cut. -/
def lateIndices (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (N+1) ×ˢ (Finset.range (N+1) ×ˢ Finset.range (N+1))).filter
    (fun z : ℕ × ℕ × ℕ => 2 + z.1 + z.2.2 ≤ N ∧ 2 + z.2.1 + z.2.2 ≤ N)

@[simp] theorem mem_lateIndices {N : ℕ} {z : ℕ × ℕ × ℕ} :
    z ∈ lateIndices N ↔ 2 + z.1 + z.2.2 ≤ N ∧ 2 + z.2.1 + z.2.2 ≤ N := by
  simp only [lateIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private theorem late_sum_by_arity {α : Type*} [AddCommMonoid α]
    (N : ℕ) (f : ℕ → ℕ → ℕ → α) :
    (∑ a ∈ Finset.Icc 2 N, ∑ b ∈ Finset.Icc 2 N,
      ∑ n ∈ Finset.range (min a b - 1), f a b n) =
        ∑ z ∈ lateIndices N, f (2+z.1+z.2.2) (2+z.2.1+z.2.2) z.2.2 := by
  rw [← Finset.sum_product', Finset.sum_sigma']
  refine Finset.sum_bij (fun z _ => (z.1.1-(2+z.2), z.1.2-(2+z.2), z.2)) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a,b⟩,n⟩ h
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at h
    simp only [mem_lateIndices]
    omega
  · rintro ⟨⟨a,b⟩,n⟩ h ⟨⟨a',b'⟩,n'⟩ h' he
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at h h'
    simp only [Prod.mk.injEq] at he
    have ha : a = a' := by omega
    have hb : b = b' := by omega
    have hn : n = n' := he.2.2
    subst a'
    subst b'
    subst n'
    rfl
  · rintro ⟨m,l,n⟩ h
    rw [mem_lateIndices] at h
    change 2+m+n ≤ N ∧ 2+l+n ≤ N at h
    refine ⟨⟨(2+m+n, 2+l+n), n⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      omega
    · change (2+m+n-(2+n), 2+l+n-(2+n), n) = (m,l,n)
      rw [show 2+m+n-(2+n) = m by omega, show 2+l+n-(2+n) = l by omega]
  · rintro ⟨⟨a,b⟩,n⟩ h
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at h
    dsimp only
    rw [show 2+(a-(2+n))+n = a by omega, show 2+(b-(2+n))+n = b by omega]

private theorem late_eq_finset_tsum {H₀ : Hilbert} {ι : Type*}
    (S : Finset ι) (G : ι → ℕ → Op H₀) (hs : ∀ z, Summable (G z))
    (T : Op H₀)
    (hT : ∀ u v, HasSum (fun j => ∑ z ∈ S, ⟪v, G z j u⟫_ℂ) ⟪v,T u⟫_ℂ) :
    T = ∑ z ∈ S, ∑' j, G z j := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  let ev : Op H₀ →L[ℂ] ℂ := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ H₀.E u)
  have hsum : HasSum (fun j => ∑ z ∈ S, ⟪v, G z j u⟫_ℂ)
      (∑ z ∈ S, ⟪v, (∑' j, G z j) u⟫_ℂ) :=
    hasSum_sum (fun z _ => ev.hasSum (hs z).hasSum)
  simp only [sum_apply, inner_sum]
  exact (hT u v).unique hsum

set_option maxHeartbeats 500000 in
/-- The sum of the finite-cut angular bands is the finite sum of
operator-norm series at each admissible active arity and spectator count. -/
theorem late_band_expansion {c : Constants} {x : Realized c} {p : Packets x}
    {A : CollisionData} {d : ActiveBands.Data} {B : ℝ} (ϑ : LogMass.Cutoff) (N : ℕ)
    (H : ∀ m l n j : ℕ, LateLift p (ActiveBands.block d A c j (2+m) (2+l)) B n)
    (hs : ∀ m l n, Summable (fun j => (H m l n j).active ϑ (ActiveBands.width d j) N))
    (T : Op x.H)
    (hT : ∀ u v, HasSum (fun j => LowerClock.band p A ϑ d j N
      (LowerClock.cut x B N u) (LowerClock.cut x B N v)) ⟪v,T u⟫_ℂ) :
    T = ∑ z ∈ lateIndices N, ∑' j, (H z.1 z.2.1 z.2.2 j).active ϑ (ActiveBands.width d j) N := by
  let G (z : ℕ × ℕ × ℕ) (j : ℕ) : Op x.H :=
    (H z.1 z.2.1 z.2.2 j).active ϑ (ActiveBands.width d j) N
  change T = ∑ z ∈ lateIndices N, ∑' j, G z j
  apply late_eq_finset_tsum (lateIndices N) G (fun z => hs z.1 z.2.1 z.2.2) T
  intro u v
  apply (hT u v).congr_fun
  intro j
  symm
  let f (a b n : ℕ) := RadialForms.lifted x
    (RadialForms.active p ϑ (some (ActiveBands.width d j)) (ActiveBands.block d A c j (a-n) (b-n))) n
    (LowerClock.cut x B N u) (LowerClock.cut x B N v)
  change (∑ a ∈ Finset.Icc 2 N, ∑ b ∈ Finset.Icc 2 N,
    ∑ n ∈ Finset.range (min a b - 1), f a b n) = ∑ z ∈ lateIndices N, ⟪v, G z j u⟫_ℂ
  refine (late_sum_by_arity N f).trans (Finset.sum_congr rfl ?_)
  rintro ⟨m,l,n⟩ _
  dsimp only [f,G]
  rw [show 2+m+n-n = 2+m by omega, show 2+l+n-n = 2+l by omega]
  exact ((H m l n j).active_inner ϑ (ActiveBands.width d j) N (ActiveBands.width_bounds d j) u v).symm

end QG.Scalar.Scattering
