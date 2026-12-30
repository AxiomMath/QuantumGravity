import QG.Scalar.Scattering.SoftLimits.Packets.HistoryEndpointDiagram

/-! Finite reachable supports exclude every multi-vertex term below the hard error order. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel

/-- Successive conserving support transfers with the prescribed degree and occupation cuts. -/
def historyReachable (c : Constants) (C : ℕ → ℕ) (P : ∀ n, Set (Shell n)) :
    {v : ℕ} → (Fin v → ℕ) → ∀ b, Set (Shell b)
  | 0, _, b => P b
  | v+1, d, b =>
      degreeReachable c (d (Fin.last v)) (C v)
        (historyReachable c C P (fun t : Fin v => d t.castSucc)) b

/-- The compact reachable support contains the actual output after transferring
all collision forms in the finite ordered product. -/
theorem historyReachable_compact {c : Constants} {C : ℕ → ℕ}
    {P : ∀ n, Set (Shell n)} (hP : ∀ n, IsCompact (P n)) :
    ∀ {v : ℕ} (d : Fin v → ℕ) b, IsCompact (historyReachable c C P d b)
  | 0, _, b => hP b
  | v+1, d, b => degreeReachable_compact (historyReachable_compact hP _)
      (d (Fin.last v)) (C v) b

private abbrev PackedShell := (n : ℕ) × Shell n

private theorem historyReachable_has_history {c : Constants} {C : ℕ → ℕ}
    {P : ∀ n, Set (Shell n)} :
    ∀ {v : ℕ} (d : Fin v → ℕ) {b : ℕ} {q : Shell b},
      q ∈ historyReachable c C P d b →
      ∃ k : Fin (v+1) → PackedShell,
        (k 0).2 ∈ P (k 0).1 ∧ k (Fin.last v) = ⟨b, q⟩ ∧
        ∀ t : Fin v, Nonempty (DegreeShellStep c (d t) (k t.castSucc).2 (k t.succ).2)
  | 0, _, b, q, hq =>
    ⟨fun _ => ⟨b,q⟩, hq, rfl, fun t => t.elim0⟩
  | v+1, d, b, q, hq => by
    obtain ⟨a, p, _, hp, hstep⟩ := degreeReachable_has_step hq
    obtain ⟨k, h₀, hlast, hk⟩ := historyReachable_has_history
      (fun t : Fin v => d t.castSucc) hp
    refine ⟨Fin.snoc k ⟨b,q⟩, ?_, Fin.snoc_last _ _, ?_⟩
    · have hzero : Fin.snoc (α := fun _ => PackedShell) k ⟨b,q⟩ 0 = k 0 :=
        Fin.snoc_castSucc (α := fun _ : Fin (v+2) => PackedShell) (⟨b,q⟩ : PackedShell) k 0
      rw [hzero]
      exact h₀
    · intro t
      refine Fin.lastCases ?_ (fun j => ?_) t
      · have he : (Fin.last v).succ = Fin.last (v+1) := rfl
        rw [he, Fin.snoc_last, Fin.snoc_castSucc, hlast]
        exact hstep
      · have he : j.castSucc.succ = j.succ.castSucc := rfl
        rw [he, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hk j

/-- Any sequence of at least two degrees priced below the external degree
has disjoint reachable and tested physical shell supports. -/
theorem hard_historyReachable_disjoint {c : Constants} {C : ℕ → ℕ}
    {v r s : ℕ} (d : Fin v → ℕ) (hv : 2 ≤ v) (hr : 2 ≤ r) (hs : 2 ≤ s)
    {P : ∀ n, Set (Shell n)} {Q : Set (Shell s)} {U : Set (Shell r)} {V : Set (Shell s)}
    (h : Hard U V) (hP : ∀ n ≠ r, P n = ∅)
    (hU : ∀ a ∈ P r, c.hbar • a ∈ U)
    (hV : ∀ b ∈ Q, c.hbar • b ∈ V)
    (hprice : (∑ t, ((d t : ℤ) - 2)) < (r : ℤ) + s) :
    Disjoint (historyReachable c C P d s) Q := by
  apply Set.disjoint_left.mpr
  intro q hq hqQ
  obtain ⟨k, h₀, hlast, hstep⟩ := historyReachable_has_history d hq
  have he₀ : (k 0).1 = r := by
    by_contra hn
    rw [hP (k 0).1 hn] at h₀
    exact h₀
  have he₁ : (k (Fin.last v)).1 = s := congrArg Sigma.fst hlast
  let U' : Set (Shell (k 0).1) := he₀.symm ▸ U
  let V' : Set (Shell (k (Fin.last v)).1) := he₁.symm ▸ V
  have hh : Hard U' V' := by
    dsimp only [U', V']
    generalize (k 0).1 = a at he₀ ⊢
    generalize (k (Fin.last v)).1 = b at he₁ ⊢
    subst a
    subst b
    exact h
  have hU' : c.hbar • (k 0).2 ∈ U' := by
    dsimp only [U']
    generalize (k 0) = z at he₀ h₀ ⊢
    obtain ⟨a, u⟩ := z
    change a = r at he₀
    subst a
    exact hU u h₀
  have hV' : c.hbar • (k (Fin.last v)).2 ∈ V' := by
    dsimp only [V']
    generalize (k (Fin.last v)) = z at he₁ hlast ⊢
    subst z
    exact hV q hqQ
  let step (t : Fin v) : DegreeShellStep c (d t) (k t.castSucc).2 (k t.succ).2 :=
    Classical.choice (hstep t)
  have hbound := hard_degreeHistory_power (N := fun t => (k t).1) (p := fun t => (k t).2)
    step hh hU' hV'
    (he₀.symm ▸ hr) (he₁.symm ▸ hs) hv
  rw [he₀, he₁] at hbound
  exact hprice.not_ge hbound

end QG.Scalar.Scattering
