import QG.Scalar.Scattering.SoftLimits.Packets.CollisionReachability
import QG.Scalar.Scattering.PhaseSpace.SpectatorLineEndpoints

/-! Slot data for a finite ordered history of actual conserving blocks. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel

/-- The active and spectator slots at one step, with the physical common total. -/
structure DegreeShellStep (c : Constants) (d : ℕ) {a b : ℕ}
    (p : Shell a) (q : Shell b) where
  incoming : ℕ
  outgoing : ℕ
  spectators : ℕ
  input : Fin (incoming + spectators) ≃ Fin a
  output : Fin (outgoing + spectators) ≃ Fin b
  incoming_ge : 2 ≤ incoming
  outgoing_ge : 2 ≤ outgoing
  degree : incoming + outgoing = d
  conserve : total (fun i => c.hbar • p (input (Fin.castAdd spectators i))) =
    total (fun j => c.hbar • q (output (Fin.castAdd spectators j)))
  keeps : ∀ j : Fin spectators, p (input (Fin.natAdd incoming j)) =
    q (output (Fin.natAdd outgoing j))

open private activeMomenta spectatorMomenta castShellSet from QG.Scalar.Scattering.SoftLimits.Packets.CollisionReachability

/-- A membership in the compact reachable set gives an actual conserving
step from an input shell in the preceding set. -/
theorem degreeReachable_has_step {c : Constants} {d N b : ℕ} {P : ∀ n, Set (Shell n)}
    {q : Shell b} (hq : q ∈ degreeReachable c d N P b) :
    ∃ (a : ℕ) (p : Shell a), a ≤ N ∧ p ∈ P a ∧ Nonempty (DegreeShellStep c d p q) := by
  simp only [degreeReachable, Set.mem_iUnion] at hq
  obtain ⟨⟨r, _⟩, ⟨s, _⟩, ⟨n, _⟩, ⟨hr, hs, hd, hN⟩, h, hq⟩ := hq
  change s+n = b at h
  subst b
  change q ∈ reachableShell c r s n (P (r+n)) at hq
  obtain ⟨σ, ⟨p, k⟩, ⟨hp, hconserve⟩, hk⟩ := hq
  refine ⟨r+n, p, hN, hp, ⟨⟨r, s, n, Equiv.refl _, σ, hr, hs, hd, ?_, ?_⟩⟩⟩
  · change total (activeMomenta c p) = _
    change total (activeMomenta c p) = total k at hconserve
    rw [hconserve]
    congr 1
    funext j
    have hj := congrFun hk (Fin.castAdd n j)
    have hj' : (c.hbar⁻¹ • k) j = q (σ (Fin.castAdd n j)) := by
      simpa only [Function.comp_apply, Fin.append_left] using hj
    rw [← hj', Pi.smul_apply, smul_smul, mul_inv_cancel₀ c.quantum.ne', one_smul]
  · intro j
    have hj := congrFun hk (Fin.natAdd s j)
    simpa only [Function.comp_apply, Fin.append_right, spectatorMomenta, Equiv.refl_apply] using hj

namespace SpectatorLinks

private noncomputable def linkedTarget {S : Type*} (R : S → S → Prop) (x : S) :
    Option S := by
  classical
  exact if h : ∃ y, R x y then some (Classical.choose h) else none

private theorem linkedTarget_spec {S : Type*} (R : S → S → Prop)
    (hR : ∀ x y z, R x y → R x z → y = z) (x y : S) :
    linkedTarget R x = some y ↔ R x y := by
  classical
  unfold linkedTarget
  split_ifs with h
  · exact ⟨fun he => (Option.some.inj he) ▸ Classical.choose_spec h,
      fun hy => congrArg some (hR x _ y (Classical.choose_spec h) hy)⟩
  · simp [show ¬ R x y from fun hy => h ⟨y, hy⟩]

/-- Construct the two partial links from any ordered one-to-one matching. -/
def ofRelation {S : Type*} (R : S → S → Prop) (time : S → ℕ) (last : ℕ)
    (hle : ∀ x, time x ≤ last) (horder : ∀ x y, R x y → time x < time y)
    (hr : ∀ x y z, R x y → R x z → y = z)
    (hl : ∀ x y z, R y x → R z x → y = z) : SpectatorLinks S where
  after := linkedTarget R
  before := linkedTarget (Function.swap R)
  time := time
  lastTime := last
  time_le := hle
  inverse x y := (linkedTarget_spec R hr x y).trans
    (linkedTarget_spec (Function.swap R) hl y x).symm
  strictly_ordered x y h := horder x y ((linkedTarget_spec R hr x y).mp h)

theorem ofRelation_after {S : Type*} (R : S → S → Prop) (time : S → ℕ) (last : ℕ)
    (hle : ∀ x, time x ≤ last) (horder : ∀ x y, R x y → time x < time y)
    (hr : ∀ x y z, R x y → R x z → y = z)
    (hl : ∀ x y z, R y x → R z x → y = z) (x y : S) :
    (ofRelation R time last hle horder hr hl).after x = some y ↔ R x y :=
  linkedTarget_spec R hr x y

end SpectatorLinks

variable {c : Constants} {v : ℕ} {N : Fin (v+1) → ℕ}
    {d : Fin v → ℕ} {p : ∀ t, Shell (N t)}

abbrev HistorySlot (N : Fin (v+1) → ℕ) := (t : Fin (v+1)) × Fin (N t)

variable (step : ∀ t : Fin v, DegreeShellStep c (d t) (p t.castSucc) (p t.succ))

/-- The links between consecutive layers identify each spectator exactly once. -/
def historyLink (x y : HistorySlot N) : Prop :=
  ∃ (t : Fin v) (i : Fin (step t).spectators),
    x = ⟨t.castSucc, (step t).input (Fin.natAdd (step t).incoming i)⟩ ∧
    y = ⟨t.succ, (step t).output (Fin.natAdd (step t).outgoing i)⟩

private theorem historyLink_order (x y : HistorySlot N) (h : historyLink step x y) :
    x.1.val < y.1.val := by
  obtain ⟨t, i, rfl, rfl⟩ := h
  exact Nat.lt_succ_self t.val

private theorem historyLink_right (x y z : HistorySlot N)
    (hy : historyLink step x y) (hz : historyLink step x z) : y = z := by
  obtain ⟨t, i, rfl, rfl⟩ := hy
  obtain ⟨w, j, he, rfl⟩ := hz
  have htw : t = w := Fin.castSucc_injective _ (congrArg Sigma.fst he)
  subst w
  injection he with _ he'
  have hij := Fin.natAdd_injective _ _ ((step t).input.injective he')
  subst j
  rfl

private theorem historyLink_left (x y z : HistorySlot N)
    (hy : historyLink step y x) (hz : historyLink step z x) : y = z := by
  obtain ⟨t, i, rfl, rfl⟩ := hy
  obtain ⟨w, j, rfl, he⟩ := hz
  have htw : t = w := Fin.succ_injective _ (congrArg Sigma.fst he)
  subst w
  injection he with _ he'
  have hij := Fin.natAdd_injective _ _ ((step t).output.injective he')
  subst j
  rfl

/-- Follow the actual spectator matching throughout a finite conserving history. -/
def historySpectatorLinks : SpectatorLinks (HistorySlot N) :=
  SpectatorLinks.ofRelation (historyLink step) (fun x => x.1.val) v
    (fun x => Nat.le_of_lt_succ x.1.isLt) (historyLink_order step)
    (historyLink_right step) (historyLink_left step)

theorem historySpectatorLinks_after (x y : HistorySlot N) :
    (historySpectatorLinks step).after x = some y ↔ historyLink step x y :=
  SpectatorLinks.ofRelation_after ..

/-- Every spectator line carries one Cartesian momentum. -/
theorem historySpectatorLinks_keeps (x y : HistorySlot N)
    (h : (historySpectatorLinks step).after x = some y) : p y.1 y.2 = p x.1 x.2 := by
  obtain ⟨t, i, rfl, rfl⟩ := (historySpectatorLinks_after step x y).mp h
  exact ((step t).keeps i).symm

end QG.Scalar.Scattering
