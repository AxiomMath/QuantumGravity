import QG.Witness.Flags
import QG.Witness.Processing
import QG.Witness.Stages

/-! Volume V · A fixed family may include different masks, test protocols, and finite or
entire oscillators. The common threshold is chosen before the input state, idle, and final
processing. -/

noncomputable section
open Filter
namespace QG.Witness
open ScalarModel

variable {c : Constants} {x : Realized c} {g s n d m : ℕ}
    {Mask : Type} [Finite Mask] {H : ℕ → Hilbert}
    {K : Set (Fin n → ℝ)} {b : OrthonormalBasis (Fin d) ℂ (H 0).E}

abbrev SettingAt (x : Realized c) (g s : ℕ) :=
  Setting g s x.Q.cutoff.series.threshold

/-- The experiment-specific input to the limit. The selected arrays
and all embeddings are those installed in x. -/
def ReachedTests (x : Realized c) (b : OrthonormalBasis (Fin d) ℂ (H 0).E)
    (m : ℕ) (K : Set (Fin n → ℝ)) (level : Mask → SettingAt x g s → Level)
    (U : Mask → SettingAt x g s → (Fin n → ℝ) → Stages H)
    (V : Mask → (Fin n → ℝ) → Stages H) : Prop :=
  ∀ k, ∀ i < m, ∀ j,
    let e := fun a t => reachedError (U k a t) (V k t) i (b j)
    let A := x.Q.cutoff.array g s (level k)
    let J : Identifications A x.C := fun a => (x.Q.embed (site a)).toLinearIsometry
    WordTest A x.C J K e ∨ RecordTest A x.C J K e

variable {level : Mask → SettingAt x g s → Level}
    {U : Mask → SettingAt x g s → (Fin n → ℝ) → Stages H}
    {V : Mask → (Fin n → ℝ) → Stages H}
    (h : MixedCounts x) (hl : ∀ k, Eligible (level k)) (hK : IsCompact K)
    (ht : ReachedTests x b m K level U V)

include h hl hK ht

omit [Finite Mask] in
theorem reachedOnAssignment (k : Mask) :
    Reached (Setting.removal g s x.Q.cutoff.series.threshold) K b m (U k) (V k) :=
  reachedOfFlags (h g s _ (hl k)).1.2.1.products hK (ht k)

theorem completeOnAssignment {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a : SettingAt x g s, N ≤ a.g → N ≤ a.s →
      ∀ k, ∀ t ∈ K, ContractiveUntil (U k a t) m →
      ∀ (L : Hilbert) (P : Channel (H m) L) (J Y : Iso (H 0) (H m)),
      J.toContinuousLinearMap = runTo (U k a t) m → Y.toContinuousLinearMap = runTo (V k t) m →
      ∀ promise, completeError (process P J) (process P Y) promise < ε :=
  Setting.eventually_removal.mp (completeDesign b (reachedOnAssignment h hl hK ht) hε)

theorem eventOnAssignment {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a : SettingAt x g s, N ≤ a.g → N ≤ a.s →
      ∀ k, ∀ t ∈ K, ContractiveUntil (U k a t) m → ContractiveUntil (V k t) m →
      ∀ (L : Hilbert) (P : Operation (H m) L) (R : Type) [Countable R]
        (ρ : Density (Idle (H 0) R)) (D : Idle L R →L[ℂ] Idle L R), ‖D‖ ≤ 1 →
      ‖output (runTo (U k a t) m) ρ ((extendOp R P).pull D) -
        output (runTo (V k t) m) ρ ((extendOp R P).pull D)‖ < ε := by
  apply Setting.eventually_removal.mp
  filter_upwards [wholeDesign (reachedOnAssignment h hl hK ht) hε]
    with a ha k t ht ha' hb L P R _ ρ D hd
  exact (operatedEvent _ _ b ha' hb P ρ hd).trans_lt (ha k t ht)

end QG.Witness
