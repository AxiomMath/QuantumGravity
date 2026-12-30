import QG.Scalar.Laboratory.Communication.Offers.TrialReadWord
import QG.Scalar.Laboratory.Communication.Offers.TrialMemory

/-! The matrix entries at the two allowed direct memory dates. -/

noncomputable section

open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing
open private port_transfer_separated from QG.Scalar.Laboratory.Communication.Offers.StageActions

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)} {D : Ordinary A} {J : Unitary x.H x.H}
  {S ε : ℝ} {y : Means (StageIndex n)} {z : Check}
  {read : Channel x.H (Register Report)}

/-- Compare a word retained at one actual port against the quantum reader
of a selected port, retaining the cross entries of the spectator field. -/
theorem trialRead_portWord (s : Program) (p k : Use) (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    (hQ : Terminal A ((StageLayout.wiring n).port s k) ((StageLayout.wiring n).memories s) true read)
    (T : Lab.Letter → Iso x.H x.H) (hT : OrthogonalFamily ℂ (fun _ : Lab.Letter => x.H.E) T)
    (i j : Lab.Letter) (b d : StageIndex n → ℕ) (hb : MainRailVacant b) (hd : MainRailVacant d)
    (u v : D.rem.E) (B : Op (Register Report))
    (hi : T i (D.V b u) = J (D.V (pressed ((StageLayout.wiring n).port s p) i b) u))
    (hj : T j (D.V d v) = J (D.V (pressed ((StageLayout.wiring n).port s p) j d) v)) :
    ⟪T i (D.V b u), read.pull B (T j (D.V d v))⟫_ℂ =
      ⟪ket i, (if p = k then Canonical.Timing.oneWord else blankWord) B (ket j)⟫_ℂ * ⟪D.V b u, D.V d v⟫_ℂ := by
  let M := (StageLayout.wiring n).port s
  have hLive : live (M k) := (StageLayout.joins s).2.1 k
  by_cases hpk : p = k
  · subst p
    rw [hi, hj, ite_eq_left rfl]
    exact trialRead_word_gauged hJ _ hLive _ hQ (hb.port s k) (hd.port s k) i j u v B
  · have hSep : separate (M p) (M k) :=
      (port_transfer_separated (n := n) s hpk).2.2
    have hVoid (g : StageIndex n → ℕ) (hg : MainRailVacant g) (l : Lab.Letter) (r z : Bool) :
        pressed (M p) l g (M k r z) = 0 := by
      have hOff : M k r z ∉ range (Function.uncurry (M p)) :=
        fun h => disjoint_left.mp hSep h ⟨(r,z), rfl⟩
      rw [QG.Scalar.Laboratory.labPressed_apply_off_rails (M p) l g hOff]
      exact hg.port s k r z
    have hReport (g : StageIndex n → ℕ) (hg : MainRailVacant g) (l : Lab.Letter) :
        quantumRead (M k) (pressed (M p) l g) = recorded .first (0,0) := by
      have h := QG.Scalar.Laboratory.labQuantumRead_pressed (M k) hLive (0,0) _ (hVoid g hg l)
      rwa [trialPressed_zero (M k) hLive _ (hVoid g hg l)] at h
    rw [ite_eq_right hpk, trial_blankWord_entry, mul_assoc,
      ← trialOrthogonalWriter_inner T hT, hi, hj]
    exact trialRead_blank_gauged hJ _ _ hQ (hVoid b hb i) (hVoid d hd j)
      (hReport b hb i) (hReport d hd j) u v B

theorem trialRead_memory (last : Bool) (hz : z.port = .memory last) (hLocal : z.local)
    (C : TrialColumnCircle D S ε y z) (hS : 0 < S) (hn : 4 ≤ n)
    {t a : ℝ} (ht : |t - z.whenOffered S n true| ≤ 0.01 * cell S n)
    {k : Use} (hk : k = trialLayer last ∨ k = .second)
    (ha : |a - z.whenRead S n k| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (-1) u = u)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    (hQ : Terminal A ((StageLayout.wiring n).port z.site k)
      ((StageLayout.wiring n).memories z.site) true read)
    (i j : Lab.Letter) (b d : StageIndex n → ℕ) (hb : MainRailVacant b) (hd : MainRailVacant d)
    (u v : D.rem.E) (B : Op (Register Report)) :
    let T := trialReadPressed D ((StageLayout.wiring n).port z.site (trialLayer last))
      ((StageLayout.joins z.site).2.1 _) G S t a J
    ⟪T i (D.V b u), read.pull B (T j (D.V d v))⟫_ℂ =
      ⟪ket i, (if last ∨ k = .first ∨ z.second then Canonical.Timing.oneWord else blankWord) B (ket j)⟫_ℂ *
        ⟪D.V b u, D.V d v⟫_ℂ := by
  let I := (StageLayout.wiring n).port z.site (trialLayer last)
  let hI : live I := (StageLayout.joins z.site).2.1 _
  let T := trialReadPressed D I hI G S t a J
  let p := if trialSecondAction last z k then .second else trialLayer last
  have hEq : p = k ↔ last ∨ k = .first ∨ z.second := by
    cases last <;> cases k <;> cases hs : z.second <;>
      simp_all [p, trialSecondAction, trialLayer]
  have hColumn (l : Lab.Letter) (b : StageIndex n → ℕ) (hb : MainRailVacant b) (u : D.rem.E) :
      T l (D.V b u) = J (D.V (pressed ((StageLayout.wiring n).port z.site p) l b) u) := by
    rw [trialReadPressed_apply,
      (gatePart_trial_memory_basis last hz hLocal C hS hn ht hk ha hG hInit hb u l).2.2.1]
  change ⟪T i (D.V b u), read.pull B (T j (D.V d v))⟫_ℂ = _
  simpa only [hEq] using trialRead_portWord z.site p k hJ hQ T
    (trialReadPressed_orthogonal D I hI G S t a J) i j b d hb hd u v B
    (hColumn i b hb u) (hColumn j d hd v)

end QG.Scalar.Measurements.Laboratory
