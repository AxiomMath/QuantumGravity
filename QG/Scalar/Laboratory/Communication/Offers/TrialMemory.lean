import QG.Scalar.Laboratory.Communication.Offers.TrialEntry

/-! Ordinary columns and read reports for either direct memory layer. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing
open private port_transfer_separated from QG.Scalar.Laboratory.Communication.Offers.StageActions

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)} {D : Ordinary A}
  {S ε : ℝ} {y : Means (StageIndex n)} {z : Check}

/-- The layer at the direct offer and the only second action applicable
to a load on the first layer. -/
def trialLayer (last : Bool) : Use := if last then .second else .first

def trialSecondAction (last : Bool) (z : Check) (k : Use) : Prop :=
  last = false ∧ z.second = true ∧ k = .second

/-- The actual direct load, followed only when indicated by the
first-to-second transfer. The unused read port then classifies as the
zero letter even while the first port retains the actual word. -/
theorem gatePart_trial_memory_basis (last : Bool) (hz : z.port = .memory last) (hLocal : z.local)
    (C : TrialColumnCircle D S ε y z) (hS : 0 < S) (hn : 4 ≤ n)
    {t a : ℝ} (ht : |t - z.whenOffered S n true| ≤ 0.01 * cell S n)
    {k : Use} (hk : k = trialLayer last ∨ k = .second)
    (ha : |a - z.whenRead S n k| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (-1) u = u)
    {b : StageIndex n → ℕ} (hb : MainRailVacant b) (v : D.rem.E) (l : Lab.Letter) :
    let M := (StageLayout.wiring n).port z.site
    let d := pressed (M (if trialSecondAction last z k then .second else trialLayer last)) l b
    G (t/S) (D.V b v) = D.V b v ∧ trialColumnAt G S t a (D.V b v) = D.V b v ∧
      trialColumnAt G S t a (D.V (pressed (M (trialLayer last)) l b) v) = D.V d v ∧
      quantumRead (M k) d =
        recorded .first (if last = true ∨ k = .first ∨ z.second = true then l else (0,0)) := by
  dsimp only
  have hAlt : z.alternative true := by simp [Check.alternative, hz]
  have hCoherent : z.site.coherent = true := by simpa [hz] using hLocal.2
  have hKind : z.port = .record last ∨ z.port = .memory last := Or.inr hz
  have hOpen (u : x.H.E) : G (t/S) u = u :=
    (gatePart_trial_record_memory_opening C hKind hAlt hS hn ht hG u).trans (hInit u)
  obtain ⟨V, hV, hReads⟩ := gatePart_trial_record_memory_reads C hKind hAlt hS hn ht hG
  have hEq (u : x.H.E) : trialColumnAt G S t a u =
      if last = false ∧ z.second = true ∧ k = .second then V u else u := by
    rw [trialColumnAt, hReads k hk a ha, (G _).apply_symm_apply]
  let M := (StageLayout.wiring n).port z.site
  have hSep : separate (M .first) (M .second) :=
    (port_transfer_separated (n := n) z.site (by decide : Use.first ≠ .second)).2.2
  have hLive (p : Use) : live (M p) := (StageLayout.joins z.site).2.1 p
  refine ⟨hOpen _, ?_⟩
  by_cases hOn : trialSecondAction last z k
  · obtain ⟨hl, hs, rfl⟩ := hOn
    subst last
    have hTransfer : Canonical.Timing.does D V (.transfer (M .first) (M .second)) := by
      simpa [mainWriteStep, hCoherent] using hV rfl hs
    have hVac := gateTransfer_vacant V _ _ (hLive .first) (hLive .second)
      hSep hTransfer b (hb.port z.site .first) (hb.port z.site .second) v
    have hPress := QG.Scalar.Laboratory.labOrdinaryTransfer_terminal D V _ _ (hLive .first) (hLive .second)
      hSep hTransfer b v (hb.port z.site .first) (hb.port z.site .second) l
    simp [hEq, trialSecondAction, trialLayer, hs, hVac, hPress.1, hPress.2, M] at *
  · have hOff : ¬(last = false ∧ z.second = true ∧ k = .second) := hOn
    simp only [hEq, hOff, hOn, ite_false, true_and]
    by_cases hSame : k = trialLayer last
    · subst k
      have hWord : last = true ∨ trialLayer last = .first ∨ z.second = true := by
        cases last <;> simp [trialLayer]
      rw [ite_eq_left hWord]
      exact QG.Scalar.Laboratory.labQuantumRead_pressed _ (hLive _) l b (hb.port z.site _)
    · have hk' := hk.resolve_left hSame
      have hLast : last = false := by cases last <;> simp_all [trialLayer]
      have hSecond : z.second = false := Bool.eq_false_of_not_eq_true
        (fun hs => hOff ⟨hLast, hs, hk'⟩)
      subst k
      subst last
      simp only [trialLayer, hSecond, reduceCtorEq, or_self, ite_false]
      have hVac (t j : Bool) : pressed (M .first) l b (M .second t j) = 0 := by
        have hOffRail : M .second t j ∉ range (Function.uncurry (M .first)) :=
          fun h => disjoint_left.mp hSep h ⟨(t,j), rfl⟩
        rw [QG.Scalar.Laboratory.labPressed_apply_off_rails (M .first) l b hOffRail]
        exact hb.port z.site .second t j
      have hZero := trialPressed_zero (M .second) (hLive .second) _ hVac
      have h := QG.Scalar.Laboratory.labQuantumRead_pressed (M .second) (hLive .second) (0,0) _ hVac
      rwa [hZero] at h

end QG.Scalar.Measurements.Laboratory
