import QG.Canonical.LaboratoryAccess
import QG.Scalar.Laboratory.Controls.LabDatedFlagComparison
import QG.Scalar.Laboratory.Controls.LabTerminalRead
import QG.Scalar.Laboratory.Controls.LabTerminalMarginal
import QG.Scalar.Laboratory.Controls.LabTerminalPrivacy
import QG.Scalar.Laboratory.Controls.LabContactRead
import QG.Scalar.Laboratory.Dials.LabCoherentContact
import QG.Witness.SpectralStock

/-! The dated native terminal tests and their common-rule grants on
the original reached marginal. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Recognition Witness
open QG.Canonical Admission LaboratoryAccess

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

omit [Fintype ι] in
/-- Use the physical holding-cut algebra directly after the signed wait.
The stock purification is that of the original opening. -/
theorem labOpening_dated_privacy_of_holdingCut {T : OscFrame w ι}
    (o : Opening T) (s : Program) (S : ℝ) (n : ℕ) (dt δ : ℝ)
    (V : Iso o.joint o.joint)
    (hV : ∀ u f, V (o.split.pair u f) = o.split.pair (x.wait (dt * c.length) u) f)
    (blank : State o.joint) (F : ScalarModel.Lab.Letter → Op o.joint) (Q : Op o.joint)
    (hF : ∀ i j, (F i).adjoint * F j = if i = j then Q else 0)
    (hQ : ∀ b, Q.adjoint (blank.vec b) = blank.vec b)
    (hM : ∀ B ∈ supportedLabels x (Metric.ball (c.length • readPoint s S)
      (cell S n * c.length)), ∀ i, Commute (o.split.left.pull B) (F i))
    (hδ : 2 * Real.sqrt (∑ i : ScalarModel.Lab.Letter, ∑' b,
      ‖V (o.supply.enter i (o.supply.stock.vec b)) - F i (blank.vec b)‖ ^ 2) ≤ δ) :
    RestrictedPrivacy (o.localOutput dt)
      (supportedLabels x (Metric.ball (c.length • readPoint s S) (cell S n * c.length))) δ allowed := by
  obtain ⟨U, hU, hColumns⟩ := labOpening_dated_localOutput o dt V hV
  apply labOpening_precontactPrivacy_of_holdingCut o s S n dt δ o.split.left U
    (fun B => (hU B).symm) blank F Q hF hQ hM
  simpa only [hColumns] using hδ

/-- Assemble the exact installed reader checks. The input comparison
keeps every flag, and both contact tests use its original marginal. -/
theorem labTerminalChecks_of_dated_flags (T : Installation w ι) (s : Program)
    (S : ℝ) (n : ℕ) (k : Use) (t a δ : ℝ) (D : Channel x.H (Register Report))
    (hT : Addressed T S n)
    (hD : Terminal T.modes (T.rails s k) (T.write s) ((s.coherent && s.writer) || k == .entry) D)
    (hFlags : (T.openAt s t).flags s k D (a - t) δ)
    (hPrivate : s.trial = .long → s.writer → s.accept → k ≠ .entry → reached s = false →
      RestrictedPrivacy ((T.openAt s t).localOutput (a - t))
        (supportedLabels x (Metric.ball (c.length • readPoint s S) (cell S n * c.length))) δ allowed) :
    TerminalChecks T s S n k t a δ D := by
  have hRead := labOpening_error_of_flags (T.openAt s t) s k D (a - t) δ hFlags
  refine ⟨hD, labInstalledTerminal_accessible T s k hT hD, hFlags, hRead, ?_⟩
  intro hLong hWriter hAccepted hUse
  cases hReached : reached s
  · simpa only [Bool.false_eq_true, ite_false] using hPrivate hLong hWriter hAccepted hUse hReached
  · simp only [ite_true]
    cases hCoherent : s.coherent
    · exact labContactRead_classical_of_error s k hWriter hAccepted hReached hCoherent hUse hRead
    · exact labCoherent_contactRead s k hAccepted hReached hCoherent hWriter hRead

private theorem labCall_sameTerminalMean {K : Hilbert} (rule : Rule x) (k : Command)
    {ρ σ : State x.H} (h : SameState ρ σ) {Φ : Pull x.H K} {work : ℝ}
    (hCall : rule.call k ρ Φ (stateMean ρ x.D.energy) work) :
    rule.call k σ Φ (stateMean σ x.D.energy) work := by
  have hPrice : stateMean ρ x.D.energy = stateMean σ x.D.energy := by
    unfold stateMean
    rw [trueMean, trueMean, sameLaw _ h]
  obtain ⟨D, hD, clock, hGrant⟩ := hCall
  rw [← hPrice]
  exact ⟨D, hD, clock, rule.representative hGrant σ h⟩

/-- The common rule needs one admitted presentation per tested input.
The other normal presentations have the same spectral price and receive
the same request with their original stock field substituted. -/
theorem labTerminalGrant_of_checked (T : Installation w ι) (j n : ℕ) (δ : ℝ)
    (rule : Rule x) (s : Program) (k : Use) (t a : ℝ)
    (D : Channel x.H (Register Report))
    (hChecks : TerminalChecks T s (physicalS j) n k t a δ D)
    (hCall : ∀ input ∈ allowed, ∃ ρ : State x.H,
      Reduced ((T.openAt s t).localOutput (a - t)) input ρ ∧
      rule.call (.terminal j s k t a) ρ D.pull (stateMean ρ x.D.energy) 0) :
    TerminalGrant T j n δ rule s k t a := by
  refine ⟨D, hChecks, fun input hi => ?_⟩
  obtain ⟨ρ, hρ, hAdmitted⟩ := hCall input hi
  exact ⟨⟨ρ, hρ⟩, fun σ hσ => labCall_sameTerminalMean rule _ (fun B =>
    (hρ B).trans (hσ B).symm) hAdmitted⟩

end QG.Scalar.Laboratory
