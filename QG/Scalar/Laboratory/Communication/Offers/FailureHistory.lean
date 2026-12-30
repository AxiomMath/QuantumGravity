import QG.Scalar.Laboratory.Communication.Offers.FailureTransfer
import QG.Scalar.BlackHoles.Records.Memory.Processing

/-! The aperture column budgets give reached states with the literal confidence predicate. -/

noncomputable section

open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Recognition Witness Records

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι : Type} {A : OscFrame w ι} {j d : ℕ} {K : Hilbert}

variable (Z : Aperture w j d) (V : x.H.E →L[ℂ] K.E)
  (hV : ∀ u, ev u (apertureFailure Z) = ((‖V u‖ ^ 2 : ℝ) : ℂ))
include hV

/-- An actual bare wait has a reduced presentation satisfying aperture confidence. -/
theorem before_aperture_confidence (ρ : State x.H) (a : ℝ) {B ε : ℝ}
    (hColumns : (∑' i, ENNReal.ofReal (‖V (bareColumn ρ j a i)‖ ^ 2)) ≤ ENNReal.ofReal B)
    (hBudget : B ≤ ε ^ 2) :
    ∃ σ, Reduced (waitMap x ((a + physicalS j) * c.length)) ρ σ ∧ confidence Z σ ε := by
  let σ := inFrame (x.wait ((a + physicalS j) * c.length)) ρ
  have hOut : Reduced (waitMap x ((a + physicalS j) * c.length)) ρ σ := by
    intro T
    exact pushed _ _ _
  refine ⟨σ, hOut, confidence_of_aperture_failure Z σ ?_⟩
  exact (before_aperture_failure_probability_le Z V hV (le_max_left 0 B) hOut
    (hColumns.trans (ENNReal.ofReal_le_ofReal (le_max_right 0 B)))).trans
    (max_le (sq_nonneg _) hBudget)

private theorem flagged_aperture_confidence {β : Type} [Fintype β] {L : Hilbert}
    (supply : Supply β x.H L) (J : Split x.H (Register (Option β)) L)
    (b₀ b₁ : β → Op x.H)
    (hEnter : ∀ l v, supply.enter l v = J.pair (b₀ l v) (ket none) + J.pair (b₁ l v) (ket (some l)))
    {ρ : State x.H} {t a B ε : ℝ}
    (hStock : Reduced (waitMap x ((t + physicalS j) * c.length)) ρ supply.stock)
    (hColumns₀ : ∀ l, (∑' i, ENNReal.ofReal
      (‖V (x.wait (c.length * (a - t)) (b₀ l (bareColumn ρ j t i)))‖ ^ 2)) ≤ ENNReal.ofReal B)
    (hColumns₁ : ∀ l, (∑' i, ENNReal.ofReal
      (‖V (x.wait (c.length * (a - t)) (b₁ l (bareColumn ρ j t i)))‖ ^ 2)) ≤ ENNReal.ofReal B)
    (hBudget : 2 * (Fintype.card β : ℝ) * B ≤ ε ^ 2) (input : State (Register β)) :
    ∃ σ, Reduced (supply.output.pull ∘ J.left.pull ∘ waitMap x (c.length * (a - t))) input σ ∧
      confidence Z σ ε := by
  let C := postChannel (postChannel supply.output J.left) (rotation (x.wait (c.length * (a - t))))
  obtain ⟨σ, hσ⟩ := channelState C input
  have hOut : Reduced (supply.output.pull ∘ J.left.pull ∘ waitMap x (c.length * (a - t))) input σ := by
    intro T
    simpa only [C, postChannel_pull, rotationPull, waitMap, Function.comp_apply] using (hσ T).symm
  refine ⟨σ, hOut, confidence_of_aperture_failure Z σ ?_⟩
  have hBound := ENNReal.ofReal_le_ofReal (le_max_right 0 B)
  refine (flagged_aperture_failure_probability_le Z V hV supply J b₀ b₁ hEnter
    (le_max_left 0 B) hStock hOut (fun l => (hColumns₀ l).trans hBound)
    (fun l => (hColumns₁ l).trans hBound)).trans ?_
  rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
  exact max_le (sq_nonneg _) hBudget

/-- Both physical flags of the main opening give confidence for every mixed input. -/
theorem opening_aperture_confidence (o : Opening A) {ρ : State x.H} {t a B ε : ℝ}
    (hStock : Reduced (waitMap x ((t + physicalS j) * c.length)) ρ o.supply.stock)
    (hColumns : ∀ l (accept : Bool), let f := if accept then none else some l
      (∑' i, ENNReal.ofReal (‖V (x.wait (c.length * (a - t))
        (branch o l f (bareColumn ρ j t i)))‖ ^ 2)) ≤ ENNReal.ofReal B)
    (hBudget : 2 * (Fintype.card ScalarModel.Lab.Letter : ℝ) * B ≤ ε ^ 2)
    (input : State (Register ScalarModel.Lab.Letter)) :
    ∃ σ, Reduced (o.localOutput (a - t)) input σ ∧ confidence Z σ ε := by
  have h := flagged_aperture_confidence Z V hV o.supply o.split
    (fun l => branch o l none) (fun l => branch o l (some l))
    (fun l u => by
      simp only [ScalarModel.Lab.branch, ite_true]
      exact o.branches l u)
    hStock (fun l => hColumns l true) (fun l => hColumns l false) hBudget input
  simpa only [Opening.localOutput, mul_comm c.length] using h

/-- Both physical flags of a fresh opening give confidence for every mixed input
of its finite register. -/
theorem trial_aperture_confidence {β : Type} [Fintype β]
    {press : β → (ι → ℕ) → ι → ℕ} (o : Fresh A press) {ρ : State x.H} {t a B ε : ℝ}
    (hStock : Reduced (waitMap x ((t + physicalS j) * c.length)) ρ o.supply.stock)
    (hColumns : ∀ l (accept : Bool), let f := if accept then none else some l
      (∑' i, ENNReal.ofReal (‖V (x.wait (c.length * (a - t))
        (freshBranch o l f (bareColumn ρ j t i)))‖ ^ 2)) ≤ ENNReal.ofReal B)
    (hBudget : 2 * (Fintype.card β : ℝ) * B ≤ ε ^ 2)
    (input : State (Register β)) :
    ∃ σ, Reduced (o.output (a - t)) input σ ∧ confidence Z σ ε := by
  refine flagged_aperture_confidence Z V hV o.supply o.split (fun l => freshBranch o l none)
    (fun l => freshBranch o l (some l)) (fun l u => ?_) hStock
    (fun l => hColumns l true) (fun l => hColumns l false) hBudget input
  simp only [freshBranch, ite_true]
  exact o.offer l u

end QG.Scalar.Measurements.Laboratory
