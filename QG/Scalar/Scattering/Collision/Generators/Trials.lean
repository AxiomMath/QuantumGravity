import QG.Scalar.Scattering.Collision.Angular.Cutoffs
import QG.Scalar.Scattering.PairComparison.Signed

/-! Initial angular trial and insertion of the ordered mixed adjustment.
The two prescribed lifts use exactly one set of cutoffs. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical

/-- Before the fixed-point step one can use the upper envelope as a trial.
No deflection equation is asserted for this initial input. -/
theorem initial_trial (c : Constants) (T L : ℝ) (hT : T ∈ Set.Ioo (0 : ℝ) 1) (hL : 0 < L)
    (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g strength : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hs : 0 < strength) :
    ∃ A : CollisionData, WindowSeparation A c ∧ A.χ = step ∧ A.μ = μ ∧
      A.contact = contact ∧ A.fixedPoint = g ∧ A.strength = strength ∧ A.u = trialCharge g ∧
      A.bump = ⇑bump ∧ A.adjust = 0 ∧ A.ratio = ratio ∧
      (∀ n, A.R n < budget n) ∧ max (A.R 5) A.Rs < L ∧
      ∀ m > (0 : ℝ), c.vertex * m ≤ max (A.R 5) A.Rs → c.G * m ^ 2 / c.hbar < T := by
  obtain ⟨hu, hc, hz, hi⟩ := trialCharge_spec g hg
  exact chooseCaps c T L hT hL budget hb μ contact g strength hμ hg hs (trialCharge g) 0
    hu hc hz hi (fun _ => contDiffOn_const) (fun _ _ => rfl)
    ⟨0, 0, Eventually.of_forall fun t => by simp⟩

structure Adjustment where
  β : ℝ → ℝ
  smooth : ∀ n : ℕ, ContDiffOn ℝ n β (Set.Ioi 0)
  support : ∃ T ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ T, β t = 0
  order : ∃ b B : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), |β t| ≤ B * t ^ 3 * (1+|Real.log t|)^b

def adjusted (A : CollisionData) (δ : Adjustment) : CollisionData :=
  { A with
    adjust := δ.β
    adjustment := ⟨fun n => ⟨(A.adjustment.1 n).1, δ.smooth n⟩, A.adjustment.2.1,
      A.adjustment.2.2.1, A.adjustment.2.2.2.1, δ.support, δ.order⟩ }

theorem adjusted_windows (A : CollisionData) (δ : Adjustment) (c : Constants)
    (h : WindowSeparation A c) : WindowSeparation (adjusted A δ) c := by
  obtain ⟨ho, hp, t, ht, _, hcuts⟩ := h
  obtain ⟨u, hu, hβ⟩ := δ.support
  exact ⟨ho, hp, max t u, ⟨ht.1.trans_le (le_max_left _ _), max_lt ht.2 hu.2⟩,
    fun s hs => hβ s ((le_max_right _ _).trans hs),
    fun m hm hR => (hcuts m hm hR).trans_le (le_max_left _ _)⟩

theorem adjusted_pair (A : CollisionData) (δ : Adjustment) (c : Constants) :
    pairKernel (adjusted A δ) c false = pairKernel A c false := by
  funext p q i j
  simp only [pairKernel, Bool.false_eq_true, false_and, ite_false]
  rfl

theorem adjusted_reference (A : CollisionData) (δ : Adjustment) (c : Constants) :
    prescribedBlock (adjusted A δ) c false = prescribedBlock A c false := by
  rw [prescribed_false, prescribed_false, adjusted_pair]
  rfl

theorem adjusted_ordered (A : CollisionData) (δ : Adjustment) (c : Constants) (t : ℝ) :
    orderedSG c (adjusted A δ) t = orderedSG c A t := by
  unfold orderedSG
  rw [adjusted_pair]

end QG.Scalar.Scattering
