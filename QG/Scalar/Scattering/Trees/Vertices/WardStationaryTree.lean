import QG.Scalar.Scattering.Trees.Vertices.WardSourceConservation
import QG.Scalar.Scattering.Trees.Vertices.WardStationaryStep

/-! Exact stationarity of the canonical recursive corrections at every proper degree. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem wardPartial_stationary (c : Constants) (k : ι → Four) (u : ι → Mode)
    (hs : ∀ a i j, (u a).1 i j = (u a).1 j i)
    (hfree : ∀ a, wardEuler c k (jetSeed u) {a} = 0) (n : ℕ)
    (hn : n + 1 < Fintype.card ι)
    (hmass : ∀ A : Finset ι, 2 ≤ A.card → A.card ≤ n + 1 → squareMass k A ≠ 0) :
    ∀ A : Finset ι, A.card ≤ n + 1 → wardEuler c k (wardPartial c k u n) A = 0 := by
  induction n with
  | zero =>
    intro A hA
    by_cases h₀ : A = ∅
    · subst A
      exact wardEuler_empty c k _
    · have h₁ : A.card = 1 := by
        have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h₀)
        omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h₁
      exact hfree a
  | succ n ih =>
    intro A hA
    have hprev : ∀ B : Finset ι, B.card ≤ n + 1 → wardEuler c k (wardPartial c k u n) B = 0 :=
      ih (by omega) (fun B hB hB' => hmass B hB (by omega))
    by_cases he : A.card = n + 2
    · obtain ⟨l, hl⟩ : ∃ l, l ∉ A := by
        by_contra h
        have hU : A = Finset.univ := Finset.eq_univ_of_forall (by simpa only [not_exists, not_not] using h)
        rw [hU, Finset.card_univ] at he
        omega
      have hpr (B : Finset ι) (hB : B ⊂ A) : wardEuler c k (wardPartial c k u n) B = 0 := by
        have hBc := Finset.card_lt_card hB
        exact hprev B (by omega)
      have hU₀ := wardPartial_momentum_zero c k u n
      have hUs := wardPartial_symm c k u hs n
      have hS := WardJet.jetEulerAt_metric_symm c k (wardPartial c k u n) hU₀ hUs A
      have hD := jetEulerAt_conserved_of_proper_stationary c k (wardPartial c k u n) hU₀ hUs A l hl hpr
      exact wardPartial_step_stationary c k u n A he (hmass A (by omega) hA) hS hD
    · rw [wardPartial_step_preserve c k u n A (by omega)]
      exact hprev A (by omega)

theorem wardPartial_two_stationary_triples {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : Constants) (k : ι → Four) (u : ι → Mode)
    (hs : ∀ a i j, (u a).1 i j = (u a).1 j i)
    (hfree : ∀ a, wardEuler c k (jetSeed u) {a} = 0)
    (hn : 3 < Fintype.card ι)
    (hmass : ∀ A : Finset ι, 2 ≤ A.card → A.card ≤ 3 → squareMass k A ≠ 0)
    (A : Finset ι) (hA : A.card = 3) :
    wardEuler c k (wardPartial c k u 2) A = 0 :=
  wardPartial_stationary c k u hs hfree 2 hn hmass A (by omega)

end QG.Scalar.Scattering
