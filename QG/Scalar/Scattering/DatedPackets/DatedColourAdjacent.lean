import QG.Scalar.Scattering.DatedPackets.DatedColourStep
import QG.Scalar.Scattering.DatedPackets.DatedColourPrice

/-! Positive adjacent occupation support of a projected shell and its strong sums. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

/-- Each surviving output sector of a projected colour shell has a positive
adjacent sector in the input. -/
theorem datedColour_adjacent {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (s ℓ : ℝ)
    (I : Finset (WickVertexShellCell N)) {H : Hilbert} (S : Sectors H)
    (cap : ℕ) (F : ℕ → ℝ) (D wE wSq : ℝ) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    {m : ℕ} {v : H.E} (hv : v ∈ orderedLow S m) :
    DatedColourAdjacent S v (wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint) v) := by
  classical
  let T := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
  intro a ha
  by_contra hNo
  apply ha
  change orderedCount S a (T v) = 0
  rw [← orderedLow_sum S hv]
  simp only [map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : orderedCount S b v = 0
  · rw [hb, map_zero, map_zero]
  · have hNonadjacent : ¬∃ l : ℕ, (a = 2 + l ∧ b = 1 + l) ∨ (a = 1 + l ∧ b = 2 + l) :=
      fun hl => hNo ⟨b, hb, hl⟩
    exact DFunLike.congr_fun
      (wickVertexDyadic_projectedWindow_nonadjacent C c R ρ s ℓ I S cap F D wE wSq U hU hNonadjacent) v

/-- A strong limit of finite colour sums retains adjacent occupation support,
the resulting count bound, and the common closed energy cut. -/
theorem datedColour_pass {H : Hilbert} (S : Sectors H) {ħ E : ℝ}
    (T : ℕ → Op H) (I : ℕ → Finset ℕ) {v y : H.E} {m : ℕ}
    (hl : Tendsto (fun j => (∑ n ∈ I j, T n) v) atTop (𝓝 y))
    (hv : v ∈ orderedLow S m)
    (ha : ∀ n, DatedColourAdjacent S v (T n v))
    (he : ∀ n, (S.fock ħ).energy.P (Set.Iic E) (T n v) = T n v) :
    DatedColourAdjacent S v y ∧ y ∈ orderedLow S (m + 1) ∧
      (S.fock ħ).energy.P (Set.Iic E) y = y := by
  classical
  let z (j : ℕ) := (∑ n ∈ I j, T n) v
  have hAdj : DatedColourAdjacent S v y := by
    intro a hAy
    by_contra hNo
    have hZero (j : ℕ) : orderedCount S a (z j) = 0 := by
      simp only [z, sum_apply, map_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      by_contra hn
      exact hNo (ha n a hn)
    exact hAy (tendsto_nhds_unique (((orderedCount S a).continuous.tendsto y).comp hl)
      (tendsto_const_nhds.congr fun j => (hZero j).symm))
  refine ⟨hAdj, ?_, ?_⟩
  · intro a ha₀
    by_contra hAy
    obtain ⟨b, hb, l, hSide⟩ := hAdj a hAy
    have hb₀ : b ≤ m := le_of_not_gt fun h => hb (hv b h)
    rcases hSide with h | h <;> omega
  · let P := (S.fock ħ).energy.P (Set.Iic E)
    have hFix (j : ℕ) : P (z j) = z j := by
      simp only [z, sum_apply, map_sum, P, he]
    exact tendsto_nhds_unique ((P.continuous.tendsto y).comp hl)
      (hl.congr fun j => (hFix j).symm)

end QG.Scalar.Scattering
