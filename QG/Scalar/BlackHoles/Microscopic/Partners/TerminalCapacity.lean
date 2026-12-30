import QG.Scalar.BlackHoles.Microscopic.Partners.TerminalWords
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Order.Interval.Finset.Nat

/-! A shared interval of low frequencies for every pair sum at the terminal
contact, and a numerical lower bound on the number of resulting words. -/

noncomputable section

open QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw

namespace QG.Scalar.Microscopic

private def terminalLowInterval (a : ℕ) : Finset ℕ :=
  Finset.Icc ((2 * (a + 1) + 4) / 5) ((9 * a) / 20)

private theorem terminalLowInterval_card (a : ℕ) :
    a / 40 ≤ (terminalLowInterval a).card := by
  rw [terminalLowInterval, Nat.card_Icc]
  omega

private theorem terminalPairDebit_bounds {m n : ℕ} (i : Fin n) :
    m / n ≤ terminalPairDebit m n i ∧ terminalPairDebit m n i ≤ m / n + 1 := by
  unfold terminalPairDebit
  split <;> omega

/-- The common interval supplies an explicit ordered bank of distinct actual
terminal words at total debit `m`. -/
def terminalWordBank {s : IdleLaw.Setting} (d : Mesh s) (m : ℕ)
    (hn : 0 < terminalSize d / 2) (hm : 60 ≤ m / (terminalSize d / 2)) :
    Fin (((m / (terminalSize d / 2)) / 40).choose (terminalSize d / 2)) ↪
      {ν : IdleLaw.Word // terminal d m ν} := by
  let n := terminalSize d / 2
  let a := m / n
  let I := terminalLowInterval a
  have hI {u : ℕ} (hu : u ∈ I) : 2 * (a + 1) ≤ 5 * u ∧ 20 * u ≤ 9 * a := by
    rcases Finset.mem_Icc.mp hu with ⟨h₁, h₂⟩
    omega
  have hpos (i : Fin n) : 0 < terminalPairDebit m n i := by
    have h := (terminalPairDebit_bounds (m := m) i).1
    exact (lt_of_lt_of_le (by decide : 0 < 60) (show 60 ≤ a from hm)).trans_le h
  have hfreq (u : ℕ) (hu : u ∈ I) (i : Fin n) :
      (u : ℝ) / terminalPairDebit m n i ∈ Set.Icc 0.4 0.45 := by
    have hp : 0 < (terminalPairDebit m n i : ℝ) := by exact_mod_cast hpos i
    have hl : 2 * terminalPairDebit m n i ≤ 5 * u := by
      have h := (terminalPairDebit_bounds (m := m) i).2
      have hh := (hI hu).1
      omega
    have hh : 20 * u ≤ 9 * terminalPairDebit m n i := by
      have h := (terminalPairDebit_bounds (m := m) i).1
      have hh := (hI hu).2
      omega
    refine ⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩
    · have hc : 2 * (terminalPairDebit m n i : ℝ) ≤ 5 * (u : ℝ) := by exact_mod_cast hl
      linarith
    · have hc : 20 * (u : ℝ) ≤ 9 * (terminalPairDebit m n i : ℝ) := by exact_mod_cast hh
      linarith
  have hsep (u : ℕ) (hu : u ∈ I) (v : ℕ) (hv : v ∈ I) (i : Fin n) :
      u < terminalPairDebit m n i - v := by
    have hu' := (hI hu).2
    have hv' := (hI hv).2
    have hp := (terminalPairDebit_bounds (m := m) i).1
    have ha : 60 ≤ a := hm
    omega
  exact (Fin.castLEEmb (Nat.choose_le_choose n (terminalLowInterval_card a))).trans
    (terminalWordEmbedding d m I hn hfreq hpos hsep)

/-- Any resident basis below the displayed factorial lower bound admits
distinct terminal words at the original scalar barrier price. -/
def terminalWordBank_of_bound {s : IdleLaw.Setting} (d : Mesh s) (m : ℕ)
    (hn : 0 < terminalSize d / 2) (hm : 60 ≤ m / (terminalSize d / 2))
    (hr : (dimension d m : ℝ) ≤
      (((m / (terminalSize d / 2)) / 40 + 1 - terminalSize d / 2 : ℕ) : ℝ) ^
        (terminalSize d / 2) / ((terminalSize d / 2).factorial : ℝ)) :
    Fin (dimension d m) ↪ {ν : IdleLaw.Word // terminal d m ν} :=
  let n := terminalSize d / 2
  let a := m / n / 40
  have h : (dimension d m : ℝ) ≤ (a.choose n : ℝ) := hr.trans (Nat.pow_le_choose n a)
  (Fin.castLEEmb (show dimension d m ≤ a.choose n by exact_mod_cast h)).trans
    (terminalWordBank d m hn hm)

end QG.Scalar.Microscopic
