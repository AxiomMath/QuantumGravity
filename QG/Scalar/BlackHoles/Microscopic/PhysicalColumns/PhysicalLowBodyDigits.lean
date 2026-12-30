import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLowBodyWave
import QG.Canonical.BlackHoles.BodyPlacement

/-! Disjoint frequency digits of the original two-leg low bodies. -/

noncomputable section

open MeasureTheory Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.Boson QG.Scalar.Binding
open QG.Canonical
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalLowBodyDigits

open PhysicalLowBodyModes (band bands_disjoint modeIn modeIn_support)
open PhysicalLowBodyWave (packet vector vector_two vector_other)
open QG.Scalar.Binding (reserveProfiles_disjoint)
open private dilation dilation_pos from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLowBodyModes
open private legs lower upper orderedWave half_symmetrized from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLowBodyWave

variable (H : Harmonics) (s : IdleLaw.Setting)

def digitBand (upper : Bool) (j : ℕ) : Set ℝ :=
  band s upper ∩ {ν | dilation (reserve H) s upper * ν ∈ tsupport ((reserve H).g 0 (j + 40))}

theorem digitBand_subset (upper : Bool) (j : ℕ) : digitBand H s upper j ⊆ band s upper :=
  inter_subset_left

theorem digitBand_disjoint (upper : Bool) {i j : ℕ} (hne : i ≠ j) :
    Disjoint (digitBand H s upper i) (digitBand H s upper j) := by
  apply Set.disjoint_left.mpr
  intro ν hi hj
  apply Set.disjoint_left.mp (reserveProfiles_disjoint (reserve H)
    (show ((0 : ℕ), i + 40) ≠ (0, j + 40) from fun h =>
      hne (Nat.add_right_cancel (congrArg Prod.snd h)))) hi.2 hj.2

variable {c : Constants}

theorem modeIn_digitBand (upper : Bool) (j : ℕ) (m : Fin 5) {k : Space3} {σ : Component}
    (hn : modeIn (reserve H) c s upper j m k σ ≠ 0) :
    frequency c k ∈ digitBand H s upper j := by
  let D := dilation (reserve H) s upper
  have hD : 0 < D := dilation_pos (reserve H) s upper
  have hn' : QG.Scalar.Binding.ReservedRegister.reservedMode (reserve H) c 0 (j + 40) m (D • k) σ ≠ 0 := by
    intro hz
    exact hn (by simp only [modeIn, dilate, D, hz, mul_zero])
  refine ⟨(modeIn_support c s H upper j m hn).1, ?_⟩
  have he : frequency c (D • k) = D * frequency c k := by
    simp only [frequency, norm_smul, Real.norm_eq_abs, abs_of_pos hD]
    ring
  change D * frequency c k ∈ tsupport ((reserve H).g 0 (j + 40))
  rw [← he]
  exact (QG.Scalar.Binding.ReservedRegister.reservedMode_support (reserve H) c 0 (j + 40)
    m (D • k) σ hn').1

private theorem ordered_digit {j : ℕ} {flip : Bool} {k : Shell 2} {σ : Spins 2}
    (h : orderedWave (c := c) H s j flip k σ ≠ 0) :
    frequency c (k 0) ∈ digitBand H s flip (if flip then 0 else j) ∧
      frequency c (k 1) ∈ digitBand H s (!flip) (if flip then j else 0) := by
  obtain ⟨m, _, hm⟩ : ∃ m ∈ (Finset.univ : Finset (Fin 5)),
      productSector (legs (c := c) H s j m flip) k σ ≠ 0 := by
    by_contra! hz
    apply h
    exact Finset.sum_eq_zero hz
  have hm' : legs (c := c) H s j m flip 0 (k 0) (σ 0) *
      legs (c := c) H s j m flip 1 (k 1) (σ 1) ≠ 0 := by
    simpa only [productSector, Fin.prod_univ_two] using hm
  have h₀ := left_ne_zero_of_mul hm'
  have h₁ := right_ne_zero_of_mul hm'
  cases flip
  · exact ⟨modeIn_digitBand H s false j m h₀, modeIn_digitBand H s true 0 m h₁⟩
  · exact ⟨modeIn_digitBand H s true 0 m h₀, modeIn_digitBand H s false j m h₁⟩

/-- Each nonzero sample of an original low body has exactly its two
selected frequency digits, in either symmetric order. -/
theorem vector_digits (x : Realized c) (j : ℕ) :
    BodyPlacement.Supported x (vector H s x j) (fun n k _ =>
      ∃ E : Fin 2 ≃ Fin n, ∀ i : Fin 2, frequency c (k (E i)) ∈ digitBand H s (decide (i = 1)) (if i = 1 then 0 else j)) := by
  intro n
  by_cases hn : n = 2
  · subst n
    filter_upwards [vector_two H s x j] with k hk σ hσ
    rw [hk, packet, half_symmetrized] at hσ
    have hprod := right_ne_zero_of_mul hσ
    have hbranches : orderedWave (c := c) H s j false k σ ≠ 0 ∨
        orderedWave (c := c) H s j true k σ ≠ 0 := by
      by_contra! hz
      exact hprod (by simp [hz.1,hz.2])
    rcases hbranches with h | h
    · obtain ⟨h₀,h₁⟩ := ordered_digit H s h
      refine ⟨Equiv.refl _, ?_⟩
      intro i
      fin_cases i
      · exact h₀
      · exact h₁
    · obtain ⟨h₀,h₁⟩ := ordered_digit H s h
      refine ⟨Equiv.swap 0 1, ?_⟩
      intro i
      fin_cases i
      · simpa using h₁
      · simpa using h₀
  · filter_upwards [vector_other H s x j n hn] with k hk σ hσ
    exact (hσ (congrFun hk σ)).elim

end QG.Scalar.Microscopic.PhysicalLowBodyDigits
