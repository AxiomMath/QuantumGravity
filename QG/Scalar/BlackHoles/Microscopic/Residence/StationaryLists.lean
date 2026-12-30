import QG.Scalar.BlackHoles.Microscopic.Residence.ContactAddresses

/-! Finite ambient bin lists for the canonical main and low mass regimes.
The low list is formed before rounding so repeated rounded bins are counted once. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical

namespace QG.Scalar.Microscopic

variable {s : IdleLaw.Setting} (d : Mesh s)

private def lowOscillator (m n : ℕ) : Bin :=
  (monopole, Driven.nearest ((n * (2 * Real.pi) / length₂ s) / (IdleLaw.mass s m * spacing s)))

private def candidates (m : ℕ) : Finset Bin :=
  if main d m then
    d.list.product (Finset.range (⌊d.high / (s.2.1 * spacing s)⌋₊ + 1))
  else
    (Finset.range (⌊(0.2 : ℝ) * length₂ s / (2 * Real.pi)⌋₊ + 1)).image
      (lowOscillator (s := s) m)

/-- The list appearing in `Stationary.listed`, with no repeated bins. -/
def stationaryList (m : ℕ) : Finset Bin := (candidates d m).filter (listed d m)

theorem stationaryList_spec (hM : 0 < s.2.1) (hL : 0 < length₂ s) (m : ℕ) (i : Bin) :
    i ∈ stationaryList d m ↔ listed d m i := by
  rw [stationaryList, Finset.mem_filter]
  refine ⟨And.right, fun hi => ⟨?_, hi⟩⟩
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hM hL)
  obtain ⟨hpositive, hb⟩ := hi
  by_cases hm : main d m
  · have h : i.1 ∈ d.list ∧ s.2.1 * IdleLaw.mass s i.2 ∈ Set.Icc d.low d.high := by
      simpa only [ite_eq_left hm] using hb
    rw [candidates, ite_eq_left hm]
    change i ∈ d.list ×ˢ Finset.range (⌊d.high / (s.2.1 * spacing s)⌋₊ + 1)
    rw [Finset.mem_product]
    refine ⟨h.1, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))⟩
    apply (le_div_iff₀ (mul_pos hM hs)).mpr
    simpa only [IdleLaw.mass, mul_left_comm] using h.2.2
  · have h : lowRange d m ∧ i.1 = monopole ∧ ∃ n : ℕ,
        let y := n * 2 * Real.pi / length₂ s
        y ∈ Set.Icc (0.1:ℝ) 0.2 ∧ Driven.nearest (y / (IdleLaw.mass s m * spacing s)) = i.2 := by
      simpa only [ite_eq_right hm] using hb
    obtain ⟨_, hmon, n, hn, hbin⟩ := h
    rw [candidates, ite_eq_right hm, Finset.mem_image]
    refine ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), ?_⟩
    · apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) * Real.pi)).mpr
      have hhi := (div_le_iff₀ hL).mp hn.2
      simpa only [mul_assoc] using hhi
    · refine Prod.ext hmon.symm ?_
      simpa only [lowOscillator, mul_assoc] using hbin

end QG.Scalar.Microscopic
