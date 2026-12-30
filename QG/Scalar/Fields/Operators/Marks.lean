import QG.Canonical.Evolution
import QG.Boson.Cut

/-! Uniform bounds at the marks of canonical histories. -/

noncomputable section
namespace QG.Scalar.Fields

open ScalarModel (Constants Chart History SmoothEnergy xNorm xWeight weightedAmp Mark prefixAt waitTime Amplitude)
open Canonical Boson

variable {c : Constants} {C : Chart c} (e : Evolution C)

theorem regular_of_goodFamily {D : Set History} (hD : GoodFamily e D)
    {d : History} (hd : d ∈ D) : Regular e d := by
  rcases hD with hcompact | ⟨d₀, hregular, rfl⟩
  · obtain ⟨margin, hmargin, hstarts⟩ := hcompact.2.1
    intro i
    obtain ⟨hy, δ, hδ, hsize, hsmall, htime⟩ := hstarts d hd i
    exact ⟨hy, δ, hδ, hsize, by linarith, by linarith⟩
  · simpa only [Set.mem_singleton_iff.mp hd] using hregular

theorem regular_restart {d : History} (hd : Regular e d) {i : ℕ} (hi : i < d.length) :
    SmoothEnergy (restart e d i) ∧
      ∃ δ ∈ Set.Ioc 0 e.small, xNorm 6 (restart e d i) ≤ δ ∧
        |waitTime d i| ≤ e.time / δ := by
  obtain ⟨hy, δ, hδ, hsize, hsmall, htime⟩ := hd ⟨i, hi⟩
  refine ⟨hy, δ, ⟨hδ, by simpa only [add_zero] using hsmall⟩, hsize, ?_⟩
  rw [le_div_iff₀ hδ]
  simpa [waitTime, hi] using htime

/-- The prefix follows the segment starting just after the indexed kick. -/
theorem follow_prefixAt {d : History} {i : ℕ} (hi : i < d.length) (s : ℝ) :
    follow e (prefixAt d i s) = segment e d i (s * waitTime d i) := by
  have htake : (d.drop i).take 1 = [d[i]] := by
    rw [List.drop_eq_getElem_cons hi]
    rfl
  rw [prefixAt, htake]
  simp [follow, Canonical.segment, restart, waitTime, hi, List.foldl_append]

theorem regular_segment_bound {d : History} (hd : Regular e d) {i : ℕ} (hi : i < d.length)
    {t : ℝ} (ht : |t| ≤ |waitTime d i|) :
    SmoothEnergy (segment e d i t) ∧ xNorm 6 (segment e d i t) ≤ e.bound * e.small := by
  obtain ⟨hy, δ, hδ, hsize, htime⟩ := regular_restart e hd hi
  have he := e.evolution (restart e d i) δ hy hsize hδ
  have ht' := ht.trans htime
  exact ⟨(he.1.2 t (abs_le.mp ht')).2.1,
    ((he.2.2 t ht').1).trans (mul_le_mul_of_nonneg_left hδ.2
      (zero_le_one.trans e.positive.2.2.2.1))⟩

theorem regular_mark_bound {d k : History} (hd : Regular e d) (hk : Mark d k) :
    SmoothEnergy (follow e k) ∧ xNorm 6 (follow e k) ≤ e.bound * e.small := by
  rcases hk with rfl | ⟨i, hi, s, hs, rfl⟩
  · change SmoothEnergy 0 ∧ xNorm 6 0 ≤ e.bound * e.small
    have hw (m : ℕ) : xWeight m 0 = 0 := by
      funext k
      simp [xWeight, weightedAmp]
    refine ⟨fun m => ?_, ?_⟩
    · change Amplitude (xWeight m 0)
      rw [hw]
      exact zero_amplitude
    · rw [xNorm, hw, normAmp_zero]
      exact mul_nonneg (zero_le_one.trans e.positive.2.2.2.1) e.positive.2.1.le
  · rw [follow_prefixAt e hi s]
    apply regular_segment_bound e hd hi
    rw [abs_mul, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hs.2

theorem mark_bound {D : Set History} (hD : GoodFamily e D) {d k : History}
    (hd : d ∈ D) (hk : Mark d k) :
    SmoothEnergy (follow e k) ∧ xNorm 6 (follow e k) ≤ e.bound * e.small :=
  regular_mark_bound e (regular_of_goodFamily e hD hd) hk

end QG.Scalar.Fields
