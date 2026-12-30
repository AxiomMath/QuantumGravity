import QG.Approximation.Symbols.Polygon

/-! Assign all small slots by the diagonal entries, then the two remaining slots by a single off-diagonal zero. The probes are transverse without requiring a generic-angle exclusion. -/

noncomputable section
open Set Finset
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel

namespace Polygon
variable {n : ℕ} {B : ℝ} (P : Polygon n B) {i j : Fin n}

theorem small_match (h : P.small i) (hc : ComparableRadii B (P.points j) (P.points i)) : j = i := by
  have hh := P.norm_small h
  obtain ⟨h₁,h₂⟩ := hc
  rw [hh] at h₁ h₂
  by_cases hj : P.small j
  · rw [P.norm_small hj] at h₁ h₂
    rcases lt_trichotomy j.val i.val with hl|he|hl
    · exact False.elim ((radius_sep P.positive hl).not_ge h₂)
    · exact Fin.ext he
    exact False.elim ((radius_sep P.positive hl).not_ge h₁)
  exact False.elim ((radius_sep P.positive i.isLt).not_ge ((P.norm_large hj).trans h₁))

theorem identifies : Identifies B P.points := by
  intro k hg σ hs hl
  have hc (i : Fin n) : ComparableRadii B (P.points (σ i)) (P.points i) := by
    simpa only [ComparableRadii,gram_norm hg i] using hs i
  have he (i : Fin n) (h : P.small i) := P.small_match h (hc i)
  have hn (i : Fin n) : k i ≠ 0 :=
    norm_pos_iff.mp ((gram_norm hg i).symm ▸ norm_pos_iff.mpr (P.nonzero i))
  have hz (i : Fin n) : ⟪P.points i,P.points P.pivot⟫_ℝ = 0 ↔
      ⟪P.points (σ i),P.points P.pivot⟫_ℝ = 0 := by
    have ho := congrFun hg (i,P.pivot)
    simp only [gram,neg_inj] at ho
    have h := OverLine.dot (hn i) (hn P.pivot) (hl i) (hl P.pivot)
    rwa [ho,he _ P.pivot_small] at h
  funext i
  change σ i = i
  by_cases hi : P.small i
  · exact he _ hi
  by_cases hj : P.small (σ i)
  · exact (P.small_match hj ⟨(hc i).2,(hc i).1⟩).symm
  rcases P.large hi with rfl|rfl
  · rcases P.large hj with hu|hv
    · exact hu
    have h := (hz _).mp (P.upper_small P.pivot_small)
    rw [hv] at h
    exact False.elim (P.lower_pivot h)
  rcases P.large hj with hu|hv
  · have h := hz P.lower
    rw [hu] at h
    exact False.elim (P.lower_pivot (h.mpr (P.upper_small P.pivot_small)))
  exact hv

def probes (i : Fin n) := if P.small i then P.upper else P.pivot

theorem transverse (i : Fin n) : ¬OverLine (P.points (P.probes i)) (P.points i) := by
  rw [probes]
  split
  · next hi => exact not_line_of_perp (P.nonzero _) (P.upper_small hi)
  next hi =>
    intro h
    have ha : axis 2 ≠ 0 := by simp [axis]
    have he := (OverLine.dot (P.nonzero P.pivot) ha h ⟨1,(one_smul _ _).symm⟩).mp
      (P.height_small P.pivot_small)
    have hn := (radius_pos P.positive n).ne'
    rcases P.large hi with rfl|rfl
    · exact hn (P.height_upper.symm.trans he)
    exact neg_ne_zero.mpr hn (P.height_lower.symm.trans he)

end Polygon

def arranged {n a b : ℕ} (P : Polygon n (2*outerSpan a b)) (d : Fin n → ℕ) :
    Arrangement a b n where
  center := P.points
  probe := P.probes
  power := d
  sum_zero := P.sum_zero
  nonzero := P.nonzero
  transverse := P.transverse
  unique := P.identifies

end QG.Approximation
