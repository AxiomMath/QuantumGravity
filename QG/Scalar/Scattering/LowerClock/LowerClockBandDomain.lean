import QG.Scalar.Scattering.LowerClock.LowerClockOrdinarySections
import QG.Scalar.Scattering.LowerClock.LowerClockBandSections

/-! All canonical active blocks admit their two radial sections on the cut. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands LogMass

variable {c : Constants} {x : Realized c}

private theorem lowerClock_zeroSections (p : Packets x) (ϑ : Cutoff) {w : Option ℝ}
    (hw : WidthValid w) (a b n : ℕ) (u v : x.H.E) :
    RadialForms.Sections x (RadialForms.active p ϑ w (0 : KernelRS (2+a) (2+b)))
      (RadialForms.activeDomain p ϑ w 0) n u v := by
  apply activeRadialSections_of_finiteIntegral p ϑ hw a b n (0 : KernelRS (2+a) (2+b))
    (fun _ _ => measurable_const)
  all_goals
    intro e
    simp [contraction]

private theorem lowerClock_zeroSections_of_eq (p : Packets x) (ϑ : Cutoff) {w : Option ℝ}
    (hw : WidthValid w) (a b n : ℕ) (u v : x.H.E) {K : KernelRS (2+a) (2+b)}
    (hK : K = 0) :
    RadialForms.Sections x (RadialForms.active p ϑ w K)
      (RadialForms.activeDomain p ϑ w K) n u v := by
  rw [hK]
  exact lowerClock_zeroSections p ϑ hw a b n u v

private theorem lowerClock_originalHigh (A : CollisionData) (c : Constants)
    (w : ℝ → ℝ) {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (h : 4 ≤ r ∨ 4 ≤ s) :
    originalLaw A c w r s = 0 := by
  rcases r with _ | _ | _ | _ | r <;> rcases s with _ | _ | _ | _ | s
  all_goals first | omega | rfl

private theorem lowerClock_otherHigh (A : CollisionData) (c : Constants)
    (w : ℝ → ℝ) {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (h : 4 ≤ r ∨ 4 ≤ s) :
    otherLaw A c w r s = 0 := by
  rcases r with _ | _ | _ | _ | r <;> rcases s with _ | _ | _ | _ | s
  all_goals first | omega | rfl

private theorem lowerClock_originalSections (p : Packets x) (d : Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (ϑ : Cutoff) {B : ℝ}
    (hB : B ∈ Ioo (0 : ℝ) (min (c.mass / 2) c.vertex⁻¹))
    (k a b n N : ℕ) (u v : x.H.E) :
    let w := some (width d (2*k+1))
    let K := block d A c (2*k+1) (2+a) (2+b)
    RadialForms.Sections x (RadialForms.active p ϑ w K)
      (RadialForms.activeDomain p ϑ w K) n (LowerClock.cut x B N u) (LowerClock.cut x B N v) := by
  dsimp only
  have hm := lowerClock_cut_markedBand_sections p d A hA hS ϑ hB true k n N u v
  dsimp only at hm
  have hz := lowerClock_zeroSections_of_eq p ϑ (w := some (width d (2*k+1))) (width_bounds d _)
  rcases a with _ | _ | a <;> rcases b with _ | _ | b
  · exact lowerClock_pairBand_sections p d A ϑ B k N n u v
  · exact hm.1
  · exact hz 0 (b+2) n _ _ (by rw [block_original]; exact lowerClock_originalHigh A c _ (by omega) (by omega) (by omega))
  · exact hm.2
  · exact hz 1 1 n _ _ (by rw [block_original]; rfl)
  · exact hz 1 (b+2) n _ _ (by rw [block_original]; exact lowerClock_originalHigh A c _ (by omega) (by omega) (by omega))
  · exact hz (a+2) 0 n _ _ (by rw [block_original]; exact lowerClock_originalHigh A c _ (by omega) (by omega) (by omega))
  · exact hz (a+2) 1 n _ _ (by rw [block_original]; exact lowerClock_originalHigh A c _ (by omega) (by omega) (by omega))
  · exact hz (a+2) (b+2) n _ _ (by rw [block_original]; exact lowerClock_originalHigh A c _ (by omega) (by omega) (by omega))

private theorem lowerClock_otherSections (p : Packets x) (d : Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (ϑ : Cutoff) {B : ℝ}
    (hB : B ∈ Ioo (0 : ℝ) (min (c.mass / 2) c.vertex⁻¹))
    (k a b n N : ℕ) (u v : x.H.E) :
    let w := some (width d ((2*k+1)+1))
    let K := block d A c ((2*k+1)+1) (2+a) (2+b)
    RadialForms.Sections x (RadialForms.active p ϑ w K)
      (RadialForms.activeDomain p ϑ w K) n (LowerClock.cut x B N u) (LowerClock.cut x B N v) := by
  dsimp only
  have hm := lowerClock_cut_markedBand_sections p d A hA hS ϑ hB false k n N u v
  dsimp only at hm
  have hz := lowerClock_zeroSections_of_eq p ϑ
    (w := some (width d ((2*k+1)+1))) (width_bounds d _)
  rcases a with _ | _ | a <;> rcases b with _ | _ | b
  · exact hz 0 0 n _ _ (by rw [block_other]; rfl)
  · exact hm.1
  · exact hz 0 (b+2) n _ _ (by rw [block_other]; exact lowerClock_otherHigh A c _ (by omega) (by omega) (by omega))
  · exact hm.2
  · exact hz 1 1 n _ _ (by rw [block_other]; rfl)
  · exact hz 1 (b+2) n _ _ (by rw [block_other]; exact lowerClock_otherHigh A c _ (by omega) (by omega) (by omega))
  · exact hz (a+2) 0 n _ _ (by rw [block_other]; exact lowerClock_otherHigh A c _ (by omega) (by omega) (by omega))
  · exact hz (a+2) 1 n _ _ (by rw [block_other]; exact lowerClock_otherHigh A c _ (by omega) (by omega) (by omega))
  · exact hz (a+2) (b+2) n _ _ (by rw [block_other]; exact lowerClock_otherHigh A c _ (by omega) (by omega) (by omega))

theorem lowerClock_allBandDomain (p : Packets x) (d : Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (ϑ : Cutoff) {B : ℝ} (hB : B ∈ Ioo (0 : ℝ) (min (c.mass / 2) c.vertex⁻¹))
    (j N : ℕ) (u v : x.H.E) :
    LowerClock.bandDomain p A ϑ d j N (LowerClock.cut x B N u) (LowerClock.cut x B N v) := by
  intro i hi l hl n hn
  obtain ⟨a, ha⟩ : ∃ a, i-n = 2+a :=
    ⟨i-n-2, by have := Finset.mem_range.mp hn; omega⟩
  obtain ⟨b, hb⟩ : ∃ b, l-n = 2+b :=
    ⟨l-n-2, by have := Finset.mem_range.mp hn; omega⟩
  let U := LowerClock.cut x B N u
  let V := LowerClock.cut x B N v
  change RadialForms.Sections x (RadialForms.active p ϑ (some (width d j))
      (block d A c j (i-n) (l-n))) (RadialForms.activeDomain p ϑ (some (width d j))
      (block d A c j (i-n) (l-n))) n U V
  rw [ha, hb]
  rcases j with _ | j
  · exact lowerClock_ordinarySections p A hrows ϑ a b n N hB.1 u v
  · rcases Nat.mod_two_eq_zero_or_one j with h | h
    · obtain ⟨k, rfl⟩ : ∃ k, j = 2*k := ⟨j / 2, by omega⟩
      exact lowerClock_originalSections p d A hA hS ϑ hB k a b n N u v
    · obtain ⟨k, rfl⟩ : ∃ k, j = 2*k+1 := ⟨j / 2, by omega⟩
      exact lowerClock_otherSections p d A hA hS ϑ hB k a b n N u v

end QG.Scalar.Scattering
