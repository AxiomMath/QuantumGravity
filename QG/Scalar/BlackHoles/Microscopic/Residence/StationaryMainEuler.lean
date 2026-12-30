import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryMainInnovation
import QG.Scalar.BlackHoles.Microscopic.Residence.StrictPathAncestry
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryEulerDrift

/-! Compare each literal retained main-list path with the finite-design
Euler reference on the same visits, before its first low-list source. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical

namespace QG.Scalar.Microscopic.StationaryFirstZeroTrace

open MainMassDrift MainMassTruncation StrictHaarTree
open private childWord installed from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier} {initial : ℕ}
  (A : Allocation d) (root : UpperLevel (d := d) initial)
  (G : StationaryContactData d) (E : ExteriorFallbackMargins d)

local notation "T" => upperTree A root
local notation "gate" => installed A (F := F) (identityData (initial := initial) G) E

private theorem main_ancestor (hs : 0 ≤ spacing s) (N : ℕ) (v : (T).Node N)
    (hv : main d ((T).level N v).val) {i : ℕ} (hi : i ≤ N) :
    main d ((T).level i (ancestor T N v i hi)).val := by
  induction N with
  | zero =>
    have hi₀ : i = 0 := by omega
    subst i
    simpa using hv
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | ht
    · simpa using hv
    · have hs' : IdleLaw.mass s ((T).level (N+1) v).val ≤
          IdleLaw.mass s ((T).level N ((T).parent N v)).val :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((T).descends N v).le) hs
      have hp : main d ((T).level N ((T).parent N v)).val :=
        ((T).level N ((T).parent N v)).property.2.1.resolve_right fun hlow =>
          hlow.2.not_ge (hv.1.trans hs')
      rw [ancestor_of_lt T v (show i ≤ N by omega)]
      exact ih _ hp (by omega)

private theorem normalized_child_debit {M : ℝ} (hM : 0 < M) (i : ℕ) (v : (T).Node (i+1)) :
    IdleLaw.mass s ((T).level (i+1) v).val / M - IdleLaw.mass s ((T).level i ((T).parent i v)).val / M =
      -scaledDebit s M (childWord A root i ((T).parent i v) ⟨v, rfl⟩).val / M ^ 2 := by
  rcases v with ⟨p, w⟩
  let m := ((T).level i p).val
  let α := w.val.val
  change IdleLaw.mass s (m - index α) / M - IdleLaw.mass s m / M = -scaledDebit s M α / M ^ 2
  have hi : index α ≤ m := w.val.property.2
  simp only [scaledDebit, IdleLaw.mass, Nat.cast_sub hi]
  field_simp
  ring

/-- A retained path in the main interval at visit `N` obeys the Euler
comparison if its actual increments were unclipped and both centered
excursions were small. The reference update and conditional-mean error
are expressed in normalized mass units. -/
theorem mainEuler_path_le (N : ℕ) (v : (T).Node N) (reference : ℕ → ℝ) (drift : ℝ → ℝ)
    (hs : 0 ≤ spacing s) (hM : 0 < s.2.1) {C slope ε bmean bref : ℝ}
    (hslope : 0 ≤ slope) (hε : 0 ≤ ε) (hbmean : 0 ≤ bmean) (hbref : 0 ≤ bref)
    (hmain : main d ((T).level N v).val)
    (hclip : ¬ hasRejectedEdge T (mainClipEvent A root C) N v)
    (hplus : innovationMax T (mainInnovation A root (F := F) G E C) N v ≤ ε)
    (hminus : innovationMax T (fun i a => -mainInnovation A root (F := F) G E C i a) N v ≤ ε)
    (hmeans : ∀ m, main d m →
      |-clippedMean gate m s.2.1 C / s.2.1^2 -
        length₂ s / s.2.1^2 * drift (IdleLaw.mass s m / s.2.1)| ≤ bmean)
    (href : ∀ i < N, |reference (i+1) - reference i - length₂ s / s.2.1^2 * drift (reference i)| ≤ bref)
    (hlip : ∀ i < N, ∀ m, main d m →
      |drift (IdleLaw.mass s m / s.2.1) - drift (reference i)| ≤
        slope * |IdleLaw.mass s m / s.2.1 - reference i|) :
    let step := length₂ s / s.2.1^2
    let noise := ε / s.2.1^2
    |IdleLaw.mass s ((T).level N v).val / s.2.1 - reference N| ≤
      (|IdleLaw.mass s root.val / s.2.1 - reference 0| +
        N * (step * slope * noise + (bmean + bref))) * Real.exp (N * (step * slope)) + noise := by
  let M := s.2.1
  let step := length₂ s / M^2
  let inc := mainInnovation A root (F := F) G E C
  let pos (i : ℕ) (hi : i ≤ N) := ancestor T N v i hi
  let price (i : ℕ) : ℝ := if hi : i ≤ N then IdleLaw.mass s ((T).level i (pos i hi)).val / M else 0
  let centered (i : ℕ) : ℝ := if hi : i ≤ N then innovationSum T inc i (pos i hi) / M^2 else 0
  let mean (i : ℕ) : ℝ := if hi : i ≤ N then -clippedMean gate ((T).level i (pos i hi)).val M C / M^2 else 0
  let rest (i : ℕ) := mean i - step * drift (price i) - (reference (i+1) - reference i - step * drift (reference i))
  have hprice (i : ℕ) (hi : i ≤ N) : price i = IdleLaw.mass s ((T).level i (pos i hi)).val / M := dite_eq_left hi
  have hmean (i : ℕ) (hi : i ≤ N) : mean i = -clippedMean gate ((T).level i (pos i hi)).val M C / M^2 := dite_eq_left hi
  have hcenter (i : ℕ) (hi : i ≤ N) : centered i = innovationSum T inc i (pos i hi) / M^2 := dite_eq_left hi
  have hmain_at (i : ℕ) (hi : i ≤ N) : main d ((T).level i (pos i hi)).val := main_ancestor A root hs N v hmain hi
  have hnoise (i : ℕ) (hi : i ≤ N) : |centered i| ≤ ε / M^2 := by
    rw [hcenter i hi, abs_div, abs_of_nonneg (sq_nonneg M)]
    exact div_le_div_of_nonneg_right (ancestor_innovationSum_abs_le T inc N v hplus hminus hi) (sq_nonneg M)
  have hdef (i : ℕ) (hi : i < N) : |rest i| ≤ bmean + bref := by
    dsimp only [rest]
    have htriangle := abs_sub_le (mean i - step * drift (price i)) 0
      (reference (i+1) - reference i - step * drift (reference i))
    simp only [sub_zero, zero_sub, abs_neg] at htriangle
    refine htriangle.trans (add_le_add ?_ (href i hi))
    rw [hprice i hi.le, hmean i hi.le]
    exact hmeans _ (hmain_at i hi.le)
  have hlip' (i : ℕ) (hi : i < N) :
      |drift (price i) - drift (reference i)| ≤ slope * |price i - reference i| := by
    rw [hprice i hi.le]
    exact hlip i hi _ (hmain_at i hi.le)
  have hcast (i : ℕ) (hi : i < N) :
      price (i+1) - price i = (centered (i+1) - centered i) + mean i := by
    have hin : i + 1 ≤ N := by omega
    let b := pos (i+1) hin
    let p := (T).parent i b
    have hp : p = pos i hi.le := ancestor_parent T N v hi
    let m := ((T).level i p).val
    let α := (childWord A root i p ⟨b,rfl⟩).val
    have hm : main d m := by simpa only [m, hp] using hmain_at i hi.le
    have hlarge : ¬ C < scaledDebit s M α := fun ht =>
      not_rejected_ancestor T (mainClipEvent A root C) N v hclip hi ⟨hm, ht⟩
    have hincrement : inc i b = clippedMean gate m M C - scaledDebit s M α := by
      change (if main d m then centeredClippedDebit gate m M C α else 0) = _
      rw [ite_eq_left hm, centeredClippedDebit, clippedDebit, min_eq_right (le_of_not_gt hlarge)]
    have hd : price (i+1) - price i = -scaledDebit s M α / M^2 := by
      rw [hprice (i+1) hin, hprice i hi.le, ← hp]
      exact normalized_child_debit A root hM i b
    rw [hd, hcenter (i+1) hin, hcenter i hi.le, hmean i hi.le, ← hp]
    change _ = (innovationSum T inc (i+1) b / M^2 - innovationSum T inc i p / M^2) +
      -clippedMean gate m M C / M^2
    rw [innovationSum, hincrement]
    ring
  have hupdate (i : ℕ) (hi : i < N) : price (i+1) - reference (i+1) = price i - reference i +
      step * (drift (price i) - drift (reference i)) + (centered (i+1) - centered i) + rest i := by
    dsimp only [rest]
    linarith only [hcast i hi]
  have hz : centered 0 = 0 := by simp [centered, innovationSum]
  have bound := massEuler_error_le_of_cumulative N price reference centered rest drift
    (show 0 ≤ step from div_nonneg (sq_nonneg _) (sq_nonneg _)) hslope
    (div_nonneg hε (sq_nonneg _)) (add_nonneg hbmean hbref) hz hnoise hdef hlip' hupdate N le_rfl
  rw [hprice N le_rfl, hprice 0 (Nat.zero_le N)] at bound
  simpa only [pos, ancestor_self, (T).root_level] using bound

end QG.Scalar.Microscopic.StationaryFirstZeroTrace
