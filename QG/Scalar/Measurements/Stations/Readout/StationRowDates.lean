import QG.Canonical.Stations

/-! Scheduled reader dates on each of the reserved affine cells. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel.Shares
open QG.Canonical.StationRows

set_option autoImplicit false

variable {N m : ℕ} {k : Scale N}

/-- The reader pulse length is one exact band-scale time step. -/
def stationReaderWidth (k : Scale N) (b : ℝ) : ℝ := b*k.s/(N:ℝ)^3

/-- Groups in the same row are ordered by band and disk, keeping every slot. -/
def stationRowIndex (i : Group k m) : ℕ := 5*i.1.val + i.2.1.val

def stationRowOffset (h : ℝ) (i : Group k m) : ℝ := (stationRowIndex i : ℝ)*h

/-- The actual central hit is advanced by Cb/(2N) before the group offset. -/
def stationRowCommand (b C : ℝ) (centre : Fin m → ℝ) (i : Group k m) : ℝ :=
  centre i.2.2 - C*b/(2*(N:ℝ)) + stationRowOffset (stationReaderWidth k b) i

private theorem stationRowIndex_lt (i : Group k m) : stationRowIndex i < 5*k.s := by
  unfold stationRowIndex
  have hBand := i.1.isLt
  have hDisk := i.2.1.isLt
  omega

private theorem stationRowIndex_ne {i j : Group k m} (hRow : i.2.2 = j.2.2) (hij : i ≠ j) :
    stationRowIndex i ≠ stationRowIndex j := by
  intro h
  unfold stationRowIndex at h
  have hi := i.2.1.isLt
  have hj := j.2.1.isLt
  exact hij (Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) hRow))

theorem stationRowOffset_le (h : ℝ) (hh : 0 ≤ h) (i : Group k m) :
    0 ≤ stationRowOffset h i ∧ stationRowOffset h i + h ≤ 5*(k.s:ℝ)*h := by
  have hIndex : (stationRowIndex i : ℝ)+1 ≤ 5*(k.s:ℝ) := by
    exact_mod_cast (stationRowIndex_lt i)
  unfold stationRowOffset
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hh, by
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hIndex hh⟩

private theorem stationRowOffset_separated {h : ℝ} (hh : 0 ≤ h)
    {i j : Group k m} (hij : stationRowIndex i < stationRowIndex j) :
    h ≤ stationRowOffset h j - stationRowOffset h i := by
  have hIndex : (stationRowIndex i : ℝ)+1 ≤ stationRowIndex j := by
    exact_mod_cast hij
  have hMul := mul_le_mul_of_nonneg_right hIndex hh
  unfold stationRowOffset
  linarith only [hMul]

theorem stationReaderWidth_pos (k : Scale N) {b : ℝ} (hb : 0 < b) (hN : 0 < N) :
    0 < stationReaderWidth k b := by
  have hs : (0 : ℝ) < k.s := Nat.cast_pos.mpr k.usable.1
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  unfold stationReaderWidth
  positivity

/-- From the small band ratio, the complete row including its last pulse
fits in both the distortion budget and the gap between distinct rows. -/
theorem stationRowWidth_budget (k : Scale N) {b d : ℝ} (hb : 0 < b) (hN : 0 < N)
    (hSmall : 6*(k.s:ℝ)^2/(N:ℝ)^2 ≤ min 1 d) :
    5*(k.s:ℝ)*stationReaderWidth k b ≤ b/N ∧
      5*(k.s:ℝ)*stationReaderWidth k b ≤ d*(b/N) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ : 0 < b/N := div_pos hb hn
  have hFive : 5*(k.s:ℝ)^2/(N:ℝ)^2 ≤ 6*(k.s:ℝ)^2/(N:ℝ)^2 :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (k.s:ℝ)]) (sq_nonneg _)
  have hEq : 5*(k.s:ℝ)*stationReaderWidth k b = (5*(k.s:ℝ)^2/(N:ℝ)^2)*(b/N) := by
    unfold stationReaderWidth
    field_simp
  rw [hEq]
  refine ⟨?_,mul_le_mul_of_nonneg_right (hFive.trans (hSmall.trans (min_le_right _ _))) hδ.le⟩
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (hFive.trans (hSmall.trans (min_le_left _ _))) hδ.le

theorem stationRowCommand_separation {b C d : ℝ} (hb : 0 < b) (hN : 0 < N)
    (hSmall : 6*(k.s:ℝ)^2/(N:ℝ)^2 ≤ min 1 d) (centre : Fin m → ℝ)
    (hSep : ∀ i j, i < j → d*(b/N) ≤ centre j - centre i) :
    (∀ i j : Group k m, i.2.2 < j.2.2 →
      stationRowCommand (k := k) b C centre i + stationReaderWidth k b/2 ≤
      stationRowCommand (k := k) b C centre j - stationReaderWidth k b/2) ∧
    Pairwise (fun (i j : Group k m) =>
      stationReaderWidth k b ≤ |stationRowCommand (k := k) b C centre i -
        stationRowCommand (k := k) b C centre j|) := by
  let h := stationReaderWidth k b
  let t := stationRowCommand (k := k) b C centre
  have hh : 0 < h := stationReaderWidth_pos k hb hN
  have hAcross (i j : Group k m) (hij : i.2.2 < j.2.2) : t i + h ≤ t j := by
    have h1 := (stationRowOffset_le h hh.le i).2
    have h2 := (stationRowOffset_le h hh.le j).1
    have h3 := (stationRowWidth_budget k hb hN hSmall).2
    have h4 := hSep _ _ hij
    dsimp only [t,stationRowCommand]
    linarith only [h1,h2,h3,h4]
  refine ⟨fun i j hij => by linarith only [hAcross i j hij],?_⟩
  intro i j hij
  by_cases hSame : i.2.2 = j.2.2
  · rcases lt_or_gt_of_ne (stationRowIndex_ne hSame hij) with hlt | hgt
    · have hs := stationRowOffset_separated hh.le hlt
      exact (le_abs.mpr (Or.inr (by dsimp only [t,stationRowCommand]; rw [hSame]; linarith only [hs])))
    · have hs := stationRowOffset_separated hh.le hgt
      exact (le_abs.mpr (Or.inl (by dsimp only [t,stationRowCommand]; rw [hSame]; linarith only [hs])))
  · rcases lt_or_gt_of_ne hSame with hlt | hgt
    · exact le_abs.mpr (Or.inr (by linarith only [hAcross i j hlt]))
    · exact le_abs.mpr (Or.inl (by linarith only [hAcross j i hgt]))

end QG.Scalar.Measurements.Stations
