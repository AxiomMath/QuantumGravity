import QG.Scalar.Fields.Newton.Profiles.NewtonColourGlobal
import QG.Scalar.Fields.Newton.Profiles.NewtonColourActiveFloor
import QG.Scalar.Fields.Newton.Profiles.NewtonColourAnnularCharge
import QG.Scalar.Integration.Splitting.RegisteredSplittingWindows
import QG.Scalar.Integration.Operations.DyadicClockMesh

/-! On every retained global shell the true mask removes the translated count defect. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting (Scheduled occupation)
open private radialDyad_pos radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {N : ℕ} {c : Constants} {W : Windows} {Ec δ a : ℝ} {j₀ : ℕ}
    {w : SplittingWindows N c} {B : ℕ → ℕ → Op completedHilbert}

private theorem active_count (hδ : 0 < δ) (ha : 0 < a) (c : Constants)
    (W : Windows) (Ec : ℝ) :
    ∀ᶠ j : ℝ in atTop, ∀ L s : ℝ, 0 < s → 3 ≤ j →
      c.length * (6/s) ≤ (Real.sqrt L)⁻¹ → ∀ n (k : Shell n),
      (newtonColourGlobal c W Ec δ a L s j).value n k ≠ 0 →
      let ℓ := wickVertexDyadicStageLength j
      (relativeEntry_countBandNumber (wickVertexDyadic_annulus s ℓ)
        (wickVertexDyadic_annulus_measurable _ _)).value n k < (occupation s j : ℝ)+1 := by
  have hb : 0 < min c.length 1 :=
    lt_min (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)) zero_lt_one
  filter_upwards [newton_colour_active_floor hδ ha hb] with j hj L s hs h₁ hCut n k hk ℓ
  have hℓ : 1 ≤ ℓ := by
    have hj' := Real.log_nonneg (by linarith : 1 ≤ j)
    unfold ℓ wickVertexDyadicStageLength
    linarith [Real.log_nonneg (show 1 ≤ 1 + Real.log j by linarith)]
  have hℓ' := zero_lt_one.trans_le hℓ
  let q := (newtonColourCharge c L (1/s)).value n k
  let y := (newtonColourCharge c L (j^32/s)).value n k
  have hAct : newtonColourCut δ a j q y ≠ 0 := by
    intro h
    apply hk
    simp only [newtonColourGlobal, show newtonColourCut δ a j
      ((newtonColourCharge c L (1/s)).value n k)
      ((newtonColourCharge c L (j^32/s)).value n k) = 0 from h, mul_zero, ite_self]
  have hq := newtonColourCut_active δ a j q y hδ ha (by linarith)
    (newtonColourCharge_bound c L (by positivity) n k).1 hAct
  have hFloor := (wickVertexDyadic_countFloors (j := j) hb.le hs hℓ').2
  have hScale : 0 < (min c.length 1 / (24*s*ℓ)) ^ 2 := by positivity
  apply (mul_lt_mul_iff_right₀ hScale).mp
  exact (newtonColourCharge_annulus c hs hℓ hCut n k).trans_lt
    ((mul_lt_mul_iff_right₀ ha).mp ((hq.trans_lt hj).trans_le
      (mul_le_mul_of_nonneg_left hFloor ha.le)))

/-- Both inequalities are uniform over all retained shell radii. The
count projection is the one in the projected window defect lemma. -/
theorem NewtonColourProfiles.active (h : NewtonColourProfiles w W Ec δ a B)
    (hW : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ j in atTop, ∀ i, r j ^ (2/3 : ℝ) ≤ r (w.d+i) →
      let s := r (w.d+i)
      let ℓ := wickVertexDyadicStageLength (w.J i)
      let N := relativeEntry_countBandNumber (wickVertexDyadic_annulus s ℓ)
        (wickVertexDyadic_annulus_measurable _ _)
      let P := (N.spectral completedSectors).P (Iio ((occupation s (w.J i) : ℝ)+1))
      P * B j i = B j i := by
  have hGrow := (tendsto_rpow_atTop (by norm_num : 0 < (2/3 : ℝ))).comp radialDyad_tendsto
  have hPow := (tendsto_rpow_atTop (by norm_num : 0 < (1/6 : ℝ))).comp radialDyad_tendsto
  have hLate : Tendsto (fun s => (W.stage s : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp W.unbounded
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.mp
    (hLate.eventually (active_count hδ ha c W Ec))
  filter_upwards [hPow.eventually_ge_atTop (c.length * 6), hGrow.eventually_ge_atTop s₀]
    with j hSix hLarge i hi s ℓ N P
  have hL := radialDyad_pos j
  have hs : 0 < s := radialDyad_pos _
  have hCut : c.length * (6/s) ≤ (Real.sqrt (r j))⁻¹ := by
    rw [← mul_div_assoc, inv_eq_one_div,
      div_le_div_iff₀ hs (Real.sqrt_pos_of_pos hL), one_mul]
    calc
      _ ≤ r j ^ (1/6 : ℝ) * Real.sqrt (r j) :=
        mul_le_mul_of_nonneg_right hSix (Real.sqrt_nonneg _)
      _ = r j ^ (2/3 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL]
        norm_num
      _ ≤ s := hi
  have hJ : w.J i = (W.stage s : ℝ) := hW.index i
  have hStage := hs₀ s (le_trans hLarge hi)
  rw [← hJ] at hStage
  have hValue := hStage (r j) s hs (w.stage i).1 hCut
  apply ContinuousLinearMap.ext
  intro v
  apply completedSectors.ext
  intro n
  filter_upwards [N.spectral_event completedSectors (Iio ((occupation s (w.J i) : ℝ)+1))
    measurableSet_Iio n (B j i v), h j i n v] with k hP hB
  change completedSectors.wave n (P (B j i v)) k = completedSectors.wave n (B j i v) k
  rw [hP]
  by_cases hk : (newtonColourGlobal c W Ec δ a (r j) s (w.J i)).value n k = 0
  · change completedSectors.wave n (B j i v) k =
      ((newtonColourGlobal c W Ec δ a (r j) s (w.J i)).value n k : ℂ) •
        completedSectors.wave n v k at hB
    rw [hB, hk, Complex.ofReal_zero, zero_smul, ite_self]
  · exact ite_eq_left (hValue n k hk)

end QG.Scalar.Fields
