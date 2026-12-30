import QG.Scalar.Measurements.Stations.Waves.StationWaveBall
import Mathlib.Analysis.Calculus.MeanValue

/-! A uniform bound for the final time-jet difference quotient on the open strip. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_succ stationWaveTime_angular_regular
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

def stationWaveRestrict (b : ℝ) (Y : ℝ × ℝ → ℝ) (j : ℕ) (s x : ℝ) : ℝ :=
  if 0 < x ∧ s+x < b then stationWaveTime Y j (s,x) else 0

/-- The vanishing trace matches a time jet to its zero extension at the moving face. -/
theorem StationWaveField.slope {b t r : ℝ} {d : ℕ} {V Y : ℝ × ℝ → ℝ}
    {F : ℕ → ℝ → ℝ} (h : StationWaveField b t d V Y F) (hr : 0 ≤ r)
    (hs : ∀ x : ℝ, r < x → F d x = 0) :
    ∃ C ≥ (0:ℝ), ∀ s ∈ Ioo t (b-r), ∀ x,
      |stationWaveRestrict b Y (d+1) s x| ≤ (if x ∈ Icc 0 (b-t) then C else 0) ∧
      ∀ u ∈ Ioo t (b-r), u ≠ s →
        |(u-s)⁻¹ * (stationWaveRestrict b Y d u x - stationWaveRestrict b Y d s x)| ≤
          if x ∈ Icc 0 (b-t) then C else 0 := by
  let K : Set (ℝ × ℝ) := {p | t ≤ p.1 ∧ p.1+p.2 ≤ b ∧ 0 ≤ p.2}
  have hClosed : IsClosed K := (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le (continuous_fst.add continuous_snd) continuous_const).inter
      (isClosed_le continuous_const continuous_snd))
  have hCompact : IsCompact K := by
    apply (isCompact_Icc (a := t) (b := b) |>.prod
      (isCompact_Icc (a := (0:ℝ)) (b := b-t))).of_isClosed_subset hClosed
    intro p hp
    obtain ⟨ht,hb,hx⟩ := hp
    exact ⟨⟨ht,le_trans (le_add_of_nonneg_right hx) hb⟩,⟨hx,by linarith⟩⟩
  have hReg (p : ℝ × ℝ) (hp : p ∈ K) : ContDiffAt ℝ 1 (stationWaveTime Y d) p := by
    obtain ⟨ht,hb,hx⟩ := hp
    rcases eq_or_lt_of_le hx with hx | hx
    · have heq : p = (p.1,0) := Prod.ext rfl hx.symm
      rw [heq]
      exact (h.axis p.1 ⟨ht,by linarith⟩ d le_rfl).1
    · exact stationWaveTime_regular d 1
        ((h.regular p ht hb hx).of_le (by exact_mod_cast (show 1+d ≤ d+2 by omega)))
  have hCont : ContinuousOn (fun p => |stationWaveTime Y (d+1) p|) K := by
    intro p hp
    rw [stationWaveTime_succ]
    exact (stationWaveTime_angular_regular 0 (hReg p hp)).continuousAt.abs.continuousWithinAt
  obtain ⟨M,hM⟩ := hCompact.bddAbove_image hCont
  let C := max M 0
  have hC : 0 ≤ C := le_max_right M 0
  have hBound (p : ℝ × ℝ) (hp : p ∈ K) : |stationWaveTime Y (d+1) p| ≤ C :=
    (hM ⟨p,hp,rfl⟩).trans (le_max_left M 0)
  refine ⟨C,hC, fun s hS x => ?_⟩
  by_cases hxI : x ∈ Icc 0 (b-t)
  · simp only [ite_eq_left hxI]
    by_cases hx : 0 < x
    · constructor
      · by_cases hIn : s+x < b
        · rw [stationWaveRestrict,ite_eq_left (And.intro hx hIn)]
          exact hBound (s,x) ⟨hS.1.le,hIn.le,hx.le⟩
        · simpa only [stationWaveRestrict,ite_eq_right (not_and_of_not_right _ hIn),abs_zero] using hC
      · intro u hU hus
        let a := b-x
        have ha : t ≤ a := by dsimp only [a]; linarith [hxI.2]
        have hClip (q : ℝ) (hq : q ∈ Ioo t (b-r)) :
            stationWaveRestrict b Y d q x = stationWaveTime Y d (min q a,x) := by
          by_cases hIn : q+x < b
          · rw [stationWaveRestrict,ite_eq_left (And.intro hx hIn),min_eq_left]
            dsimp only [a]
            linarith
          · have hCross : a ≤ q := by dsimp only [a]; linarith [le_of_not_gt hIn]
            have hSupport : r < x := by linarith [hq.2,le_of_not_gt hIn]
            rw [stationWaveRestrict,ite_eq_right (not_and_of_not_right _ hIn),min_eq_right hCross]
            exact ((h.trace x ⟨hr.trans_lt hSupport,hxI.2⟩ d le_rfl).trans (hs x hSupport)).symm
        have hMem (q : ℝ) (hq : q ∈ Ioo t (b-r)) : min q a ∈ Icc t a :=
          ⟨le_min hq.1.le ha,min_le_right _ _⟩
        have hK (q : ℝ) (hq : q ∈ Icc t a) : (q,x) ∈ K :=
          ⟨hq.1,by have hqa := hq.2; dsimp only [a] at hqa; linarith,hx.le⟩
        have hSlice (q : ℝ) (hq : q ∈ Icc t a) :
            HasDerivAt (fun v => stationWaveTime Y d (v,x)) (stationWaveTime Y (d+1) (q,x)) q := by
          rw [stationWaveTime_succ]
          exact ((hReg (q,x) (hK q hq)).comp q
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt_one.hasDerivAt
        have hMean := Convex.norm_image_sub_le_of_norm_deriv_le
          (fun q hq => (hSlice q hq).differentiableAt)
          (fun q hq => by rw [(hSlice q hq).deriv,Real.norm_eq_abs]; exact hBound (q,x) (hK q hq))
          (convex_Icc t a) (hMem s hS) (hMem u hU)
        have hMin : |min u a - min s a| ≤ |u-s| := by
          simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (u-s))] using abs_min_sub_min_le_max u a s a
        have hDiff : |stationWaveRestrict b Y d u x - stationWaveRestrict b Y d s x| ≤ C*|u-s| := by
          rw [hClip u hU,hClip s hS]
          exact (by simpa only [Real.norm_eq_abs] using hMean :
            |stationWaveTime Y d (min u a,x) - stationWaveTime Y d (min s a,x)| ≤ C*|min u a-min s a|).trans
            (mul_le_mul_of_nonneg_left hMin hC)
        rw [abs_mul,abs_inv]
        calc
          _ ≤ |u-s|⁻¹ * (C*|u-s|) := mul_le_mul_of_nonneg_left hDiff (inv_nonneg.mpr (abs_nonneg _))
          _ = C := by field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr hus)]
    · have hZero (j : ℕ) (q : ℝ) : stationWaveRestrict b Y j q x = 0 := by
        simp [stationWaveRestrict,hx]
      simp [hZero,hC]
  · have hZero (j : ℕ) (q : ℝ) (hq : q ∈ Ioo t (b-r)) : stationWaveRestrict b Y j q x = 0 := by
      have hg : ¬ (0 < x ∧ q+x < b) := by
        rintro ⟨hp,hb⟩
        exact hxI ⟨hp.le,by linarith [hq.1]⟩
      simp [stationWaveRestrict,hg]
    simp only [ite_eq_right hxI,hZero (d+1) s hS,abs_zero,le_refl,hZero d s hS,true_and]
    intro u hu _
    simp [hZero d u hu]

end QG.Scalar.Measurements.Stations
