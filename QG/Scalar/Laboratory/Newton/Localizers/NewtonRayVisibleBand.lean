import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInterval
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleProjection

/-! Transfer the Newton energy band across an operator preserving the
visible spectral law, with finite counts on both sides. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Scattering.RadialRegistration (base)
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private reached_prefix_energy_eq reached_prefix_mass_pos
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

private theorem ray_visible_shell_gap (c : Constants) {a : ℝ} (ha : 0 ≤ a)
    {j : ℕ} (k : Shell j) :
    let e := c.mass * (rareReturn_outerVisibleObservable c a).value j k
    e ≤ (freeTotal c.hbar k).1 ∧ (freeTotal c.hbar k).1 ≤ e + c.mass * (j:ℝ) * a := by
  intro e
  let q (i : Fin j) := if a ≤ frequency c (k i) then frequency c (k i) else 0
  have hLeg (i : Fin j) : q i ≤ frequency c (k i) ∧ frequency c (k i) ≤ q i + a := by
    unfold q
    split_ifs with hi
    · exact ⟨le_rfl, le_add_of_nonneg_right ha⟩
    · exact ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), by simpa using (not_le.mp hi).le⟩
  have hMass := (reached_prefix_mass_pos (c := c)).le
  rw [reached_prefix_energy_eq]
  change c.mass * (∑ i, q i) ≤ c.mass * (∑ i, frequency c (k i)) ∧
    c.mass * (∑ i, frequency c (k i)) ≤ c.mass * (∑ i, q i) + c.mass * ↑j * a
  constructor
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => (hLeg i).1)) hMass
  · calc
      _ ≤ c.mass * (∑ i, (q i + a)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => (hLeg i).2)) hMass
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_add, mul_assoc]

/-- Commutation with visible energy events transfers an input in band three
into band ten when the hidden energy cost on both counts is at most one
band increment. -/
theorem newton_ray_visible_band {c : Constants} {d a : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    {n m : ℕ} (hn : c.mass * (n:ℝ) * a ≤ d/1000)
    (hm : c.mass * (m:ℝ) * a ≤ d/1000) {T : Op completedHilbert}
    (hT : ∀ {S : Set ℝ}, MeasurableSet S →
      Commute T (((rareReturn_outerVisibleObservable c a).spectral completedSectors).P S))
    {v : completedHilbert.E} (hv : finiteCount (base c) n v)
    (hw : finiteCount (base c) m (T v))
    (hBand : (base c).F.energy.P (newtonColourBand d 3) v = v) :
    (base c).F.energy.P (newtonColourBand d 10) (T v) = T v := by
  classical
  let A := rareReturn_outerVisibleObservable c a
  let U := (fun x : ℝ => c.mass * x) ⁻¹' newtonColourBand d 4
  have hU : MeasurableSet U := (measurable_const.mul measurable_id) measurableSet_Icc
  have hMass : 0 ≤ c.mass := (reached_prefix_mass_pos (c := c)).le
  have hGap {j N : ℕ} (hj : j ≤ N) (hN : c.mass * (N:ℝ) * a ≤ d/1000)
      (k : Shell j) :
      c.mass * A.value j k ≤ (freeTotal c.hbar k).1 ∧
        (freeTotal c.hbar k).1 ≤ c.mass * A.value j k + d/1000 := by
    have hCount : (j:ℝ) ≤ N := by exact_mod_cast hj
    have hPrice : c.mass * (j:ℝ) * a ≤ d/1000 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCount hMass) ha).trans hN
    have h := ray_visible_shell_gap c ha k
    exact ⟨h.1, h.2.trans (add_le_add le_rfl hPrice)⟩
  have hEnter : (A.spectral completedSectors).P U v = v := by
    apply completedSectors.ext
    intro j
    have hVisible := A.spectral_event completedSectors U hU j v
    by_cases hj : j ≤ n
    · have hFull := energy_wave (base c)
        (show MeasurableSet (newtonColourBand d 3) from measurableSet_Icc) j v
      rw [hBand] at hFull
      filter_upwards [hVisible, hFull] with k hVisible hFull
      rw [hVisible]
      by_cases hZero : completedSectors.wave j v k = 0
      · rw [hZero, ite_self]
      · have hMem : (freeTotal c.hbar k).1 ∈ newtonColourBand d 3 := by
          by_contra h
          exact hZero (hFull.trans (ite_eq_right h))
        obtain ⟨hLow,hHigh⟩ := hGap hj hn k
        apply ite_eq_left
        change d - 4*(d/1000) ≤ c.mass * A.value j k ∧ c.mass * A.value j k ≤ d + 4*(d/1000)
        exact ⟨by linarith only [hMem.1, hHigh], by linarith only [hMem.2, hLow, hd]⟩
    · filter_upwards [hVisible, (finiteCount_iff (x := base c) n v).mp hv j (lt_of_not_ge hj)]
        with k hVisible hZero
      change completedSectors.wave j v k = 0 at hZero
      rw [hVisible, hZero, ite_self]
  have hComm := DFunLike.congr_fun (hT hU).eq v
  change T ((A.spectral completedSectors).P U v) = (A.spectral completedSectors).P U (T v)
    at hComm
  rw [hEnter] at hComm
  apply completedSectors.ext
  intro j
  have hFull := energy_wave (base c)
    (show MeasurableSet (newtonColourBand d 10) from measurableSet_Icc) j (T v)
  by_cases hj : j ≤ m
  · have hVisible := A.spectral_event completedSectors U hU j (T v)
    rw [← hComm] at hVisible
    filter_upwards [hFull, hVisible] with k hFull hVisible
    refine hFull.trans ?_
    change (if (freeTotal c.hbar k).1 ∈ newtonColourBand d 10 then
      completedSectors.wave j (T v) k else 0) = completedSectors.wave j (T v) k
    by_cases hZero : completedSectors.wave j (T v) k = 0
    · rw [hZero, ite_self]
    · have hMem : A.value j k ∈ U := by
        by_contra h
        exact hZero (hVisible.trans (ite_eq_right h))
      obtain ⟨hLow,hHigh⟩ := hGap hj hm k
      apply ite_eq_left
      change d - 4*(d/1000) ≤ c.mass * A.value j k ∧ c.mass * A.value j k ≤ d + 4*(d/1000)
        at hMem
      change d - 10*(d/1000) ≤ (freeTotal c.hbar k).1 ∧
        (freeTotal c.hbar k).1 ≤ d + 10*(d/1000)
      exact ⟨by linarith only [hMem.1, hLow, hd], by linarith only [hMem.2, hHigh, hd]⟩
  · filter_upwards [hFull, (finiteCount_iff (x := base c) m (T v)).mp hw j (lt_of_not_ge hj)]
      with k hFull hZero
    change (base c).F.wave j ((base c).F.energy.P (newtonColourBand d 10) (T v)) k =
      (base c).F.wave j (T v) k
    change (base c).F.wave j (T v) k = (0 : Spins j → ℂ) at hZero
    rw [hFull, hZero, ite_self]

end QG.Scalar.Laboratory
