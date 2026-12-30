import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftSupport

/-! Energy intervals for the exact gated hard shift with its energy-dependent radius. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Canonical Canonical.HardShift

open private gatedShiftBlock hardShiftGatedRaising_series
  from QG.Scalar.Scattering.Shifts.HardShiftGatedOperator
open private rareReturn_cut_spectator rareReturn_energy_compl
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftSupport

variable {c : Constants} {x : Realized c} {B : ℝ}

private theorem lowerGain_shift_active_displacement (hB : 0 < B)
    {k : Shell 3} (hk : massShell k) (hm : hardShiftMask c B (arguments k) ≠ 0)
    (i : Fin 2) (z : Sample) (hz : |z.1| ≤ 1/2) (hf : future (shifted c k i z.1)) :
    |(total (incoming c k i z.1 z.2)).1 - energy k| ≤
      (5/2) * (energy k)^5 / c.mass^4 := by
  have he : 0 < energy k := (norm_nonneg _).trans_lt (future_total_of_massShell hk)
  have hv : arguments k ∈ positiveWindow := ⟨he, hk.2, norm_pos_iff.mpr (hk.1 2)⟩
  obtain ⟨_, _, _, hr⟩ := hardShiftMask_support c hB ⟨subset_tsupport _ hm, hv⟩
  have hrad : radius k ≤ (energy k / c.mass)^4 * energy k := (div_le_iff₀ he).mp hr
  rw [hardShift_incoming_total c k i z.1 z.2 hf]
  calc
    _ ≤ (5/2) * radius k := hardShift_energy_displacement c k i hz
    _ ≤ (5/2) * ((energy k / c.mass)^4 * energy k) :=
      mul_le_mul_of_nonneg_left hrad (by norm_num)
    _ = _ := by rw [div_pow]; ring

private theorem lowerGain_shift_raise_zero (hB : 0 < B) (hsmall : B ≤ c.mass / 2)
    {u : Sector 2} (p : Shell 3)
    (hz : ∀ q : Shell 2, (total p).1 / 2 ≤ (total q).1 →
      |(total q).1 - (total p).1| ≤ (5/2) * (total p).1^5 / c.mass^4 → u q = 0) :
    raise (hardShiftData c hB hsmall) u p = 0 := by
  have hm (k : Shell 3) (hk : total k = total p) (a : Spins 3) :
      marked (hardShiftData c hB hsmall) u k a = 0 := by
    unfold Canonical.HardShift.marked
    split_ifs with h
    · have hh : hardShiftMask c B (arguments k) ≠ 0 := h.2
      have hs (i : Fin 2) (z : Sample) : sample c k i (fun j => a j.castSucc) u z = 0 := by
        unfold sample
        split_ifs with hb
        · have hi := (hardShiftMask_incomingBand c hB hsmall h.1 hh i hb.1.1 z.2).2.2.1
          have hd := lowerGain_shift_active_displacement hB h.1 hh i z hb.1.1.le hb.2
          unfold energy at hi hd
          rw [hk] at hi hd
          simp only [hz _ hi hd, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
        · rfl
      simp only [hs, integral_zero, mul_zero, Finset.sum_const_zero]
    · rfl
  funext a
  unfold Canonical.HardShift.raise symmetrize
  simp only [hm _ (total_perm _ _), Finset.sum_const_zero, zero_div, mul_zero, Pi.zero_apply]

private theorem lowerGain_shift_block_separated (hB : 0 < B) (hsmall : B ≤ c.mass / 2)
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hsep : ∀ {e f s : ℝ}, 0 ≤ s → 0 ≤ f → f/2 ≤ e →
      |e-f| ≤ (5/2) * f^5 / c.mass^4 → e+s ∈ S → f+s ∈ T → False)
    (n : ℕ) (u v : x.H.E) :
    gatedShiftBlock hB hsmall n (x.F.energy.P S u) (x.F.energy.P T v) = 0 := by
  let P := LowerClock.cut x B (n+3)
  unfold gatedShiftBlock RadialForms.lifted
  suffices h : ∀ a : Spins n, (∫ k, LowerClock.shiftPair (hardShiftData c hB hsmall)
      (spectator x (P (x.F.energy.P S u)) k a) (spectator x (P (x.F.energy.P T v)) k a)) = 0 by
    change (RadialForms.coefficient 2 3 n : ℂ) * (∑ a : Spins n, ∫ k,
      LowerClock.shiftPair (hardShiftData c hB hsmall)
        (spectator x (P (x.F.energy.P S u)) k a) (spectator x (P (x.F.energy.P T v)) k a)) = 0
    simp only [h, Finset.sum_const_zero, mul_zero]
  intro a
  rw [← integral_zero (μ := (volume : Measure (Shell n))) (G := ℂ)]
  apply integral_congr_ae
  filter_upwards [rareReturn_cut_spectator (B := B) (n+3) hS 2 n u a,
    rareReturn_cut_spectator (B := B) (n+3) hT 3 n v a] with k hu hv
  let s := (freeTotal c.hbar k).1
  have hs : 0 ≤ s := by
    unfold s
    rw [freeTotal_eq_total, total, Prod.fst_sum]
    exact Finset.sum_nonneg fun i _ => norm_nonneg ((c.hbar • k) i)
  rw [lowerClock_shiftPair_congr (hardShiftData c hB hsmall) hu hv]
  unfold LowerClock.shiftPair sectorInner
  rw [← integral_zero (μ := (volume : Measure (Shell 3))) (G := ℂ)]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    let f := (total (c.hbar • p)).1
    let U : Sector 2 := fun q => if (total q).1+s ∈ S then spectator (r := 2) x (P u) k a q else 0
    let V : Sector 3 := fun q => if (total q).1+s ∈ T then spectator (r := 3) x (P v) k a q else 0
    change (∑ i, conj (cartesian c V p i) *
      cartesian c (raise (hardShiftData c hB hsmall) U) p i) = 0
    by_cases hf : f+s ∈ T
    · have hf₀ : 0 ≤ f := by
        unfold f
        rw [total, Prod.fst_sum]
        exact Finset.sum_nonneg fun i _ => norm_nonneg ((c.hbar • p) i)
      have hr : raise (hardShiftData c hB hsmall) U (c.hbar • p) = 0 := by
        apply lowerGain_shift_raise_zero hB hsmall
        intro q hq hd
        exact ite_eq_right fun he => hsep hs hf₀ hq hd he hf
      simp only [cartesian, hr, Pi.zero_apply, zero_div, mul_zero, Finset.sum_const_zero]
    · have hz : cartesian c V p = 0 := by
        funext i
        simp [V, cartesian, show ¬(total (c.hbar • p)).1 + s ∈ T from hf]
      rw [hz]
      simp

private theorem lowerGain_shift_entry_separated (hB : 0 < B) (hsmall : B ≤ c.mass / 2)
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hsep : ∀ {e f s : ℝ}, 0 ≤ s → 0 ≤ f → f/2 ≤ e →
      |e-f| ≤ (5/2) * f^5 / c.mass^4 → e+s ∈ S → f+s ∈ T → False)
    (u v : x.H.E) :
    ⟪x.F.energy.P T v, hardShiftGatedRaising hB hsmall (x.F.energy.P S u)⟫_ℂ = 0 := by
  rw [hardShiftGatedRaising_series]
  simp only [lowerGain_shift_block_separated hB hsmall hS hT hsep, tsum_zero]

private theorem lowerGain_shift_width (c : Constants) {f h : ℝ}
    (hf : 0 ≤ f) (hcap : f ≤ 2*h) :
    (5/2) * f^5 / c.mass^4 ≤ 80 * h^5 / c.mass^4 := by
  apply div_le_div_of_nonneg_right _ (by positivity [planck_pos c])
  calc
    (5/2 : ℝ) * f^5 ≤ (5/2) * (2*h)^5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf hcap 5) (by norm_num)
    _ = _ := by ring

/-- Both orientations of the gated shift enlarge the input energy interval
by at most (80h^5/m^4) when its upper endpoint is at most (h). -/
theorem lowerGain_shift_range (hB : 0 < B) (hsmall : B ≤ c.mass / 2)
    {h a b : ℝ} (hh : 0 < h) (hb : b ≤ h) {u : x.H.E}
    (hu : x.F.energy.P (Icc a b) u = u) :
    let w := 80 * h^5 / c.mass^4
    let y := hardShiftGatedSkew (x := x) hB hsmall u
    x.F.energy.P (Icc (a-w) (b+w)) y = y := by
  intro w y
  let T := Icc (a-w) (b+w)
  let R := hardShiftGatedRaising (x := x) hB hsmall
  have hT : MeasurableSet T := measurableSet_Icc
  have hEnlarge {p q : ℝ} (hp : p ∈ Icc a b) (hd : |p-q| ≤ w) : q ∈ T := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hd
    exact ⟨by linarith only [hp.1, hhi], by linarith only [hp.2, hlo]⟩
  suffices hz : x.F.energy.P Tᶜ y = 0 by
    rw [rareReturn_energy_compl hT, sub_eq_zero] at hz
    exact hz.symm
  apply ext_inner_left ℂ
  intro v
  rw [inner_zero_right, ← (x.F.energy.P Tᶜ).adjoint_inner_left,
    (x.F.energy.symm _ hT.compl).adjoint_eq]
  have hRaise : ⟪x.F.energy.P Tᶜ v, R u⟫_ℂ = 0 := by
    rw [← hu]
    apply lowerGain_shift_entry_separated hB hsmall measurableSet_Icc hT.compl _ u v
    intro e f s hs hf hcmp hd hin hout
    have hcap : f ≤ 2*h := by linarith only [hin.2, hs, hcmp, hb]
    apply hout (hEnlarge hin _)
    rw [add_sub_add_right_eq_sub]
    exact hd.trans (lowerGain_shift_width c hf hcap)
  have hLower : ⟪x.F.energy.P Tᶜ v, R.adjoint u⟫_ℂ = 0 := by
    have hEntry : ⟪u, R (x.F.energy.P Tᶜ v)⟫_ℂ = 0 := by
      rw [← hu]
      apply lowerGain_shift_entry_separated hB hsmall hT.compl measurableSet_Icc _ v u
      intro e f s hs hf _ hd hout hin
      have hcap : f ≤ 2*h := by linarith only [hin.2, hs, hb, hh]
      apply hout (hEnlarge hin _)
      rw [add_sub_add_right_eq_sub, abs_sub_comm]
      exact hd.trans (lowerGain_shift_width c hf hcap)
    rw [R.adjoint_inner_right, ← inner_conj_symm (R (x.F.energy.P Tᶜ v)) u, hEntry, map_zero]
  change ⟪x.F.energy.P Tᶜ v, (R - R.adjoint) u⟫_ℂ = 0
  rw [sub_apply, inner_sub_right, hRaise, hLower, sub_zero]

end QG.Scalar.Scattering
