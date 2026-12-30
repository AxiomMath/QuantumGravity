import QG.Scalar.Scattering.Shifts.HardShiftGatedSupport
import QG.Scalar.Scattering.Shifts.HardShiftReverseEnergy
import QG.Scalar.Scattering.Clustering.LiftEvent

/-! Energy support in both directions of the installed shift, with the
same spectator energy on each side of the exact gated entry. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Scattering Canonical Canonical.HardShift

open private gatedShiftBlock hardShiftGatedRaising_series from QG.Scalar.Scattering.Shifts.HardShiftGatedOperator
open private hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain

variable {c : Constants} {x : Realized c} {B : ℝ}

private theorem rareReturn_energy_wave {S : Set ℝ} (hS : MeasurableSet S) (n : ℕ) (u : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (x.F.energy.P S u) k =
      if (freeTotal c.hbar k).1 ∈ S then x.F.wave n u k else 0 := by
  rw [x.F.totalEnergy S hS]
  exact x.F.particles _ (measurable_fst hS) n u

private theorem rareReturn_cut_energy (N : ℕ) {S : Set ℝ} (hS : MeasurableSet S) (u : x.H.E) :
    LowerClock.cut x B N (x.F.energy.P S u) = x.F.energy.P S (LowerClock.cut x B N u) := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [LowerClock.cut_wave x B N n (x.F.energy.P S u), LowerClock.cut_wave x B N n u,
    rareReturn_energy_wave hS n u, rareReturn_energy_wave hS n (LowerClock.cut x B N u)] with k hc hc' he he'
  rw [hc, he', hc', he]
  split_ifs <;> rfl

private theorem rareReturn_energy_compl {S : Set ℝ} (hS : MeasurableSet S) (u : x.H.E) :
    x.F.energy.P Sᶜ u = u - x.F.energy.P S u := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [rareReturn_energy_wave hS n u, rareReturn_energy_wave hS.compl n u,
    fock_wave_sub x.F n u (x.F.energy.P S u)] with k h h' hs
  rw [h', hs]
  change _ = x.F.wave n u k - x.F.wave n (x.F.energy.P S u) k
  rw [h]
  by_cases hk : (freeTotal c.hbar k).1 ∈ S <;> simp [hk]

private theorem rareReturn_raise_zero_of_band {u : Sector 2} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (p : Shell 3)
    (hz : ∀ q : Shell 2, (total p).1 / 2 ≤ (total q).1 →
      (total q).1 ≤ 2 * (total p).1 → u q = 0) :
    raise (hardShiftData c hB hsmall) u p = 0 := by
  have hm (k : Shell 3) (hk : total k = total p) (a : Spins 3) :
      marked (hardShiftData c hB hsmall) u k a = 0 := by
    unfold Canonical.HardShift.marked
    split_ifs with h
    · have hh : hardShiftMask c B (arguments k) ≠ 0 := h.2
      have hs (i : Fin 2) (z : Sample) : sample c k i (fun j => a j.castSucc) u z = 0 := by
        unfold sample
        split_ifs with hb
        · have hi := (hardShiftMask_incomingBand c hB hsmall h.1 hh i hb.1.1 z.2).2.2
          change (total k).1 / 2 ≤ (total (incoming c k i z.1 z.2)).1 ∧
            (total (incoming c k i z.1 z.2)).1 ≤ 2 * (total k).1 at hi
          rw [hk] at hi
          simp only [hz _ hi.1 hi.2, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
        · rfl
      simp only [hs, integral_zero, mul_zero, Finset.sum_const_zero]
    · rfl
  funext a
  unfold Canonical.HardShift.raise symmetrize
  simp only [hm _ (total_perm _ _), Finset.sum_const_zero, zero_div, mul_zero, Pi.zero_apply]

private theorem rareReturn_cut_spectator (N : ℕ) {S : Set ℝ} (hS : MeasurableSet S)
    (r n : ℕ) (u : x.H.E) (a : Spins n) :
    ∀ᵐ k : Shell n ∂volume, spectator (r := r) x (LowerClock.cut x B N (x.F.energy.P S u)) k a
      =ᵐ[volume] fun p =>
        if (total p).1 + (freeTotal c.hbar k).1 ∈ S then
          spectator (r := r) x (LowerClock.cut x B N u) k a p else 0 := by
  rw [rareReturn_cut_energy N hS, x.F.totalEnergy S hS]
  exact spectator_event (measurable_fst hS) (LowerClock.cut x B N u) a

private theorem rareReturn_shift_block_separated (hB : 0 < B) (hsmall : B ≤ c.mass / 2)
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hsep : ∀ {e f : ℝ}, e ∈ S → f ∈ T → e / 2 ≤ f → f ≤ 2 * e → False)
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
    · have hr : raise (hardShiftData c hB hsmall) U (c.hbar • p) = 0 := by
        apply rareReturn_raise_zero_of_band hB hsmall
        intro q h₁ h₂
        exact ite_eq_right fun he => hsep he hf (by dsimp [f] at *; linarith) (by dsimp [f] at *; linarith)
      simp only [cartesian, hr, Pi.zero_apply, zero_div, mul_zero, Finset.sum_const_zero]
    · have hz : cartesian c V p = 0 := by
        funext i
        simp [V, cartesian, show ¬(total (c.hbar • p)).1 + s ∈ T from hf]
      rw [hz]
      simp

private theorem rareReturn_shift_entry_separated (hB : 0 < B) (hsmall : B ≤ c.mass / 2)
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hsep : ∀ {e f : ℝ}, e ∈ S → f ∈ T → e / 2 ≤ f → f ≤ 2 * e → False)
    (u v : x.H.E) :
    ⟪x.F.energy.P T v, hardShiftGatedRaising hB hsmall (x.F.energy.P S u)⟫_ℂ = 0 := by
  rw [hardShiftGatedRaising_series]
  simp only [rareReturn_shift_block_separated hB hsmall hS hT hsep, tsum_zero]

/-- The same gate and lab energy yield the factor-two support in both
orientations of the exact all-occupation shift. -/
theorem rareReturn_hardShift_gated_boundedEnergy (hB : 0 < B) (hsmall : B ≤ c.mass / 2)
    {D : ℝ} {u : x.H.E} (hu : boundedEnergy x D u) :
    boundedEnergy x (2*D) (hardShiftGatedRaising hB hsmall u) ∧
    boundedEnergy x (2*D) ((hardShiftGatedRaising hB hsmall).adjoint u) := by
  let R := hardShiftGatedRaising (x := x) hB hsmall
  have hu' : x.F.energy.P (Iic D) u = u := hu
  suffices h : x.F.energy.P (Iic (2*D))ᶜ (R u) = 0 ∧
      x.F.energy.P (Iic (2*D))ᶜ (R.adjoint u) = 0 by
    simp only [rareReturn_energy_compl measurableSet_Iic, sub_eq_zero] at h
    exact ⟨h.1.symm, h.2.symm⟩
  constructor
  · apply ext_inner_left ℂ
    intro v
    rw [inner_zero_right, ← (x.F.energy.P (Iic (2*D))ᶜ).adjoint_inner_left,
      (x.F.energy.symm _ measurableSet_Iic.compl).adjoint_eq, ← hu']
    exact rareReturn_shift_entry_separated hB hsmall measurableSet_Iic measurableSet_Iic.compl
      (fun he hf _ hfe => hf (hfe.trans (mul_le_mul_of_nonneg_left he (by norm_num)))) _ _
  · apply ext_inner_left ℂ
    intro v
    rw [inner_zero_right, ← (x.F.energy.P (Iic (2*D))ᶜ).adjoint_inner_left,
      (x.F.energy.symm _ measurableSet_Iic.compl).adjoint_eq, R.adjoint_inner_right, ← hu',
      ← inner_conj_symm (R (x.F.energy.P (Iic (2*D))ᶜ v)) (x.F.energy.P (Iic D) u)]
    rw [rareReturn_shift_entry_separated hB hsmall measurableSet_Iic.compl measurableSet_Iic
      (fun he hf hef _ => he (by
        change _ ≤ 2*D
        change _ ≤ D at hf
        linarith)) v u, map_zero]

end QG.Scalar.Fields
