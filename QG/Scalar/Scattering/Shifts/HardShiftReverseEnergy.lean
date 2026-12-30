import QG.Scalar.Scattering.Shifts.HardShiftPairLimits
import QG.Scalar.Scattering.Shifts.HardShiftEnergyBand
import QG.Scalar.Scattering.Radial.FockSectorStrong
import QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
import QG.Spectral.Powers

/-! Reverse energy support and homogeneous graph price of the physical
adjoint pair block. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift Recognition

open private hardShift_cartesian_congr hardShift_invariant_congr
  from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

variable {c : Constants} {x : Realized c}

private theorem hardShiftEnergyIic_wave (D : ℝ) (n : ℕ) (u : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (x.F.energy.P (Iic D) u) k =
      if (freeTotal c.hbar k).1 ≤ D then x.F.wave n u k else 0 := by
  rw [x.F.totalEnergy _ measurableSet_Iic]
  exact x.F.particles _ (measurable_fst measurableSet_Iic) n u

private theorem hardShiftMarked_zero_at_outputCap {B D : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    {u : Sector 2} (hu : ∀ q : Shell 2, (total q).1 ≤ 2*D → ∀ s, u q s = 0)
    {k : Shell 3} (hk : (total k).1 ≤ D) (a : Spins 3) :
    marked (hardShiftData c hB hsmall) u k a = 0 := by
  unfold Canonical.HardShift.marked
  split_ifs with h
  · have hh : hardShiftMask c B (arguments k) ≠ 0 := h.2
    have hSample (i : Fin 2) (z : Sample) :
        sample c k i (fun j => a j.castSucc) u z = 0 := by
      unfold sample
      split_ifs with hz
      · have he := (hardShiftMask_incomingBand c hB hsmall h.1 hh i hz.1.1 z.2).2.2.2
        have hzE : (total (incoming c k i z.1 z.2)).1 ≤ 2*D :=
          he.trans (mul_le_mul_of_nonneg_left hk (by norm_num))
        simp only [hu _ hzE, mul_zero, Finset.sum_const_zero]
      · rfl
    simp only [hSample, integral_zero, mul_zero, Finset.sum_const_zero]
  · rfl

private theorem hardShiftRaise_zero_at_outputCap {B D : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    {u : Sector 2} (hu : ∀ q : Shell 2, (total q).1 ≤ 2*D → ∀ s, u q s = 0)
    {k : Shell 3} (hk : (total k).1 ≤ D) (a : Spins 3) :
    raise (hardShiftData c hB hsmall) u k a = 0 := by
  unfold Canonical.HardShift.raise symmetrize
  have hzero (σ : Equiv.Perm (Fin 3)) :
      marked (hardShiftData c hB hsmall) u (k ∘ σ) (a ∘ σ) = 0 := by
    apply hardShiftMarked_zero_at_outputCap hB hsmall hu
    rwa [total_perm]
  simp only [hzero, Finset.sum_const_zero, zero_div, mul_zero]

/-- No input above twice the observed output ceiling contributes to
the exact raising block. -/
theorem hardShiftPairOperator_energy_sandwich (p : Packets x) {B : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2) (D : ℝ) :
    x.F.energy.P (Iic D) * hardShiftPairOperator p hB hsmall =
      x.F.energy.P (Iic D) * hardShiftPairOperator p hB hsmall * x.F.energy.P (Iic (2*D)) := by
  ext u
  let A := hardShiftPairOperator p hB hsmall
  let Q := x.F.energy.P (Iic (2*D))
  let P := x.F.energy.P (Iic D)
  let L : Sector 2 := fun q s =>
    if (total q).1 ≤ 2*D then 0 else invariant c (x.F.wave 2 u) q s
  have hu : invariant c (x.F.wave 2 (u-Q u)) =ᵐ[sectorMeasure 2] L := by
    have hw : x.F.wave 2 (u-Q u) =ᵐ[volume] fun k s =>
        if (freeTotal c.hbar k).1 ≤ 2*D then 0 else x.F.wave 2 u k s := by
      filter_upwards [fock_wave_sub x.F 2 u (Q u), hardShiftEnergyIic_wave (2*D) 2 u]
        with k hk hQ
      rw [hk]
      change x.F.wave 2 u k - x.F.wave 2 (Q u) k = _
      change x.F.wave 2 (Q u) k = _ at hQ
      rw [hQ]
      split_ifs
      · exact sub_self _
      · exact sub_zero _
    apply (withDensity_absolutelyContinuous _ _).ae_le
    have hi := hardShift_invariant_congr c hw
    filter_upwards [hi] with q hq
    rw [hq]
    have he : freeTotal c.hbar (c.hbar⁻¹ • q) = total q := by
      rw [freeTotal_eq_total, smul_inv_smul₀ c.quantum.ne']
    funext s
    simp only [invariant, L, he]
    split_ifs <;> simp
  have hA : x.F.wave 3 (A (u-Q u)) =ᵐ[volume]
      cartesian c (raise (hardShiftData c hB hsmall) L) :=
    (hardShiftPairOperator_wave p hB hsmall (u-Q u)).trans
      (hardShift_cartesian_congr c (raise_congr (hardShiftData c hB hsmall) hu))
  have hz : P (A (u-Q u)) = 0 := by
    apply Boson.wave_eq_zero x.F
    intro n
    by_cases hn : 3 = n
    · subst n
      filter_upwards [hardShiftEnergyIic_wave D 3 (A (u-Q u)), hA] with k hk hW
      rw [hk]
      by_cases hE : (freeTotal c.hbar k).1 ≤ D
      · rw [ite_eq_left hE, hW]
        funext a
        have hE' : (total (c.hbar • k)).1 ≤ D := by rwa [← freeTotal_eq_total]
        have hzero := hardShiftRaise_zero_at_outputCap hB hsmall
          (u := L) (fun q hq s => ite_eq_left hq) hE' a
        simp [cartesian, hzero]
      · exact ite_eq_right hE
    · filter_upwards [hardShiftEnergyIic_wave D n (A (u-Q u)),
        hardShiftPairOperator_other p hB hsmall hn (u-Q u)] with k hk hW
      rw [hk, hW]
      split_ifs <;> rfl
  change P (A u) = P (A (Q u))
  simpa only [map_sub, sub_eq_zero] using hz

/-- The Hilbert adjoint sends the outgoing energy slice \(E\le D\)
into the incoming slice \(e\le 2D\). -/
theorem hardShiftPairAdjoint_boundedEnergy (p : Packets x) {B D : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2) {w : x.H.E} (hw : boundedEnergy x D w) :
    boundedEnergy x (2*D) ((hardShiftPairOperator p hB hsmall).adjoint w) := by
  have h := congrArg star (hardShiftPairOperator_energy_sandwich p hB hsmall D)
  rw [star_mul, star_mul, star_mul,
    (x.F.energy.symm _ measurableSet_Iic).star_eq,
    (x.F.energy.symm _ measurableSet_Iic).star_eq] at h
  have hval := congrArg (fun T : Op x.H => T w) h
  change x.F.energy.P (Iic D) w = w at hw
  change (hardShiftPairOperator p hB hsmall).adjoint (x.F.energy.P (Iic D) w) =
    x.F.energy.P (Iic (2*D))
      ((hardShiftPairOperator p hB hsmall).adjoint (x.F.energy.P (Iic D) w)) at hval
  rw [hw] at hval
  exact hval.symm

private theorem hardShiftHomogeneousGraph_of_cut {D q : ℝ} (hD : 0 ≤ D) (hq : 0 ≤ q)
    {w : x.H.E} (hw : boundedEnergy x D w) :
    ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) w z ∧ ‖z‖ ≤ D^q * ‖w‖ := by
  have hn : x.F.energy.law w (Iic D)ᶜ = 0 := (lawZero _ measurableSet_Iic.compl w).mpr (by
    rw [x.F.totalEnergy _ measurableSet_Iic.compl]
    apply Boson.wave_eq_zero x.F
    intro n
    filter_upwards [x.F.particles (Prod.fst ⁻¹' (Iic D)ᶜ)
      (measurable_fst measurableSet_Iic.compl) n w, (boundedEnergy_iff D w).mp hw n]
      with k hk hwk
    rw [hk]
    by_cases he : (freeTotal c.hbar k).1 ∈ Iic D
    · exact ite_eq_right (fun h => h he)
    · have hgt : D < (freeTotal c.hbar k).1 := lt_of_not_ge he
      simp [hwk hgt])
  have he : ∀ᵐ e ∂x.F.energy.law w, e ∈ Iic D := ae_iff.mpr hn
  have hb : ∀ᵐ e ∂x.F.energy.law w, ‖radialFockEnergySymbol 0 q e‖ ≤ D^q * ‖(1 : ℂ)‖ := by
    filter_upwards [he, positiveAE (fockEnergy_nonnegative x.F) w] with e he he₀
    simp only [radialFockEnergySymbol, zero_add, Complex.norm_real, norm_one, mul_one,
      Real.norm_of_nonneg (Real.rpow_nonneg he₀ q)]
    exact Real.rpow_le_rpow he₀ he hq
  exact QG.Spectral.graphOfDomination (radialFockEnergySymbol_measurable 0 q) measurable_const
    (QG.Spectral.graphOne x.F.energy w) (Real.rpow_nonneg hD q) hb

theorem hardShiftPairAdjoint_homogeneousGraph (p : Packets x) {B D q : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hD : 0 ≤ D) (hq : 0 ≤ q)
    {w : x.H.E} (hw : boundedEnergy x D w) :
    let v := (hardShiftPairOperator p hB hsmall).adjoint w
    ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) v z ∧ ‖z‖ ≤ (2*D)^q * ‖v‖ :=
  hardShiftHomogeneousGraph_of_cut (by positivity) hq (hardShiftPairAdjoint_boundedEnergy p hB hsmall hw)

end QG.Scalar.Scattering
