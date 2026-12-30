import QG.Scalar.Scattering.Shifts.HardShiftPairOperator
import QG.Scalar.Scattering.Delay.DelayFockTransfer

/-! Strong free-conjugation limits of the physical two-to-three block. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.HardShift

open private hardShiftInvariant_valid hardShiftPairSection hardShiftPairVector hardShiftPairSection_ordered
  from QG.Scalar.Scattering.Shifts.HardShiftPairOperator
open private hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain

private theorem hardShiftInvariant_free {c : Constants} {x : Realized c} (n : ℕ)
    (t : ℝ) (u : x.H.E) :
    invariant c (x.F.wave n (x.F.free t u)) =ᵐ[sectorMeasure n]
      hardShiftFreeMultiply c t (invariant c (x.F.wave n u)) := by
  have h : x.F.wave n (x.F.free t u) =ᵐ[volume] fun k =>
      forward c.hbar t (freeTotal c.hbar k).1 • x.F.wave n u k :=
    fock_energy_bounded_wave x.F (forwardBB c.hbar t) n u
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
    (inv_ne_zero c.quantum.ne')).ae h] with q hq
  have he : freeTotal c.hbar (c.hbar⁻¹ • q) = total q := by
    rw [freeTotal_eq_total, smul_inv_smul₀ c.quantum.ne']
  funext i
  simp only [invariant, hardShiftFreeMultiply, hq, he, Pi.smul_apply, smul_eq_mul]
  ring

private theorem hardShiftFreeMultiply_congr {c : Constants} {n : ℕ}
    {u v : Sector n} (h : u =ᵐ[volume] v) (t : ℝ) :
    hardShiftFreeMultiply c t u =ᵐ[sectorMeasure n] hardShiftFreeMultiply c t v :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (h.mono fun k hk => funext fun i =>
      congrArg (fun f : Spins n → ℂ => forward c.hbar t (total k).1 * f i) hk)

private theorem hardShiftFreeMultiply_cartesian_diag {c : Constants} {n : ℕ}
    (t : ℝ) (u : Sector n) :
    (sectorInner (cartesian c (hardShiftFreeMultiply c t u))
      (cartesian c (hardShiftFreeMultiply c t u))).re =
      (sectorInner (cartesian c u) (cartesian c u)).re := by
  have hn (e : ℝ) : ‖forward c.hbar t e‖ = 1 := by
    unfold forward
    rw [neg_mul, mul_comm Complex.I, ← neg_mul, ← Complex.ofReal_neg]
    exact Complex.norm_exp_ofReal_mul_I _
  simp only [sectorInner_diag_re, cartesian, hardShiftFreeMultiply, norm_div, norm_mul, hn, one_mul]

theorem hardShiftPairOperator_free_tendsto {c : Constants} {x : Realized c} {B : ℝ}
    (p : Packets x) (hB : 0 < B) (hsmall : B ≤ c.mass / 2) (u : x.H.E) :
    Tendsto (fun t : ℝ => hardShiftPairOperator p hB hsmall (x.F.free t u)) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨v, hvw, hv, hs, hfin, _⟩ := exists_hardShift_measurable_representative c
    (hardShiftInvariant_valid (c := c) (x := x) u)
  have hc : 0 < c.mass := lt_of_lt_of_le hB (by linarith)
  have hlim := hardShiftFreeMarked_cartesian_diag_tendsto c hB hsmall hc le_rfl hv hs hfin
  have hNorm (t : ℝ) :
      ‖hardShiftPairOperator p hB hsmall (x.F.free t u)‖ ≤
        Real.sqrt 3 * Real.sqrt ((sectorInner
          (cartesian c (hardShiftFreeMarked c B c.mass t v))
          (cartesian c (hardShiftFreeMarked c B c.mass t v))).re) := by
    have he := (hardShiftInvariant_free 2 t u).trans (hardShiftFreeMultiply_congr hvw t)
    have he' := hardShift_cartesian_congr c (marked_congr (hardShiftData c hB hsmall) he)
    change ‖hardShiftPairVector p hB hsmall (x.F.free t u)‖ ≤ _
    unfold hardShiftPairVector
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    refine (inject_norm_le_normSector p (hardShiftPairSection_ordered hB hsmall (x.F.free t u))).trans ?_
    unfold normSector hardShiftPairSection
    rw [Boson.sectorInner_congr he' he', ← hardShiftFreeMultiply_cartesian_diag (-t),
      ← hardShiftFreeMarked_eq_conjugate c hB hsmall]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) hNorm
  simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero] using
    tendsto_const_nhds.mul ((Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hlim)

theorem hardShiftPairOperator_freeConjugate_tendsto {c : Constants} {x : Realized c} {B : ℝ}
    (p : Packets x) (hB : 0 < B) (hsmall : B ≤ c.mass / 2) (u : x.H.E) :
    Tendsto (fun t : ℝ => x.F.free (-t) (hardShiftPairOperator p hB hsmall (x.F.free t u)))
      (cocompact ℝ) (𝓝 0) :=
  delay_free_conjugate_tendsto_of_right x _ u (hardShiftPairOperator_free_tendsto p hB hsmall u)

end QG.Scalar.Scattering
