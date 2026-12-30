import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedSoftEnvelope
import QG.Scalar.Scattering.SoftLimits.Packets.SoftUniformHilbertSchmidt

/-! The same common soft-energy envelope for the original mark. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private shellAt_eq_momentumMap from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuartic
open private invariantMass_total_shellAt shellAt_leg_ne_zero_iff
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedOrdinary
open private restSoftEnergy_shellAt soft_log_power_bound envelope_at_scaled_energy
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedSoftEnvelope
open private minkowski_sub_null from QG.Scalar.Scattering.Collision.Occupation.AddedMarkEnergy
open private uniform_original_ratio_abs_le_one from QG.Scalar.Scattering.SoftLimits.Packets.SoftUniformHilbertSchmidt

private theorem hard_remainder_future_of_soft_bound {p : Shell 2} {q : Shell 3}
    (hp : total p ∈ futureCone) (he : total p = total q) (a : Fin 3)
    (hE : restSoftEnergy (total p) (q a) < invariantMass (total p) / 2) :
    total p - nullVec (q a) ∈ futureCone := by
  let m := invariantMass (total p)
  let R := total p - nullVec (q a)
  let v : Shell 2 := ![q (a+1), q (a+2)]
  have hR : R = total v := by
    dsimp only [R, v]
    rw [he]
    simp only [total, Fin.sum_univ_three, Fin.sum_univ_two]
    fin_cases a <;> simp <;> abel
  have hm := invariantMass_pos_of_future _ hp
  have hm₂ := invariantMass_sq_of_future _ hp
  have hE' := (div_lt_iff₀ hm).mp (show -minkowski (total p) (nullVec (q a)) / m < m / 2 from hE)
  have hmass : 0 < -minkowski R R := by
    unfold R
    rw [minkowski_sub_null]
    have heq : m^2 = -minkowski (total p) (total p) := by
      rw [minkowski, real_inner_self_eq_norm_sq, hm₂]
      ring
    linarith only [heq, hE']
  change R ∈ futureCone
  rw [hR] at hmass ⊢
  exact ordinary_total_future_of_mass_pos v (Real.sqrt_pos_of_pos hmass)

theorem exists_originalMark_shellAt_softEnvelope (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Shell 2) (q : Shell 3) (a : Fin 3) (i j : Axis),
      total p ∈ futureCone → total p = total q → invariantMass (total p) ≤ 1 →
      q (a+1) ≠ 0 → ∀ P ∈ futureCone, L ≤ invariantMass P →
      |originalMark A c (shellAt p (invariantMass P) P) (shellAt q (invariantMass P) P) a i j| ≤
        C * fixedTotalMarkedSoftEnvelope a (p,q) := by
  have hc : Continuous (fun t => |A.ceiling t|) := ((A.windows.1 0).2.continuous).abs
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := (1/2 : ℝ))).image hc).bddAbove
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩)
  let B := c.mass⁻¹
  have hB : 0 < B := inv_pos.mpr (planck_pos c)
  obtain ⟨J, hJ, hlog⟩ := soft_log_power_bound B hB 1
  let V := M * c.vertex^3 / Real.sqrt 3
  have hV : 0 ≤ V := by unfold V; positivity [vertex_pos c]
  let C := V * J * L^(-(3/4) : ℝ)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro p q a i j hp hpq hm₀ hq P hP hLP
  let t := invariantMass P
  let u := shellAt p t P
  let v := shellAt q t P
  let m := invariantMass (total u)
  let z := m / c.mass
  let ε := restSoftEnergy (total u) (v a)
  let ε₀ := restSoftEnergy (total p) (q a)
  have ht := invariantMass_pos_of_future P hP
  have hm_eq : m = t * invariantMass (total p) := invariantMass_total_shellAt p hP
  have hm : 0 < m := hm_eq ▸ mul_pos ht (invariantMass_pos_of_future _ hp)
  have hu : total u ∈ futureCone := ordinary_total_future_of_mass_pos u hm
  have hv : v (a+1) ≠ 0 := (shellAt_leg_ne_zero_iff q hP _).mpr hq
  have huv : total u = total v := by
    dsimp only [u, v, t]
    rw [shellAt_eq_momentumMap p hP, shellAt_eq_momentumMap q hP,
      ordinary_total_momentumMap, ordinary_total_momentumMap, total_smul _ ht.le, total_smul _ ht.le, hpq]
  have hε_eq : ε = t * ε₀ := restSoftEnergy_shellAt p q a hp hP
  have hz₀ : 0 < z := div_pos hm (planck_pos c)
  change |originalMark A c u v a i j| ≤ _
  by_cases hz : z < 1/2
  · have hrho : -minkowski (total u) (nullVec (v a)) / m^2 = ε/m := by
      unfold ε restSoftEnergy
      rw [div_div, pow_two]
    by_cases hr : A.ratio z (ε/m) = 0
    · have hzero : originalMark A c u v a i j = 0 := by
        unfold originalMark
        dsimp only
        change _ * A.ratio z (-minkowski (total u) (nullVec (v a)) / m^2) / _ = 0
        rw [hrho, hr, mul_zero, zero_div]
      rw [hzero, abs_zero]
      exact mul_nonneg hC (nonneg_fixedTotalMarkedSoftEnvelope a (p,q))
    have hsupport := (A.windows.2.2.2 z ⟨hz₀,hz⟩).1 (subset_tsupport _ hr)
    have hlow : m * z^6 ≤ ε := by simpa only [mul_comm m] using (le_div_iff₀ hm).mp hsupport.1
    have hε : 0 < ε := (mul_pos hm (pow_pos hz₀ 6)).trans_le hlow
    have hsoft : v a ≠ 0 := by
      intro he
      have hεzero : ε = 0 := by simp [ε, he, restSoftEnergy, minkowski, nullVec]
      exact hε.ne' hεzero
    have hup : ε < m / 2 := by
      have h := (div_le_iff₀ hm).mp hsupport.2
      have hzfour := (pow_lt_pow_left₀ hz hz₀.le (by decide : 4 ≠ 0))
      exact h.trans_lt (by nlinarith [mul_lt_mul_of_pos_right hzfour hm])
    have hε₀ : ε₀ ∈ Ioc (0 : ℝ) 1 := by
      have h := hup.trans (half_lt_self hm)
      rw [hε_eq, hm_eq] at h
      rw [hε_eq] at hε
      exact ⟨pos_of_mul_pos_right hε ht.le, ((mul_lt_mul_iff_right₀ ht).mp h).le.trans hm₀⟩
    have hhard := hard_remainder_future_of_soft_bound hu huv a hup
    have hraw := abs_originalMark_le_restEnergy A c u v a i j hu hsoft hv hhard
    change |originalMark A c u v a i j| ≤
      |A.ceiling z| * ((c.vertex*m)^2 * (1+|Real.log z|)/2) * (2*c.vertex*m) /
        ε * |A.ratio z (ε/m)| / Real.sqrt 3 at hraw
    have hb : |A.ceiling z| ≤ M := hM ⟨z, ⟨hz₀.le,hz.le⟩, rfl⟩
    have hr' : |A.ratio z (ε/m)| ≤ 1 := by
      rw [hA]
      exact uniform_original_ratio_abs_le_one _ _
    have hzB : z = B * m := by unfold z B; rw [div_eq_inv_mul]
    have hℓ : 1 + |Real.log z| = 1 + Real.log (1/(B*m)) := by
      rw [← hzB, one_div, Real.log_inv, abs_of_neg (Real.log_neg hz₀ (hz.trans (by norm_num)))]
    calc
      _ ≤ |A.ceiling z| * ((c.vertex*m)^2 * (1+|Real.log z|)/2) * (2*c.vertex*m) /
          ε * |A.ratio z (ε/m)| / Real.sqrt 3 := hraw
      _ ≤ M * ((c.vertex*m)^2 * (1+|Real.log z|)/2) * (2*c.vertex*m) /
          ε * 1 / Real.sqrt 3 := by
        gcongr <;> positivity [vertex_pos c]
      _ = V * (m^3 * (1+Real.log (1/(B*m))) / ε) := by
        rw [hℓ]
        unfold V
        ring
      _ ≤ V * (J * ε^(-(3/4) : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hV
        simpa only [pow_one, ← hzB] using hlog m ε hm (by rw [← hzB]; linarith) (by rwa [← hzB])
      _ ≤ C * fixedTotalMarkedSoftEnvelope a (p,q) := by
        rw [hε_eq, ← mul_assoc]
        unfold C
        rw [mul_assoc (V * J)]
        exact mul_le_mul_of_nonneg_left (envelope_at_scaled_energy hε₀ hL hLP) (mul_nonneg hV hJ)
  · have hzero : originalMark A c u v a i j = 0 := by
      unfold originalMark
      dsimp only
      rw [show A.ceiling (invariantMass (total u) / c.mass) = 0 from A.windows.2.2.1 z (le_of_not_gt hz)]
      simp only [zero_mul, zero_div]
    rw [hzero, abs_zero]
    exact mul_nonneg hC (nonneg_fixedTotalMarkedSoftEnvelope a (p,q))

end QG.Scalar.Scattering
