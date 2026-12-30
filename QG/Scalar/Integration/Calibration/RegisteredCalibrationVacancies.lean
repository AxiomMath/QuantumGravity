import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDevice
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingVacancyBanks

/-! The actual particle calibration fixes every five- and six-particle
vacancy. The global normalizer excludes even degree eight, independently
of the momentum profile and the physical scale of the vacancy. -/

noncomputable section
open Filter Set MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredHead

open ScalarModel ScalarModel.BH Boson Fields Witness QG.Approximation Recognition QG.Spectral
open QG.Canonical.BindingRanges
open Scattering Scattering.ParticleCalibration Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open private load_le_scaled_count from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {d : ℕ}

private theorem large_count (h : Late c W d) {n : ℕ} {k : Shell n}
    (hk : k ∈ window c d n) : 8 < n := by
  let r := (2 : ℝ)^d
  let R := (2 : ℝ)^Nat.sqrt d
  have hr : 0 < r := by unfold r; positivity
  have hR : 0 < R := by unfold R; positivity
  have hd : Nat.sqrt d < d := by
    apply Nat.sqrt_lt.mpr
    have h₀ := h.far
    have h₁ := Nat.mul_le_mul_right d (show 2 ≤ d by omega)
    omega
  have htwo : 2 * R ≤ r := by
    rw [mul_comm, show R * 2 = (2 : ℝ)^(Nat.sqrt d + 1) by rw [pow_succ]]
    exact pow_le_pow_right₀ (by norm_num) hd
  have hn : 2 * r ≤ (n : ℝ) * c.hbar := calc
    2 * r ≤ 2 * (R * ((n : ℝ) * c.hbar / r)) :=
      mul_le_mul_of_nonneg_left
        (hk.1.trans (mul_le_mul_of_nonneg_left (load_le_scaled_count c d k) hR.le))
        (by norm_num)
    _ = 2 * R * ((n : ℝ) * c.hbar / r) := (mul_assoc _ _ _).symm
    _ ≤ r * ((n : ℝ) * c.hbar / r) :=
      mul_le_mul_of_nonneg_right htwo (by have := c.quantum; positivity)
    _ = (n : ℝ) * c.hbar := by field_simp
  have hl : 4 * c.hbar < r := h.large
  have hlt : (8 : ℝ) < n :=
    lt_of_mul_lt_mul_right (by linarith only [hl, hn] : 8 * c.hbar < n * c.hbar) c.quantum.le
  exact_mod_cast hlt

private theorem zero_row {x : Realized c} {T : Op x.H}
    (h : Late c W d) (row : Row x d T)
    {v : x.H.E} (hv : finiteCount x 8 v) : T v = 0 := by
  have hz : windowCut x d v = 0 := by
    apply Boson.wave_eq_zero x.F
    intro n
    by_cases hn : 8 < n
    · filter_upwards [windowCut_wave x d n v, (finiteCount_iff 8 v).mp hv n hn] with k ha hb
      simp only [ha, hb, Pi.zero_apply, ite_self]
    filter_upwards [windowCut_wave x d n v] with k ha
    exact ha.trans (ite_eq_right (fun hk => hn (large_count h hk)))
  have hr : T * windowCut x d = T := by
    simpa only [star_mul, row.self.star_eq, (windowCut_projection x d).1.star_eq]
      using congrArg star row.active
  exact (DFunLike.congr_fun hr v).symm.trans (by rw [mul_apply_eq_comp, hz, map_zero])

variable {start σ : ℝ} {first : ℕ} {F : Table c}
    (P : Calibration c W start σ first F)

/-- Neither sign of the physical particle product changes these counts. -/
theorem particle_low {v : completedHilbert.E} (hv : finiteCount (base c) 8 v) :
    P.particle.map v = v ∧ P.particle.map.symm v = v := by
  have hp : P.particle.map v = v := by
    apply product_fixed P.row (P.colour 0) (P.colour 1)
    intro i
    by_cases hi : first ≤ i
    · exact zero_row (P.late i hi) (P.row i) hv
    rw [dyad, ite_eq_right hi]
    rfl
  exact ⟨hp, P.particle.map.symm_apply_eq.mpr hp.symm⟩

theorem particle_vacancy {I : Set ℝ} {V : Vacancy (base c) I}
    {v : completedHilbert.E} (hv : V.reads v) :
    P.particle.map v = v ∧ P.particle.map.symm v = v :=
  particle_low P ((finiteCount_iff (x := base c) 8 v).mpr
    (fun n hn => hv.1 n (by omega) (by omega)))

end QG.Scalar.Integration.RegisteredHead
