import QG.Geometry.Hamiltonian.FreeNorm
import QG.Geometry.Hamiltonian.QuadraticVertex
import QG.Scalar.Fields.Newton.Cubic.NewtonPositiveLoads
import QG.Scalar.Geometry.Flow.Composition
import QG.Scalar.Geometry.Flow.EinsteinFlow
import QG.Scalar.Geometry.Flow.LabelHessianEnergy
import QG.Scalar.Laboratory.NewtonDirect

/-! The calibrated Newton trials have nonzero energy amplitudes at both ends
of the short signed entrance. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open QG.Geometry (freeEnergy freeEnergy_eq_zero_iff freeEnergy_nonneg energy_ray_remainder)
open QG.Scalar.Geometry (norm_eq_zero_ae xNorm_eq_of_ae xNorm_zero xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (freeEnergy_eq_normAmp_sq)

set_option autoImplicit false

private theorem free_energy_pos {z : Label} (hz : z ≠ 0) : 0 < freeEnergy z :=
  lt_of_le_of_ne (freeEnergy_nonneg z) (Ne.symm (mt (freeEnergy_eq_zero_iff z).mp hz))

private theorem chart_energy_ray_pos {c : Constants} (C : Chart c) {z : Label} (hz : z ≠ 0) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < C.energy (a • z) := by
  obtain ⟨K, hK⟩ := energy_ray_remainder C z
  have hSmall : ∀ᶠ a : ℝ in 𝓝[>] 0, K * |a| < freeEnergy z := by
    have hCont : ContinuousAt (fun a : ℝ => K * |a|) 0 :=
      (continuous_const.mul continuous_abs).continuousAt
    exact hCont.continuousWithinAt.eventually_lt_const
      (by simpa only [abs_zero, mul_zero] using free_energy_pos hz)
  have hPos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  filter_upwards [hK.filter_mono nhdsWithin_le_nhds, hSmall, hPos] with a hRem hSmallA ha
  have hErr : K * |a| ^ 3 < a ^ 2 * freeEnergy z := by
    calc
      K * |a| ^ 3 = a ^ 2 * (K * |a|) := by rw [pow_succ, sq_abs]; ring
      _ < a ^ 2 * freeEnergy z :=
        mul_lt_mul_of_pos_left hSmallA (sq_pos_of_pos ha)
  have hLower : -(K * |a| ^ 3) ≤ C.energy (a • z) - a ^ 2 * freeEnergy z :=
    (neg_le_neg hRem).trans (neg_abs_le _)
  linarith only [hLower, hErr]

/-- The common strength and time filter gives positive initial norm, smooth
terminal data and positive terminal norm for each prescribed trial. -/
theorem newton_hit_positive {c : Constants} {C : Chart c}
    (e : Canonical.Evolution C) (T : History → Tangent) (δ : ℝ) :
    NewtonTrialFits e T δ (fun z _ t =>
      0 < normAmp (energyData c z) ∧
      SmoothEnergy (e.flow (energyData c z) t) ∧
      0 < normAmp (e.flow (energyData c z) t)) := by
  intro p q f E hCal
  have trial (z h : Label) (hz : Fields.NewtonTrial p q f E z h) :
      ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < C.energy (a • z) :=
    chart_energy_ray_pos C (hz.ne_zero hCal)
  have pair (i j : Bool) := trial _ _ (.inl ⟨i, j, rfl, rfl⟩)
  have ref (j : Bool) := trial _ _ (.inr (.inl ⟨j, rfl, rfl⟩))
  have tensor := trial _ _ (.inr (.inr ⟨rfl, rfl⟩))
  have hEnergy : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ z h, Fields.NewtonTrial p q f E z h →
      0 < C.energy (a • z) := by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (pair i),
      eventually_all.mpr ref, tensor] with a hp hq hf
    intro z h hz
    rcases hz with ⟨i, j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp i j
    · exact hq j
    · exact hf
  have hTime : ∀ᶠ t : ℝ in 𝓝[>] 0, True := Eventually.of_forall fun _ => trivial
  filter_upwards [hEnergy.prod_mk hTime] with y hEnergyY ha ht z h hz he
  have hDate : |y.2| ≤ y.2 := (abs_of_pos ht).le
  obtain ⟨hBall, hSmooth, _⟩ :=
    he.solves.2 y.2 (abs_le.mp (hDate.trans he.horizon.2.le))
  refine ⟨?_, hSmooth, ?_⟩
  · have hp := free_energy_pos (smul_ne_zero ha.ne' (hz.ne_zero hCal))
    rw [freeEnergy_eq_normAmp_sq c] at hp
    have hn : 0 ≤ normAmp (energyData c (y.1 • z)) := Real.sqrt_nonneg _
    apply lt_of_le_of_ne hn
    intro hZero
    simp [← hZero] at hp
  · let u := e.flow (energyData c (y.1 • z)) y.2
    apply lt_of_le_of_ne (show 0 ≤ normAmp u from Real.sqrt_nonneg _)
    intro hZero
    have hAmp : Amplitude u := by
      have h := hSmooth 0
      change Amplitude (fun k => bracket k ^ (0 : ℕ) • u k) at h
      simpa only [pow_zero, one_smul] using h
    have hNorm : xNorm 2 u = 0 := (xNorm_eq_of_ae 2 (norm_eq_zero_ae hAmp hZero.symm)).trans
      (xNorm_zero 2)
    have hE : 0 < e.E u := (he.charges y.2 hDate).2.1.symm ▸ hEnergyY.1 z h hz
    have hBound := (e.analytic u hBall).2.1
    rw [hNorm, mul_zero, abs_of_pos hE] at hBound
    exact (not_le_of_gt hE)
      ((le_add_of_nonneg_right (xNorm_nonneg 2 (e.grad u))).trans hBound)

end QG.Scalar.Laboratory
