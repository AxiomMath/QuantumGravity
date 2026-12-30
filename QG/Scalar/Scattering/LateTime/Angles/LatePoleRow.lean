import QG.Scalar.Scattering.LateTime.Angles.LatePoleOrder
import QG.Scalar.Scattering.LateTime.Angles.LateAngularPull

/-! A bound at any smaller positive floor gives integrability on the
two disjoint pole regions. Its cost is absent from the phase estimate. -/

noncomputable section
open Filter Set MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private occupationFibreMeasure_finite from QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorMeasure

variable {c : Constants} {δ e κ D : ℝ} {n : ℕ}
    {K : KernelRS 2 2} {U : Shell n × Shell 2 → ℂ}

set_option maxHeartbeats 600000 in
theorem late_pole_row (hδ : 0 < δ) (hκ : 0 < κ) (he : e ≤ 1)
    (hf : LateLabFloor κ K)
    (hm : ∀ i j, Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i j))
    (hb : ∀ r > (0:ℝ), ∃ η ∈ Ioc (0:ℝ) r, ∃ B, LateAngularBound K η e B)
    (hU : Measurable U) (hD : ∀ z, ‖U z‖ ≤ D)
    (hs : ∀ z, U z ≠ 0 → ‖z.1‖ ≤ 1 ∧ LateLabRegion δ e (c.hbar • z.2))
    (i j : Spins 2) :
    lateAngularRow (m:=0) (l:=0) c K i j U =
      lateAngularRow (m:=0) (l:=0) c (latePoleKernel false K) i j U +
      lateAngularRow (m:=0) (l:=0) c (latePoleKernel true K) i j U := by
  obtain ⟨a,C,_,hp⟩ := late_angular_pull_bound c 2 2
  obtain ⟨η,hη,B,hB⟩ := hb (min 1 (min δ (κ*δ^8)))
    (lt_min one_pos (lt_min hδ (by positivity)))
  let J := max B (C/η^a)
  have hpull := hp ⟨hη.1,hη.2.trans (min_le_left _ _)⟩ he (le_max_right _ _)
    (hB.mono (le_max_left B (C/η^a)))
  have hη' := hη.2.trans (min_le_right _ _)
  have hd := hη'.trans (min_le_left _ _)
  have hk := hη'.trans (min_le_right _ _)
  have hD₀ := (norm_nonneg _).trans (hD 0)
  funext z
  let q := c.hbar • z.2
  let μ := occupationFibreMeasure 0 (total q)
  let : IsFiniteMeasure μ := occupationFibreMeasure_finite _ _
  let F (b : Bool) (p : Shell 2) :=
    lateAngularPull c (latePoleKernel b K) p q i j * U (z.1,c.hbar⁻¹ • p)
  have hi (b : Bool) : Integrable (F b) μ := by
    have hm' : Measurable (F b) :=
      ((measurable_lateAngularPull c (late_pole_measurable b (hm i j))).comp
        (measurable_id'.prodMk measurable_const)).mul
        (hU.comp (measurable_const.prodMk (measurable_id'.const_smul c.hbar⁻¹)))
    refine (integrable_const (4*J^2*D)).mono' hm'.aestronglyMeasurable ?_
    filter_upwards [ae_occupationFibreMeasure_total 0 (total q)] with p ht
    by_cases hn : F b p = 0
    · rw [hn,norm_zero]
      positivity
    have hu : U (z.1,c.hbar⁻¹ • p) ≠ 0 := right_ne_zero_of_mul hn
    have hh : latePoleKernel b K p q i j ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul hn)
    have ho : latePoleSide (restShape p) (restShape q) = b := by
      by_contra h
      exact hh (ite_eq_right h)
    have heq : latePoleKernel b K p q i j = K p q i j := ite_eq_left ho
    have hin := (hs _ hu).2
    change LateLabRegion δ e (c.hbar • c.hbar⁻¹ • p) at hin
    rw [smul_inv_smul₀ c.quantum.ne'] at hin
    have hleg := hf p q ht (hin.future hδ) (hin.energy.trans he) i j (heq ▸ hh)
    have hq : LateLabRegion η e q := by
      refine ⟨ht ▸ hin.energy,ht ▸ hd.trans hin.mass,fun l => hk.trans ?_⟩
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hin.mass 8) hκ.le).trans (hleg l)
    have hprice := (hpull p q ht hq (fun l => hd.trans (hin.leg l)) i j).1
    have hrepr : F b p = lateAngularPull c K p q i j * U (z.1,c.hbar⁻¹ • p) := by
      dsimp only [F,lateAngularPull]
      rw [heq]
    rw [hrepr,norm_mul]
    exact mul_le_mul hprice (hD _) (norm_nonneg _) (by positivity)
  rw [Pi.add_apply,late_angular_pull_row,late_angular_pull_row,late_angular_pull_row,
    ← integral_add (hi false) (hi true)]
  apply integral_congr_ae
  filter_upwards with p
  cases h : latePoleSide (restShape p) (restShape q) <;>
    simp [F,lateAngularPull,latePoleKernel,h,show c.hbar • z.2 = q from rfl]

end QG.Scalar.Scattering
