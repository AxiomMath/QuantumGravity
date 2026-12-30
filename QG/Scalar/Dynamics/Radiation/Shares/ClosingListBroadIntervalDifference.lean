import QG.Scalar.Fields.Newton.Profiles.NewtonColourSymmetric
import QG.Scalar.Scattering.Collision.Generators.CoreDense

/-! Bounded difference of two installed interval generators on the collision core. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Scattering Fields QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private projected_energy from QG.Scalar.Integration.LocalTests.RegisteredColourMatrix

set_option autoImplicit false

/-- The countwise interior difference gives one bounded operator for the
difference of the installed interval graphs. -/
theorem broad_interval_difference {c : Constants} {s : Schedule} {visible first : ℕ}
    {stage : ℕ → ℕ} {K : ℕ → ℕ → Op completedHilbert} {near T T' : ℕ → Op completedHilbert}
    {C d : ℝ} {A : Set ℝ} (hd : 0 < d) (hA : MeasurableSet A) (hAin : A ⊆ Icc (d/4) (4*d))
    (D : Interval c s visible first stage K near T C A)
    (F : Interval c s visible first stage K near T' C A)
    (hInt : ∀ j ∈ subtractedIndices c first (4*d), ∀ n (v : completedHilbert.E),
      finiteCount (base c) n v →
      let w := interior c visible stage near T j v - interior c visible stage near T' j v
      finiteCount (base c) (n+1) w ∧ ‖w‖ ≤ d^102 * ‖v‖) :
    ∃ R : Op completedHilbert, ‖R‖ ≤ 4*d^102 ∧
      ∀ x ∈ collisionCore (base c), ∀ y z,
        Graph D.generator.operator x y → Graph F.generator.operator x z → y-z = R x := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let P := E.P A
  let I := subtractedIndices c first (4*d)
  let difference (j : ℕ) := interior c visible stage near T j - interior c visible stage near T' j
  let S : Op completedHilbert := ∑ j ∈ I, polarized c s j (difference j)
  let R : Op completedHilbert := P*S*P
  have hPrice : 0 ≤ d^102 := pow_nonneg hd.le _
  have hS (n : ℕ) (v : completedHilbert.E) (hv : finiteCount (base c) n v) :
      ‖S v‖ ≤ 4*d^102 * ‖v‖ := by
    apply (polarized_sum_count_norm c s I n hPrice difference _ v hv).2
    intro j hj w hw
    simpa only [difference, sub_apply] using hInt j hj n w hw
  have hSNorm : ‖S‖ ≤ 4*d^102 := by
    apply S.opNorm_le_bound (mul_nonneg (by norm_num) hPrice)
    intro v
    let u (n : ℕ) := E.P (Iic (n : ℝ)) ((base c).F.number.P (Iic (n : ℝ)) v)
    have hu : Tendsto u atTop (𝓝 v) := collisionCore_project_tendsto (base c) v
    refine le_of_tendsto_of_tendsto ((S.continuous.tendsto v).comp hu).norm
      (hu.norm.const_mul _) (Eventually.of_forall fun n => ?_)
    obtain ⟨m, _, _, hCount⟩ := collisionCore_project_mem (base c) n (n : ℝ) v
    exact hS m (u n) hCount
  have hP (v : completedHilbert.E) : ‖P v‖ ≤ ‖v‖ :=
    (fromSpectral E).toEvents.contract hA v
  refine ⟨R, R.opNorm_le_bound (mul_nonneg (by norm_num) hPrice) fun v => ?_, ?_⟩
  · change ‖P (S (P v))‖ ≤ 4*d^102 * ‖v‖
    exact (hP _).trans ((S.le_of_opNorm_le hSNorm _).trans
      (mul_le_mul_of_nonneg_left (hP _) (mul_nonneg (by norm_num) hPrice)))
  intro x hx y z hy hz
  obtain ⟨n, b, hxEnergy, hxCount⟩ := hx
  obtain ⟨m, hm⟩ := exists_nat_ge b
  have hxBound : boundedEnergy (base c) (m : ℝ) x := boundedEnergy_mono hm hxEnergy
  let u := P x
  have huBound : boundedEnergy (base c) (4*d) u :=
    projected_energy c hA (fun e he => (hAin he).2) x
  have hD := D.series m n x hxBound hxCount
  have hF := F.series m n x hxBound hxCount
  change Graph D.generator.operator x (P (QG.Scalar.Laboratory.newtonColourSeries c s visible first stage K near T n u))
    at hD
  change Graph F.generator.operator x (P (QG.Scalar.Laboratory.newtonColourSeries c s visible first stage K near T' n u))
    at hF
  have hRow (j : ℕ) :
      polarized c s j (interior c visible stage near T j) -
        polarized c s j (interior c visible stage near T' j) =
      polarized c s j (difference j) := by
    simp only [difference, QG.Scalar.Integration.RegisteredSplitting.ColourSeries.polarized, mul_sub, sub_mul]
    rw [← smul_sub]
    congr 1
    abel
  have hSeries : QG.Scalar.Laboratory.newtonColourSeries c s visible first stage K near T n u -
      QG.Scalar.Laboratory.newtonColourSeries c s visible first stage K near T' n u = S u := by
    rw [newton_colour_series_eq c s visible first stage K near T n huBound,
      newton_colour_series_eq c s visible first stage K near T' n huBound,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    rw [show S u = ∑ j ∈ I, polarized c s j (difference j) u from sum_apply _ _ _]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hRow, sub_apply]
  rw [graphUnique hy hD, graphUnique hz hF, ← map_sub, hSeries]
  rfl

end QG.Scalar.Dynamics.Radiation
