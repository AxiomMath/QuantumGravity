import QG.Scalar.Integration.LocalTests.RegisteredTensorIncident
import QG.Scalar.Integration.LocalTests.RegisteredTensorIntegral
import QG.Scalar.Integration.LocalTests.RegisteredTensorSmooth

/-! Measurability of the tensor read on its one- and two-particle carriers. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredTensor

open ScalarModel Boson.Removal Boson.TensorTests
open Fields.ScalarConversion (bump bump_smooth lowBand_measurable)
open private trialScreenProject from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalScreenNorm

set_option autoImplicit false

private theorem incident_coord_measurable (a : ℝ) (j : ℕ) (u : Lp ℂ 2 (dm 1))
    (d : Component) : Measurable (fun p : Space3 => incident a j p (readOne u p) d) := by
  have hRead (b : Component) : Measurable (fun p : Space3 => readOne u p b) :=
    (Lp.stronglyMeasurable u).measurable.comp
      ((measurable_pi_iff.mpr fun _ : Fin 1 => measurable_id).prodMk measurable_const)
  have hProj : Measurable (fun p : Space3 => trialScreenProject p (readOne u p) d) :=
    Finset.measurable_fun_sum _ fun b _ => (hRead b).mul (measurable_screenCoordinate b d)
  simp only [incident, ite_apply, Pi.zero_apply]
  refine Measurable.ite (lowBand_measurable a j) ?_ measurable_const
  by_cases hd : d = sc
  · simpa only [hd, ite_true] using (measurable_const : Measurable (fun _ : Space3 => (0 : ℂ)))
  · simpa only [ite_eq_right hd] using hProj

/-- The incident tensor norm density is measurable for each one-particle input. -/
theorem incident_measurable {a : ℝ} (j : ℕ) (u : Lp ℂ 2 (dm 1)) :
    AEStronglyMeasurable (fun p : Space3 => ∑ d, ‖incident a j p (readOne u p) d‖ ^ 2)
      volume :=
  (Finset.measurable_fun_sum _ fun d _ =>
    (incident_coord_measurable a j u d).norm.pow_const 2).aestronglyMeasurable

private theorem mass_measurable {a : ℝ} (ha : 0 < a) (j : ℕ) : Measurable (mass a j) := by
  have hDensity : Measurable (fun z : Space3 × Space3 =>
      ∑ s, ‖raw a j z.1 z.2 (axialTensor 1 0) s‖ ^ 2) :=
    Finset.measurable_fun_sum _ fun s _ =>
      (raw_smooth ha j (axialTensor 1 0) s).continuous.measurable.norm.pow_const 2
  have hPower : Measurable (fun p : Space3 => power a j p (axialTensor 1 0)) :=
    (hDensity.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Space3))).measurable
  have hAxis : Measurable (fun p : Space3 => ‖p‖ • axis 0) :=
    (continuous_norm.smul continuous_const).measurable
  exact (hPower.comp hAxis).div_const 2

private theorem outgoing_coord_measurable {a : ℝ} (ha : 0 < a) (j : ℕ) (u : Lp ℂ 2 (dm 1))
    (s : Spins 2) : Measurable (fun z : Space3 × Space3 => outgoing a j u z.1 z.2 s) := by
  let v (p : Space3) := incident a j p (readOne u p)
  let l (z : Space3 × Space3) := z.1 - z.2
  have hl : Measurable l := measurable_fst.sub measurable_snd
  have hContract (q : Space3 × Space3 → Space3) (hq : Measurable q) :
      Measurable (fun z : Space3 × Space3 => contraction (v z.1) (q z)) := by
    have hCoord (i : Axis) : Measurable (fun z => (q z i : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (((PiLp.continuous_apply 2 _ i).measurable).comp hq)
    exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun m _ =>
      ((hCoord i).mul (hCoord m)).mul ((incident_coord_measurable a j u (tt i m)).comp measurable_fst)
  have hOverlap : Measurable (fun z : Space3 × Space3 => overlap z.2 (l z) s) :=
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun m _ =>
      ((measurable_screenCoordinate (tt i m) (s 0)).comp measurable_snd).mul
        ((measurable_screenCoordinate (tt i m) (s 1)).comp hl)
  have hBump := (bump_smooth a j).continuous.measurable
  have hBumps := Complex.continuous_ofReal.measurable.comp
    ((hBump.comp (measurable_snd : Measurable (Prod.snd : Space3 × Space3 → Space3))).mul
      (hBump.comp hl))
  have hMass := Complex.continuous_ofReal.measurable.comp
    ((Real.continuous_sqrt.measurable.comp (mass_measurable ha j)).comp
      (measurable_fst : Measurable (Prod.fst : Space3 × Space3 → Space3)))
  exact ((hBumps.mul ((hContract Prod.snd measurable_snd).add (hContract l hl))).mul hOverlap).div
    hMass

/-- Reading the normalized outgoing profile gives a measurable two-particle representative. -/
theorem readTwo_measurable {a : ℝ} (ha : 0 < a) (j : ℕ) (u : Lp ℂ 2 (dm 1)) :
    AEStronglyMeasurable (readTwo a j u) (dm 2) := by
  have hEval : Measurable (fun k : Shell 1 => k 0) := measurable_pi_apply (0 : Fin 1)
  have hFirst : Measurable (fun k : Shell 2 => k 0) := measurable_pi_apply (0 : Fin 2)
  have hTotal : Measurable (fun k : Shell 2 => k 0 + k 1) :=
    hEval.comp total_quasiMeasurePreserving.measurable
  have hChart : Measurable (fun z : Modes 2 => (z.1 0 + z.1 1, z.1 0)) :=
    (hTotal.prodMk hFirst).comp measurable_fst
  let spinSet (s : Spins 2) : Set (Modes 2) := Prod.snd ⁻¹' {s}
  let term (s : Spins 2) (z : Modes 2) := outgoing a j u (z.1 0 + z.1 1) (z.1 0) s
  have hEq (z : Modes 2) : readTwo a j u z = ∑ s, (spinSet s).indicator (term s) z := by
    rw [Finset.sum_eq_single_of_mem z.2 (Finset.mem_univ _)]
    · simp [spinSet, term, readTwo]
    · intro s _ hs
      simp [spinSet, Ne.symm hs]
  rw [funext hEq]
  exact (Finset.measurable_fun_sum _ fun s _ =>
    ((outgoing_coord_measurable ha j u s).comp hChart).indicator
      (measurable_snd (measurableSet_singleton s))).aestronglyMeasurable

end QG.Scalar.Integration.RegisteredTensor
