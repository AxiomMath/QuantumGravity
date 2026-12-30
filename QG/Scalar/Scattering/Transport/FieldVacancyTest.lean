import QG.Scalar.Scattering.Transport.FieldAffineWeight
import QG.Scalar.Scattering.Transport.FieldVacancyMomentum
import QG.Scalar.Scattering.Transport.FieldCutBose
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFrameBankInsert

/-! Scalar cut tests for the physical vacancy sides and their reflected mates. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel

namespace QG.Scalar.Scattering

open QG.Scalar.Binding

open private vacancyFrameSide_properties from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameFock
open private vacancyMomentumFrameReflection_preserving from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameEnergyLift
open private BindingFrameBankInsert.family BindingFrameBankInsert.Plan.window_measurable
  BindingFrameBankInsert.Plan.window_upper BindingFrameBankInsert.Plan.reflected_eq
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFrameBankInsert

set_option autoImplicit false

variable {c : Constants} {g k : ℕ}

/-- A bounded sequence of momentum-frame coefficients on either side of a
vacancy frame has a scalar cut test at every occupation and spin. -/
theorem FieldCutTest.of_vacancyFrame {m : ℕ} (F : VacancyFrameFamily m) (hm : 3 ≤ m + 2)
    (label : ℕ) (x : Realized c) {I : Set ℝ} (hI : MeasurableSet I)
    {b : ℝ} (hb : ∀ d ∈ I, d ≤ b) {S : Set (Shell (m + 2))}
    (hside : S = (F.toVacancyOrbitFamily.insertSupport label).side ∨
      S = (F.toVacancyOrbitFamily.insertSupport label).mate)
    {U : Set ℝ} {R : ℝ} (hU : MeasurableSet U) (hBound : Bornology.IsBounded U)
    (hPos : 0 < volume U) (hRegion : U ×ˢ Metric.ball (0 : Space3) R ⊆ vacancyRegion I)
    (f : ℕ → VacancyMomentumFrameL2 R) (hf : ∃ C : ℝ, ∀ j, ‖f j‖ ≤ C) (s : Spins k) :
    FieldCutTest c g (fun j q => x.F.wave k
      (F.frameFockInsert label x hI hb hside (vacancyFrameEnergyLift hU hBound hPos hRegion (f j))) q s) := by
  let E := vacancyFrameEnergyLift hU hBound hPos hRegion
  let v (j : ℕ) := F.frameFockInsert label x hI hb hside (E (f j))
  change FieldCutTest c g (fun j q => x.F.wave k (v j) q s)
  by_cases hk : k = m + 2
  · subst k
    let w (j : ℕ) (q : Shell (m + 2)) :=
      vacancyScalarSector (vacancyFrameWave c I S (vacancyFrameEnergyWave U R (f j))) q s
    have hPhys : ∃ C : ℝ, ∀ j, ‖v j‖ ≤ C := by
      obtain ⟨C, hC⟩ := hf
      exact ⟨C, fun j => by simpa only [v, LinearIsometry.norm_map, E] using hC j⟩
    have hS := (vacancyFrameSide_properties F label hside).1
    have hAC := F.frameJoint_mutualAC label c hI hside
    have hw (j : ℕ) : (fun q => x.F.wave (m + 2) (v j) q s) =ᵐ[volume] w j := by
      have hRep := vacancyFrameWave_congr_ae c hI hS hAC.1
        (vacancyFrameEnergyLift_ae hU hBound hPos hRegion (f j))
      filter_upwards [F.frameFockInsert_wave label x hI hb hside (E (f j)), hRep] with q hq hrep
      change vacancyFrameWave c I S (E (f j)) q = _ at hrep
      rw [hq]
      simp only [w, vacancyScalarSector, hrep]
    let Q (z : Shell (m + 2) × ℝ) := fieldCentredDilation Finset.univ z.1 z.2
    let Ω : Set (Shell (m + 2) × ℝ) := univ ×ˢ Ioo (1 : ℝ) 2
    have hQ : Measurable Q := fieldCentredDilation_measurable Finset.univ
    have hΩ : MeasurableSet Ω := MeasurableSet.univ.prod measurableSet_Ioo
    have hRadial : FieldRadialChart Q Ω Finset.univ := by
      apply FieldRadialChart.of_ratio (fun _ _ hr => zero_lt_one.trans hr.2.1)
      intro y r r₀ _ hr₀
      exact (fieldCentredDilation_ratio Finset.univ y (zero_lt_one.trans hr₀.2.1).ne' r).symm
    have hCharts := fieldCentredDilation_joint_ac (Finset.univ : Finset (Fin (m + 2)))
    have hB : 3 ≤ (Finset.univ : Finset (Fin (m + 2))).card := by simpa using hm
    suffices htest : FieldCutTest c g w from htest.congr fun j => (hw j).symm
    refine FieldCutTest.of_chart volume Q hQ Ω hΩ c Finset.univ hB hRadial univ
      MeasurableSet.univ (by simpa only [Measure.restrict_univ] using hCharts.1)
      (by simpa only [Measure.restrict_univ] using hCharts.2) w
      (fun j => (memLp_congr_ae (hw j)).mp ((x.F.valid _ (v j)).1 s)) ?_ ?_ ?_
    · obtain ⟨C, hC⟩ := fieldCut_bound hPhys s
      refine ⟨C, fun j => ?_⟩
      have he := integral_congr_ae ((hw j).mono fun q hq => congrArg (fun z : ℂ => ‖z‖ ^ 2) hq)
      exact he.symm.trans_le (hC j)
    · exact fun _ => .of_forall fun _ h => (h trivial).elim
    · refine .of_forall fun y => ?_
      let p (r : ℝ) := vacancyScalarSector
        (vacancyFrameWave c I S (vacancyFrameEnergyWave U R (fun _ => 1))) (Q (y,r)) s
      let V := Submodule.span ℂ ({p} : Set (ℝ → ℂ))
      refine ⟨V, inferInstanceAs (FiniteDimensional ℂ (Submodule.span ℂ ({p} : Set (ℝ → ℂ)))),
        fun j => ?_⟩
      let z := vacancyFrameCoordinates c y
      let a := f j (z.1.2, z.2)
      refine ⟨a • p, V.smul_mem a (Submodule.mem_span_singleton_self p), .of_forall ?_⟩
      intro r hr
      change a * p r = w j (Q (y,r))
      by_cases hs : s = vacancyScalarSpin (m + 2)
      · simp only [p, w, vacancyScalarSector, ite_eq_left hs]
        exact (mul_comm _ _).trans
          (vacancyFrameEnergyWave_dilation_factor c I U S R (f j) y
            (zero_lt_one.trans hr.2.1)).symm
      · simp only [p, w, vacancyScalarSector, ite_eq_right hs, mul_zero]
  · refine FieldCutTest.zero.congr fun j => ?_
    filter_upwards [F.frameFockInsert_other label x hI hb hside (E (f j)) k hk] with q hq
    exact (congrFun hq s).symm

private theorem vacancyBank_occupation (p : Bool) : 3 ≤ (if p then 4 else 3) + 2 := by
  cases p <;> decide

/-- Every individual physical side of a binding frame bank satisfies the cut test. -/
theorem FieldCutTest.of_vacancySide {ι : Type*} (P : BindingFrameBankInsert.Plan ι)
    (x : Realized c) (i : ι) (f : ℕ → VacancyMomentumFrameL2 P.radius)
    (hf : ∃ C : ℝ, ∀ j, ‖f j‖ ≤ C) (s : Spins k) :
    FieldCutTest c g (fun j q => x.F.wave k (P.side x i (f j)) q s) :=
  FieldCutTest.of_vacancyFrame (BindingFrameBankInsert.family P.even)
    (vacancyBank_occupation P.even) (P.label i) x (BindingFrameBankInsert.Plan.window_measurable P)
    (BindingFrameBankInsert.Plan.window_upper P) (Or.inl rfl) P.measured P.bounded P.positive
    P.recoil f hf s

private theorem vacancyMomentumFrameMate_norm {R : ℝ} (f : VacancyMomentumFrameL2 R) :
    ‖vacancyMomentumFrameCoefficientMate f‖ = ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (vacancyMomentumFrameCoefficientMate_ae f), eLpNorm_star,
    eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f)
      (vacancyMomentumFrameReflection_preserving R).symm]
  rfl

/-- Every individual reflected side of a binding frame bank satisfies the cut test. -/
theorem FieldCutTest.of_vacancyReflected {ι : Type*} (P : BindingFrameBankInsert.Plan ι)
    (x : Realized c) (i : ι) (f : ℕ → VacancyMomentumFrameL2 P.radius)
    (hf : ∃ C : ℝ, ∀ j, ‖f j‖ ≤ C) (s : Spins k) :
    FieldCutTest c g (fun j q => x.F.wave k (P.reflected x i (f j)) q s) := by
  let f' (j : ℕ) := vacancyMomentumFrameCoefficientMate (f j)
  have hf' : ∃ C : ℝ, ∀ j, ‖f' j‖ ≤ C := by
    obtain ⟨C, hC⟩ := hf
    exact ⟨C, fun j => by simpa only [f', vacancyMomentumFrameMate_norm] using hC j⟩
  have hEq (j : ℕ) : P.reflected x i (f j) =
      (BindingFrameBankInsert.family P.even).frameFockInsert (P.label i) x
        (BindingFrameBankInsert.Plan.window_measurable P)
        (BindingFrameBankInsert.Plan.window_upper P) (Or.inr rfl)
        (vacancyFrameEnergyLift P.measured P.bounded P.positive P.recoil (f' j)) := by
    rw [BindingFrameBankInsert.Plan.reflected_eq]
    rw [vacancyFrameEnergyLift_mate (BindingFrameBankInsert.Plan.window_measurable P)
      P.measured P.bounded P.positive P.recoil]
    rfl
  exact (FieldCutTest.of_vacancyFrame (BindingFrameBankInsert.family P.even)
    (vacancyBank_occupation P.even) (P.label i) x (BindingFrameBankInsert.Plan.window_measurable P)
    (BindingFrameBankInsert.Plan.window_upper P) (Or.inr rfl) P.measured P.bounded P.positive
    P.recoil f' hf' s).congr fun j => .of_forall fun q => by rw [hEq j]

end QG.Scalar.Scattering
