import QG.Scalar.Scattering.Transport.FieldAffineWeight
import QG.Scalar.Scattering.Transport.FieldVacancyMomentum
import QG.Scalar.Scattering.Transport.FieldCutSequence
import QG.Scalar.BlackHoles.Microscopic.Emission.RadialInsertionDensity

/-! Scalar cut tests for fixed radial emission profiles on the physical vacancies. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BindingRanges

namespace QG.Scalar.Scattering

open private fieldCentredDilation_shape from QG.Scalar.Scattering.Transport.FieldVacancyMomentum

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {J : Set ℝ} {v : ℕ → x.H.E}

private theorem fieldEmission_halfDensity_pos {n : ℕ} (A : Patch (n + 1))
    {k : Shell (n + 1)} (hk : shape k ∈ A.shapes)
    (ht : ‖Body.momentum c k‖ < Body.energy c k / 10)
    (hl : scalarLegs c k (fun _ => sc)) : 0 < EmissionProfile.halfDensity c k := by
  have hShape : (165/1000 : ℝ) < ‖shape k (0 : Fin (n + 1))‖ := by
    rcases hk with hy | ⟨y, hy, hEq⟩
    · exact (A.geometry _ hy).2.2.1 _
    · rw [← hEq]
      simpa only [Pi.neg_apply, norm_neg] using (A.geometry y hy).2.2.1 0
  have hSize : 0 < ∑ i, ‖centred k i‖ := by
    by_contra! h
    have hZero := le_antisymm h (Finset.sum_nonneg fun i _ => norm_nonneg (centred k i))
    norm_num [BindingRanges.shape, hZero] at hShape
  have hTime : ‖Body.momentum c k‖ < Body.energy c k := by
    have hNorm := norm_nonneg (Body.momentum c k)
    linarith
  have hLeg i : k i ≠ 0 := by
    intro hi
    have hRatio := (hl i).2.1
    norm_num [hi, frequency] at hRatio
  exact QG.Scalar.Microscopic.RadialInsertion.halfDensity_pos c k hSize ⟨hTime, hLeg⟩

private theorem fieldEmission_profile_test {n g : ℕ} (hn : 3 ≤ n + 1)
    (A : Patch (n + 1)) (P : EmissionProfile.Profile (n + 1) J)
    (hb : ∃ C : ℝ, ∀ j, ‖v j‖ ≤ C) (hV : ∀ j, A.wave x J (v j))
    (hP : ∀ j, P.reads x (v j)) (s : Spins (n + 1)) :
    FieldCutTest c g (fun j q => x.F.wave (n + 1) (v j) q s) := by
  by_cases hs : s = fun _ => sc
  · subst s
    let w (j : ℕ) (k : Shell (n + 1)) := x.F.wave (n + 1) (v j) k (fun _ => sc)
    change FieldCutTest c g w
    choose a ha using hP
    let p (k : Shell (n + 1)) :=
      (EmissionProfile.halfDensity c k : ℂ)⁻¹ *
        P.radial (P.piece (shape k)) (Body.momentum c k) (Body.energy c k)
    have hWave (j : ℕ) : ∀ᵐ k ∂volume, p k * a j (Body.momentum c k) (shape k) = w j k := by
      filter_upwards [(ha j).2, hV j] with k hk hSupport
      change (EmissionProfile.halfDensity c k : ℂ) * w j k =
        P.radial (P.piece (shape k)) (Body.momentum c k) (Body.energy c k) *
          a j (Body.momentum c k) (shape k) at hk
      dsimp only [p]
      rw [mul_assoc, ← hk, ← mul_assoc]
      by_cases hz : w j k = 0
      · simp only [hz, mul_zero]
      · obtain ⟨_, ht, hy, hl⟩ := hSupport _ hz
        have hHalf := (fieldEmission_halfDensity_pos A hy ht hl).ne'
        rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hHalf), one_mul]
    let Q (z : Shell (n + 1) × ℝ) := fieldCentredDilation Finset.univ z.1 z.2
    let Ω : Set (Shell (n + 1) × ℝ) := univ ×ˢ Ioo (1 : ℝ) 2
    have hQ : Measurable Q := fieldCentredDilation_measurable Finset.univ
    have hΩ : MeasurableSet Ω := MeasurableSet.univ.prod measurableSet_Ioo
    have hRadial : FieldRadialChart Q Ω Finset.univ := by
      apply FieldRadialChart.of_ratio (fun _ _ hr => zero_lt_one.trans hr.2.1)
      intro y r r₀ _ hr₀
      exact (fieldCentredDilation_ratio Finset.univ y (zero_lt_one.trans hr₀.2.1).ne' r).symm
    have hChart := fieldCentredDilation_joint_ac (Finset.univ : Finset (Fin (n + 1)))
    have hB : 3 ≤ (Finset.univ : Finset (Fin (n + 1))).card := by simpa using hn
    have hQmp : Measure.QuasiMeasurePreserving Q
        (((volume : Measure (Shell (n + 1))).prod volume).restrict Ω) volume :=
      ⟨hQ, hChart.1⟩
    refine FieldCutTest.of_chart volume Q hQ Ω hΩ c Finset.univ hB hRadial univ
      MeasurableSet.univ (by simpa only [Measure.restrict_univ] using hChart.1)
      (by simpa only [Measure.restrict_univ] using hChart.2) w
      (fun j => (x.F.valid _ (v j)).1 _) (fieldCut_bound hb _) ?_ ?_
    · exact fun _ => .of_forall fun _ h => (h trivial).elim
    · have hSections : ∀ᵐ y : Shell (n + 1) ∂volume, ∀ j, ∀ᵐ r : ℝ ∂volume,
          (y,r) ∈ Ω → p (Q (y,r)) * a j (Body.momentum c (Q (y,r))) (shape (Q (y,r))) =
            w j (Q (y,r)) :=
        ae_all_iff.mpr fun j =>
          Measure.ae_ae_of_ae_prod ((ae_restrict_iff' hΩ).mp (hQmp.ae (hWave j)))
      filter_upwards [hSections] with y hy
      let b (r : ℝ) := p (Q (y,r))
      let L := Submodule.span ℂ ({b} : Set (ℝ → ℂ))
      refine ⟨L, inferInstanceAs (FiniteDimensional ℂ
        (Submodule.span ℂ ({b} : Set (ℝ → ℂ)))), fun j => ?_⟩
      let α := a j (Body.momentum c y) (shape y)
      refine ⟨α • b, L.smul_mem α (Submodule.mem_span_singleton_self b), ?_⟩
      filter_upwards [hy j] with r hr hDomain
      have hShape : shape (Q (y,r)) = shape y :=
        fieldCentredDilation_shape y (zero_lt_one.trans hDomain.2.1)
      have hMom : Body.momentum c (Q (y,r)) = Body.momentum c y :=
        congrArg (fun t : Space3 => c.length • t) (fieldCentredDilation_sum Finset.univ y r)
      change a j (Body.momentum c y) (shape y) * p (Q (y,r)) = w j (Q (y,r))
      rw [← hShape, ← hMom, mul_comm]
      exact hr hDomain
  · refine FieldCutTest.zero.congr fun j => ?_
    filter_upwards [hV j] with k hk
    change 0 = x.F.wave (n + 1) (v j) k s
    exact (not_ne_iff.mp (fun h => hs (funext fun i => ((hk s h).2.2.2 i).1))).symm

/-- At each occupation and spin, the bounded physical state sequence with fixed
emission profiles satisfies the scalar cut test. -/
theorem FieldCutSequence.of_emissionProfile (V : Vacancy x J) (P : EmissionProfile.Pair J)
    (hb : ∃ C : ℝ, ∀ j, ‖v j‖ ≤ C) (hV : ∀ j, V.reads (v j))
    (hP : ∀ j, P.reads x (v j)) : FieldCutSequence x v := by
  intro g k s
  by_cases h5 : k = 5
  · subst k
    exact fieldEmission_profile_test (n := 4) (by decide) V.five P.five hb
      (fun j => (hV j).2.1) (fun j => (hP j).1) s
  by_cases h6 : k = 6
  · subst k
    exact fieldEmission_profile_test (n := 5) (by decide) V.six P.six hb
      (fun j => (hV j).2.2) (fun j => (hP j).2) s
  refine FieldCutTest.zero.congr fun j => ?_
  filter_upwards [(hV j).1 k h5 h6] with q hq
  exact (congrFun hq s).symm

end QG.Scalar.Scattering
