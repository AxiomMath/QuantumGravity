import QG.Scalar.Measurements.Laboratory.SourceGuards
import QG.Scalar.Scattering.Transport.FieldPrincipalProfiles
import QG.Scalar.Scattering.Products.PoleSingleTest

/-! The finite momentum fibres of the laboratory projection supply the
field cut test for its original input columns. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Scattering
open private fock_charge_bounded_wave from QG.Scalar.Scattering.Products.PoleSingleTest

set_option autoImplicit false

/-- All bounded input sequences give the field cut tests after the labelled
projection. The momentum coefficients are constant along each centred dilation. -/
theorem projection_escape {c : Constants} {x : Realized c} {j : ℕ}
    {D : Labels x j} {P : Op x.H} (h : projection D P) : FieldCutAction x P := by
  intro v hv g k s
  by_cases hk : 3 ≤ k
  · obtain ⟨m, w, hSpan⟩ := h.2.2.2.1
    let S : Set x.H.E := {u | ∃ i : Fin m, ∃ f : Space3 → ℂ, IsBoundedBorel f ∧
      u = x.F.charge.bounded (fun p => f p.2) (w i)}
    let B : Finset (Fin k) := Finset.univ
    let branch (z : Shell k) (i : Fin m) (r : ℝ) :=
      x.F.wave k (w i) (fieldCentredDilation B z r) s
    let L (z : Shell k) := Submodule.span ℂ (Set.range (branch z))
    refine FieldCutTest.of_profiles x s (S := S) (fun _ : Unit => univ) (fun _ => B)
      (fun _ => L) (fun _ => MeasurableSet.univ) (fun _ => ?_)
      (fun _ _ => FiniteDimensional.span_of_finite ℂ (Set.finite_range _))
      (fun _ _ => ae_of_all _ fun _ _ => ⟨(), mem_univ _⟩) ?_
      (fun l => P (v l)) (fieldCut_bound_op P hv) (fun l => hSpan (v l))
    · simpa only [B, Finset.card_univ, Fintype.card_fin] using hk
    · rintro _ u ⟨i, f, hf, rfl⟩
      let Q (z : Shell k × ℝ) := fieldCentredDilation B z.1 z.2
      let Ω : Set (Shell k × ℝ) := univ ×ˢ Ioo (1 : ℝ) 2
      have hΩ : MeasurableSet Ω := MeasurableSet.univ.prod measurableSet_Ioo
      have hQ : Measure.QuasiMeasurePreserving Q
          (((volume : Measure (Shell k)).prod volume).restrict Ω) volume :=
        ⟨fieldCentredDilation_measurable B, (fieldCentredDilation_joint_ac B).1⟩
      have hf' : IsBoundedBorel (fun p : Four => f p.2) := Boson.bb_comp hf measurable_snd
      have hWave := fock_charge_bounded_wave x.F hf' (w i) k
      have hSection := Measure.ae_ae_of_ae_prod ((ae_restrict_iff' hΩ).mp (hQ.ae hWave))
      filter_upwards [hSection] with z hz
      let α := f (freeTotal c.hbar z).2
      refine ⟨α • branch z i, (L z).smul_mem α (Submodule.subset_span (mem_range_self i)), ?_⟩
      filter_upwards [hz] with r hr hInterval _
      have hMom : (freeTotal c.hbar (Q (z, r))).2 = (freeTotal c.hbar z).2 := by
        simp only [Q, Boson.freeTotal_space, ← Finset.smul_sum, B, fieldCentredDilation_sum]
      have hLabel := congrFun (hr (show (z, r) ∈ Ω from ⟨mem_univ _, hInterval⟩)) s
      change x.F.wave k (x.F.charge.bounded (fun p => f p.2) (w i)) (Q (z, r)) s =
        f (freeTotal c.hbar (Q (z, r))).2 • branch z i r at hLabel
      rw [hMom] at hLabel
      exact hLabel.symm
  · refine FieldCutTest.zero.congr fun l => ?_
    filter_upwards [projection_supported h (v l) k] with q hq
    change 0 = x.F.wave k (P (v l)) q s
    symm
    by_contra hNonzero
    exact hk ((by decide : 3 ≤ 40).trans (multiplier_count_ge_forty (hq s hNonzero)))

end QG.Scalar.Measurements.Laboratory
