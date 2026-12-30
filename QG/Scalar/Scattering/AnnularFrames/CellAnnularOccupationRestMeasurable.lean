import QG.Scalar.Scattering.AnnularFrames.CellAnnularOccupationRestRotation

/-! Measurability of the full physical occupation rotation orbits. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel QG.Scalar.Binding
open BindingSourceRotation (spinMix spinEntry spinWeight)

open private tripleMatrixRotation_axis from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleSpin
open private measurable_sectionLp from QG.Scalar.Scattering.Reserves.FourReserveHilbertColumns
open private measurable_inverseVelocityRotation from QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityCutAction
open private occupationFibreMeasure_finite from QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorMeasure

set_option maxHeartbeats 900000

private theorem measurable_occupationSpin (n : ℕ) :
    Measurable (fun z : VacancySO3 × FixedTotalSpin n =>
      (WithLp.toLp 2 (spinMix (tripleMatrixRotation z.1).val z.2.ofLp) : FixedTotalSpin n)) := by
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => ?_)
  change Measurable (fun z : VacancySO3 × FixedTotalSpin n =>
    spinMix (tripleMatrixRotation z.1).val z.2.ofLp i)
  unfold spinMix spinWeight
  apply Finset.measurable_sum
  intro j _
  apply Measurable.mul _ ((PiLp.continuous_apply 2 (fun _ : Spins (2+n) => ℂ) j).measurable.comp
    measurable_snd)
  apply Finset.measurable_prod
  intro l _
  rcases i l with ⟨a, b⟩ | _ <;> rcases j l with ⟨r, s⟩ | _ <;>
    simp only [spinEntry, tripleMatrixRotation_axis]
  · have h (a r : Fin 3) : Measurable (fun z : VacancySO3 × FixedTotalSpin n =>
        (z.1.val a r : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply r).comp
        ((measurable_pi_apply a).comp (measurable_subtype_coe.comp measurable_fst)))
    exact (h a r).mul (h b s)
  all_goals exact measurable_const

instance restOccupationMeasurable (n : ℕ) : MeasurableSpace (RestOccupation n) := borel _
instance restOccupationBorel (n : ℕ) : BorelSpace (RestOccupation n) := ⟨rfl⟩

theorem measurable_restOccupationRotation (n : ℕ) (f : RestOccupation n) :
    Measurable (fun g : VacancySO3 => restOccupationRotation n g f) := by
  classical
  let μ := occupationRestMeasure n
  let : MeasurableSpace (FixedTotalOccupationAmbient n (1, 0)) := borel _
  let : BorelSpace (FixedTotalOccupationAmbient n (1, 0)) := ⟨rfl⟩
  let : IsFiniteMeasure μ := occupationFibreMeasure_finite n (1, 0)
  let F (z : VacancySO3 × Shell (2+n)) : FixedTotalSpin n :=
    WithLp.toLp 2 (spinMix (tripleMatrixRotation z.1).val
      (f.val ((tripleMatrixRotation z.1⁻¹).val ∘ z.2)).ofLp)
  have hp : Measurable (fun z : VacancySO3 × Shell (2+n) => (tripleMatrixRotation z.1⁻¹).val ∘ z.2) := by
    apply Measurable.of_eval
    intro i
    let C (z : VacancySO3 × Shell (2+n)) : VacancySO3 × Space3 := (z.1, z.2 i)
    have hm : Measurable (fun z : VacancySO3 × Shell (2+n) => z.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hC : Measurable C := measurable_fst.prodMk hm
    change Measurable ((fun z : VacancySO3 × Space3 => (tripleMatrixRotation z.1⁻¹).val z.2) ∘ C)
    exact measurable_inverseVelocityRotation.comp hC
  let A (z : VacancySO3 × Shell (2+n)) : VacancySO3 × FixedTotalSpin n :=
    (z.1, f.val ((tripleMatrixRotation z.1⁻¹).val ∘ z.2))
  have hA : Measurable A :=
    measurable_fst.prodMk ((Lp.stronglyMeasurable f.val).measurable.comp hp)
  have hF : Measurable F := by
    change Measurable ((fun z : VacancySO3 × FixedTotalSpin n =>
      (WithLp.toLp 2 (spinMix (tripleMatrixRotation z.1).val z.2.ofLp) : FixedTotalSpin n)) ∘ A)
    exact (measurable_occupationSpin n).comp hA
  have he : Topology.IsClosedEmbedding (Subtype.val : RestOccupation n →
      FixedTotalOccupationAmbient n (1, 0)) :=
    Topology.IsClosedEmbedding.subtypeVal (isClosed_fixedTotalOccupation n (1, 0) unitOccupationTotal_future)
  apply he.measurableEmbedding.measurable_comp_iff.mp
  let w (g : VacancySO3) : Lp (FixedTotalSpin n) 2 μ :=
    (restOccupationRotation n g f).val
  change @Measurable VacancySO3 (Lp (FixedTotalSpin n) 2 μ) _ (borel _) w
  let v (g : VacancySO3) : Lp (FixedTotalSpin n) 2 μ :=
    if hm : MemLp (fun q => F (g, q)) 2 μ then hm.toLp _ else 0
  have hs : w = v := by
    funext g
    have hae : ⇑(w g) =ᵐ[μ] fun q => F (g, q) := ae_restOccupationRotation n g f
    have hmem : MemLp (fun q => F (g, q)) 2 μ := (Lp.memLp (w g)).ae_eq hae
    change w g = (if hm : MemLp (fun q => F (g, q)) 2 μ then hm.toLp _ else 0)
    rw [dite_eq_left hmem]
    exact Lp.ext (hae.trans hmem.coeFn_toLp.symm)
  rw [hs]
  exact measurable_sectionLp (ν := μ) hF

end QG.Scalar.Scattering.AnnularFrame
