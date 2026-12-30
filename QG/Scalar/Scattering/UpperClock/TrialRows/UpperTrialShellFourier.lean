import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFourierDelta
import QG.Scalar.Scattering.Collision.Occupation.OccupationFibreIntegral

/-! The Fourier constraint in the original two Cartesian occupations. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

/-- The base is the total wave vector. The input measure is Lebesgue
in that vector and in each remaining leg. -/
def trialWaveVectorChart (n : ℕ) : Space3 × Shell n ≃ᵐ Shell (n+1) where
  toFun z := Fin.snoc z.2 (z.1 - ∑ i, z.2 i)
  invFun k := (∑ i, k i, fun j => k j.castSucc)
  left_inv z := by
    simp [Fin.sum_univ_castSucc, add_sub_cancel]
  right_inv k := by
    funext i
    refine Fin.lastCases ?_ (fun j => by simp) i
    simp [Fin.sum_univ_castSucc, add_sub_cancel_left]
  measurable_toFun := (measurable_shell_snoc n).comp
    (measurable_snd.prodMk (measurable_fst.sub
      (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd)))
  measurable_invFun := (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).prodMk
    (measurable_pi_iff.mpr fun j => measurable_pi_apply j.castSucc)

theorem trialWaveVectorChart_sum (n : ℕ) (q : Space3) (k : Shell n) :
    (∑ i, trialWaveVectorChart n (q,k) i) = q :=
  congrArg Prod.fst ((trialWaveVectorChart n).symm_apply_apply (q,k))

theorem trialWaveVectorChart_measurePreserving (n : ℕ) :
    MeasurePreserving (trialWaveVectorChart n)
      ((volume : Measure Space3).prod (volume : Measure (Shell n))) volume := by
  let T (z : Shell n × Space3) := (z.1,z.2 - ∑ i, z.1 i)
  have hT : MeasurePreserving T
      ((volume : Measure (Shell n)).prod (volume : Measure Space3))
      ((volume : Measure (Shell n)).prod (volume : Measure Space3)) := by
    refine (MeasurePreserving.id (volume : Measure (Shell n))).skew_product
      (g := fun (k : Shell n) (p : Space3) => p - ∑ i, k i) ?_ ?_
    · exact measurable_snd.sub (Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply i).comp measurable_fst)
    · exact Filter.Eventually.of_forall fun k => by
        simp only [sub_eq_add_neg]
        exact map_add_right_eq_self _ _
  exact (shell_snoc_volume_preserving n).comp (hT.comp measurePreserving_swap)

/-- The two Cartesian occupations with both totals ordered first. -/
def trialShellPairChart (m n : ℕ) :
    Space3 × (Space3 × (Shell m × Shell n)) ≃ᵐ Shell (m+1) × Shell (n+1) :=
  ((MeasurableEquiv.refl Space3).prodCongr
    (MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (Shell n))).trans
        MeasurableEquiv.prodAssoc))).trans
    (MeasurableEquiv.prodAssoc.symm.trans
      ((trialWaveVectorChart m).prodCongr (trialWaveVectorChart n)))

private theorem trialShellPairChart_apply (m n : ℕ)
    (z : Space3 × (Space3 × (Shell m × Shell n))) :
    trialShellPairChart m n z =
      (trialWaveVectorChart m (z.1,z.2.2.1), trialWaveVectorChart n (z.2.1,z.2.2.2)) := rfl

private theorem trialShellPairChart_measurePreserving (m n : ℕ) :
    MeasurePreserving (trialShellPairChart m n)
      ((volume : Measure Space3).prod ((volume : Measure Space3).prod
        ((volume : Measure (Shell m)).prod (volume : Measure (Shell n)))))
      ((volume : Measure (Shell (m+1))).prod (volume : Measure (Shell (n+1)))) := by
  let s : Measure Space3 := volume
  let μ : Measure (Shell m) := volume
  let ν : Measure (Shell n) := volume
  have : SFinite s := inferInstanceAs (SFinite (volume : Measure Space3))
  have : SFinite μ := inferInstanceAs (SFinite (volume : Measure (Shell m)))
  have : SFinite ν := inferInstanceAs (SFinite (volume : Measure (Shell n)))
  have hsw : MeasurePreserving (MeasurableEquiv.prodComm (α := Space3) (β := Shell m))
      (s.prod μ) (μ.prod s) := measurePreserving_swap
  have hmove := (MeasurePreserving.id s).prod
    ((measurePreserving_prodAssoc μ s ν).comp ((hsw.prod (MeasurePreserving.id ν)).comp
      ((measurePreserving_prodAssoc s μ ν).symm MeasurableEquiv.prodAssoc)))
  exact ((trialWaveVectorChart_measurePreserving m).prod
    (trialWaveVectorChart_measurePreserving n)).comp
      (((measurePreserving_prodAssoc s μ (s.prod ν)).symm MeasurableEquiv.prodAssoc).comp hmove)

/-- The physical Cartesian phase on both occupations produces one
common wave-vector total without a density or a scale in the chart. -/
theorem trialFourierAverage_shell (m n : ℕ) (F : Shell (m+1) × Shell (n+1) → ℂ)
    (hF : Integrable F ((volume : Measure (Shell (m+1))).prod (volume : Measure (Shell (n+1)))))
    (hPos : Integrable (fun b : Space3 => ∫ z : Shell (m+1) × Shell (n+1),
      cis ⟪b, (∑ i, z.1 i) - ∑ j, z.2 j⟫_ℝ * F z
        ∂(volume : Measure (Shell (m+1))).prod (volume : Measure (Shell (n+1)))))
    (hc : ContinuousAt (trialMomentumDifferenceDensity
      ((volume : Measure (Shell m)).prod (volume : Measure (Shell n)))
      (F ∘ trialShellPairChart m n)) 0) :
    (∫ b : Space3, ∫ z : Shell (m+1) × Shell (n+1),
      cis ⟪b, (∑ i, z.1 i) - ∑ j, z.2 j⟫_ℝ * F z
        ∂(volume : Measure (Shell (m+1))).prod (volume : Measure (Shell (n+1)))) =
      ((2 * Real.pi)^3 : ℝ) • ∫ z : Space3 × (Shell m × Shell n),
        F (trialWaveVectorChart m (z.1,z.2.1),trialWaveVectorChart n (z.1,z.2.2))
          ∂(volume : Measure Space3).prod
            ((volume : Measure (Shell m)).prod (volume : Measure (Shell n))) := by
  let ν := (volume : Measure (Shell m)).prod (volume : Measure (Shell n))
  let μ := (volume : Measure Space3).prod ((volume : Measure Space3).prod ν)
  let ρ := (volume : Measure (Shell (m+1))).prod (volume : Measure (Shell (n+1)))
  let e := trialShellPairChart m n
  have he := trialShellPairChart_measurePreserving m n
  have hphase (b : Space3) :
      (∫ z : Shell (m+1) × Shell (n+1),
        cis ⟪b, (∑ i, z.1 i) - ∑ j, z.2 j⟫_ℝ * F z ∂ρ) =
      ∫ z : Space3 × (Space3 × (Shell m × Shell n)), cis ⟪b,z.1-z.2.1⟫_ℝ * F (e z) ∂μ := by
    rw [← he.integral_comp e.measurableEmbedding]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      change cis ⟪b, (∑ i, (e z).1 i) - ∑ j, (e z).2 j⟫_ℝ * F (e z) = _
      simp only [e, trialShellPairChart_apply, trialWaveVectorChart_sum]
  have hPos' : Integrable (fun b : Space3 =>
      ∫ z : Space3 × (Space3 × (Shell m × Shell n)), cis ⟪b,z.1-z.2.1⟫_ℝ * F (e z) ∂μ) :=
    (funext hphase) ▸ hPos
  change (∫ b : Space3, ∫ z, cis ⟪b, (∑ i, z.1 i) - ∑ j, z.2 j⟫_ℝ * F z ∂ρ) = _
  simp_rw [hphase]
  exact trialFourierAverage_momentum_of_integrable ν (F ∘ e)
    (he.integrable_comp_of_integrable hF) hPos' hc

end QG.Scalar.Scattering
