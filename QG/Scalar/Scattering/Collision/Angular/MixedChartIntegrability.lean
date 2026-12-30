import QG.Scalar.Scattering.Collision.Angular.MixedChartCoefficient

/-! Absolute integrability for the measured mixed pair generator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

private theorem mixedPairKernel_measurable (c : Constants) (A : CollisionData)
    (full : Bool) (i j : Spins 2) :
    Measurable (fun z : Shell 2 × Shell 2 => mixedPairKernel A c full z.1 z.2 i j) := by
  by_cases h : mixedPair i ∧ mixedPair j
  · simpa only [mixedPairKernel, ite_eq_left h] using measurable_pairKernel A c full i j
  · simp [mixedPairKernel, h]

private theorem mixedPairKernel_schur (c : Constants) (A : CollisionData)
    (full : Bool) (D : ℝ) : PairFibreSchurBound (mixedPairKernel A c full) D := by
  intro i j
  obtain ⟨C, hC, hK⟩ := pairFibreSchurBound_of_energy_normalized
    (pairFibreSchurBound_energyNormalized A c full D) i j
  refine ⟨C, hC, ?_⟩
  intro P hP hD a
  by_cases h : mixedPair i ∧ mixedPair j
  · simpa only [mixedPairKernel, ite_eq_left h] using hK P hP hD a
  · simp [mixedPairKernel, h]

private theorem invariant_cartesian_pair (c : Constants) (u : Sector 2)
    {k : Shell 2} (hk : massShell k) : invariant c (cartesian c u) k = u k := by
  have hj : 0 < jac c k := by
    unfold jac
    exact Finset.prod_pos fun j _ => Real.sqrt_pos.mpr
      (div_pos (mul_pos (by positivity) (norm_pos_iff.mpr (hk.1 j))) (pow_pos c.quantum _))
  funext i
  simp only [invariant, cartesian, smul_inv_smul₀ c.quantum.ne']
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hj.ne')

/-- The two ordered mixed labels have an absolutely integrable conserving
pairing when the incoming label is cut in lab energy. The second label
only needs the Cartesian L² hypothesis. -/
theorem integrable_mixedPair_contraction (p : Packets x) (A : CollisionData) (full : Bool)
    {D : ℝ} {u v : Sector 2} (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (hD : ∀ k, D < (total k).1 → u k = 0) :
    Integrable (contraction (mixedPairKernel A c full) u v) (p.measure 2 2) := by
  let K := mixedPairKernel A c full
  let μ := p.measure 2 2
  let o : Shell 0 := Fin.elim0
  have hμ := p.coarea 2 2 (by decide) (by decide)
  have : SigmaFinite μ := conservation_sigmaFinite hμ
  let : IsFiniteMeasure (volume : Measure (Shell 0)) := by
    rw [Measure.volume_pi_eq_dirac o]
    infer_instance
  have hm := mixedPairKernel_measurable c A full
  have hd := pairWeightedMarginals_of_fibreSchur p K hm (mixedPairKernel_schur c A full D)
  have hzero : ∀ᵐ z : Shell 0 × (Shell 2 × Shell 2) ∂(volume : Measure (Shell 0)).prod μ,
      (D < (total z.2.1).1 ∨ D < (total z.2.2).1) →
        cartesian c u (c.hbar⁻¹ • z.2.1) = 0 ∨ cartesian c v (c.hbar⁻¹ • z.2.2) = 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hμ.1] with z hz hE
    have hE' : D < (total z.2.1).1 := hE.elim id (fun h => hz.2.2.symm ▸ h)
    left
    funext i
    simp only [cartesian, smul_inv_smul₀ c.quantum.ne', hD _ hE', Pi.zero_apply, zero_div]
  have hi := integrable_cartesian_contraction_of_weightedMarginals p (by decide : 2 ≤ 2)
    (by decide : 2 ≤ 2) K hm hd (fun _ => cartesian c u) (fun _ => cartesian c v)
    (fun i => (hu.1 i).comp_snd _) (fun i => (hv.1 i).comp_snd _) hzero
  have he := hi.prod_right_ae
  rw [Measure.volume_pi_eq_dirac o, MeasureTheory.ae_dirac_eq] at he
  have hInv : Integrable (contraction K (invariant c (cartesian c u))
      (invariant c (cartesian c v))) μ := by simpa only [Filter.eventually_pure] using he
  refine hInv.congr ?_
  filter_upwards [hμ.1] with z hz
  simp only [K, contraction, invariant_cartesian_pair c u hz.1, invariant_cartesian_pair c v hz.2.1]

end QG.Scalar.Scattering
