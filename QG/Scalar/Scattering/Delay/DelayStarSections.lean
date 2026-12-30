import QG.Scalar.Scattering.Delay.DelayStarMask
import QG.Canonical.RadialPulse
import QG.Scalar.Scattering.Delay.DelayCircleGenerator

/-! Absolute section integrability for the exact mask outside the active-star anticommutator. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialDelay Canonical.LogMass

variable {c : Constants} {x : Realized c}

open private activeCartesianSet activeCartesianSet_measurable from QG.Scalar.Scattering.Delay.DelayStarMask
open private SpectatorRest RestBase spectatorRestVolume restBaseVolume restAssoc restAssoc_preserving
  occupationCoordinates_cartesian_quasi measurable_radialReconstruct_with_parameter
  lintegral_cartesian_spectator_norm lintegral_full_sector_norm_lt_top memLp_two_of_lintegral_sq
  from QG.Scalar.Scattering.Radial.RadialSpectator

private def maskedSpectator (W : Windows) (n : ℕ) (v : x.H.E) (a : Spins n)
    (k : Shell n) : Sector 2 :=
  restrictPair c W (2+n) (spectator x v k a)

set_option maxHeartbeats 1200000 in
private theorem aemeasurable_maskedSpectator_star (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (v : x.H.E) (a : Spins n) (i : Spins 2) :
    AEMeasurable (fun z : Shell n × Shell 2 =>
      transform ϑ none (maskedSpectator W n v a z.1) (c.hbar • z.2) i)
      ((volume : Measure (Shell n)).prod volume) := by
  let T := radialWidthOperator ϑ none
  let U := delayMaskedSpectatorRestWave ϑ W n v a
  let h (j : Spins 2) := delayMaskedSpectatorRestWave_memLp ϑ W n v a j
  let μ : Measure (Shell n × RestBase 0) := (volume : Measure (Shell n)).prod (restBaseVolume 0)
  let L (j : Spins 2) : Lp ℂ 2 (spectatorRestVolume 0 n) :=
    radialProductOperator μ T ((h j).toLp fun z => U z j)
  let p (z : Shell n × Shell 2) : Shell 2 := c.hbar • z.2
  let q (z : Shell n × Shell 2) : SpectatorRest 0 n :=
    (restAssoc 0 n).symm (z.1, occupationLogMassCoordinates ϑ (n := 0) (p z))
  have hq : QuasiMeasurePreserving q ((volume : Measure (Shell n)).prod volume)
      (spectatorRestVolume 0 n) :=
    ((restAssoc_preserving 0 n).symm (restAssoc 0 n)).quasiMeasurePreserving.comp
      (QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id _)
        (occupationCoordinates_cartesian_quasi c ϑ 0))
  have hp : Measurable p := (measurable_const_smul _).comp measurable_snd
  have hPV : ∀ᵐ w ∂spectatorRestVolume 0 n, ∀ j : Spins 2,
      Tendsto (fun ε => productExcision ϑ none (fun z => U z j) ε w)
        (𝓝[>] 0) (𝓝 (L j w)) := by
    rw [ae_all_iff]
    intro j
    exact (ae_productExcision ϑ (show WidthValid none from trivial) (h j)).mono fun _ hw => hw.2
  refine ⟨fun z => radialReconstruct (p z) (fun j => L j (q z)) i,
    measurable_radialReconstruct_with_parameter (m := 0) hp
      (fun j => (Lp.stronglyMeasurable (L j)).measurable.comp hq.measurable) i, ?_⟩
  filter_upwards [hq.ae hPV, quasiMeasurePreserving_snd.ae
    ((quasiMeasurePreserving_smul (volume : Measure (Shell 2)) c.quantum.ne').ae
      (ae_shell_massShell c (n := 2) (by decide)))] with z hz hms
  have he := transform_eq_radialReconstruct ϑ none (p := p z) ⟨by decide, hms⟩
    (maskedSpectator W n v a z.1) (fun j => L j (q z)) hz
  exact congrFun he.1 i

private theorem aemeasurable_maskedSpectator_star_cartesian (ϑ : Cutoff) (W : Windows)
    (n : ℕ) (v : x.H.E) (a : Spins n) (i : Spins 2) :
    AEMeasurable (fun z : Shell n × Shell 2 =>
      cartesian c (transform ϑ none (maskedSpectator W n v a z.1)) z.2 i)
      ((volume : Measure (Shell n)).prod volume) := by
  have hj : Measurable (fun z : Shell n × Shell 2 => (jac c (c.hbar • z.2) : ℂ)) := by
    unfold jac
    fun_prop
  exact (aemeasurable_maskedSpectator_star ϑ W n v a i).div hj.aemeasurable

private theorem maskedSpectator_cartesian_norm_le (W : Windows) (n : ℕ)
    (v : x.H.E) (a : Spins n) (k : Shell n) (p : Shell 2) (i : Spins 2) :
    ‖cartesian c (maskedSpectator W n v a k) p i‖ ≤
      ‖cartesian c (spectator x v k a) p i‖ := by
  unfold maskedSpectator
  rw [delayRestrictPair_cartesian]
  by_cases h : p ∈ activeCartesianSet c W (2+n) <;> simp [Set.indicator, h]

/-- The exact principal-value transform of the masked incoming pair is
jointly square integrable in physical Cartesian momenta and spectators. -/
theorem delayMaskedSpectator_star_cartesian_memLp (ϑ : Cutoff) (W : Windows)
    (n : ℕ) (v : x.H.E) (a : Spins n) (i : Spins 2) :
    MemLp (fun z : Shell n × Shell 2 =>
      cartesian c (transform ϑ none (maskedSpectator W n v a z.1)) z.2 i) 2
      ((volume : Measure (Shell n)).prod volume) := by
  let F (z : Shell n × Shell 2) (j : Spins 2) :=
    cartesian c (transform ϑ none (maskedSpectator W n v a z.1)) z.2 j
  let C := ENNReal.ofReal (occupationRadialBound ϑ ^ 2)
  have hF := aemeasurable_maskedSpectator_star_cartesian ϑ W n v a i
  apply memLp_two_of_lintegral_sq hF
  calc
    _ = ∫⁻ k : Shell n, ∫⁻ p : Shell 2, ENNReal.ofReal (‖F (k,p) i‖ ^ 2) :=
      lintegral_prod _ (hF.norm.pow_const 2).ennreal_ofReal
    _ ≤ ∫⁻ k : Shell n, ∫⁻ p : Shell 2, ENNReal.ofReal (∑ j, ‖F (k,p) j‖ ^ 2) :=
      lintegral_mono fun k => lintegral_mono fun p => ENNReal.ofReal_le_ofReal
        (Finset.single_le_sum (f := fun j => ‖F (k,p) j‖ ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i))
    _ ≤ ∫⁻ k : Shell n, C * ∫⁻ p : Shell 2,
        ENNReal.ofReal (∑ j, ‖cartesian c (spectator x v k a) p j‖ ^ 2) := by
      apply lintegral_mono_ae
      filter_upwards [delayMaskedSpectator_star_domain W ϑ n v a] with k hk
      refine (occupationRadialTransform_memLp_norm c ϑ (show WidthValid none from trivial)
        (n := 0) hk.1).2.trans (mul_le_mul' le_rfl ?_)
      apply lintegral_mono
      intro p
      refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun j _ => ?_)
      exact pow_le_pow_left₀ (norm_nonneg _) (maskedSpectator_cartesian_norm_le W n v a k p j) 2
    _ = C * ∫⁻ k : Shell n, ∫⁻ p : Shell 2,
        ENNReal.ofReal (∑ j, ‖cartesian c (spectator x v k a) p j‖ ^ 2) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ C * ∑ b : Spins n, ∫⁻ k : Shell n, ∫⁻ p : Shell 2,
        ENNReal.ofReal (∑ j, ‖cartesian c (spectator x v k b) p j‖ ^ 2) :=
      mul_le_mul' le_rfl (Finset.single_le_sum (f := fun b : Spins n => ∫⁻ k : Shell n,
        ∫⁻ p : Shell 2, ENNReal.ofReal (∑ j, ‖cartesian c (spectator x v k b) p j‖ ^ 2))
        (fun _ _ => bot_le) (Finset.mem_univ a))
    _ = C * ∫⁻ p : Shell (2+n), ENNReal.ofReal (∑ j, ‖x.F.wave (2+n) v p j‖ ^ 2) := by
      rw [lintegral_cartesian_spectator_norm 2 n v]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_full_sector_norm_lt_top (2+n) v)

open private invariant_cartesian_of_massShell
  from QG.Scalar.Scattering.Delay.ActiveRadialPairing

private def maskedSpectatorInput (W : Windows) (n : ℕ) (v : x.H.E) (a : Spins n)
    (k : Shell n) : Sector 2 :=
  (activeCartesianSet c W (2+n)).indicator
    (fun p i => x.F.wave (2+n) v (Fin.append p k) (Fin.append i a))

private theorem invariant_maskedSpectatorInput (W : Windows) (n : ℕ) (v : x.H.E)
    (a : Spins n) (k : Shell n) :
    invariant c (maskedSpectatorInput W n v a k) = maskedSpectator W n v a k := by
  funext p i
  by_cases h : Q₂ c W (2+n) p <;>
    simp [maskedSpectatorInput, maskedSpectator, invariant, restrictPair, spectator,
      activeCartesianSet, Set.indicator, smul_smul, mul_inv_cancel₀ c.quantum.ne', h]

private theorem maskedSpectatorInput_memLp (W : Windows) (n : ℕ) (v : x.H.E)
    (a : Spins n) (i : Spins 2) :
    MemLp (fun z : Shell n × Shell 2 => maskedSpectatorInput W n v a z.1 z.2 i) 2
      ((volume : Measure (Shell n)).prod volume) := by
  let S : Set (Shell n × Shell 2) := Prod.snd ⁻¹' activeCartesianSet c W (2+n)
  have hS : MeasurableSet S := (activeCartesianSet_measurable c W (2+n)).preimage measurable_snd
  have h := (wave_append_cartesian_memLp v (Fin.append i a)).indicator hS.nullMeasurableSet
  refine MemLp.ae_eq (Eventually.of_forall fun z => ?_) h
  by_cases hz : z.2 ∈ activeCartesianSet c W (2+n)
  · have hz' : z ∈ S := hz
    simp [maskedSpectatorInput, Set.indicator, hz, hz']
  · have hz' : z ∉ S := hz
    simp [maskedSpectatorInput, Set.indicator, hz, hz']

private theorem maskedSpectatorInput_energy_support (W : Windows) (n : ℕ) (v : x.H.E)
    (a : Spins n) {D : ℝ} (hv : boundedEnergy x D v) :
    ∀ᵐ z : Shell n × Shell 2 ∂(volume : Measure (Shell n)).prod volume,
      D < (total z.2).1 → maskedSpectatorInput W n v a z.1 (c.hbar⁻¹ • z.2) = 0 := by
  filter_upwards [ae_all_iff.mpr fun i : Spins 2 => wave_append_activeEnergy_support v
    (Fin.append i a) hv] with z hz hD
  unfold maskedSpectatorInput
  by_cases h : c.hbar⁻¹ • z.2 ∈ activeCartesianSet c W (2+n)
  · rw [Set.indicator_of_mem h]
    exact funext fun i => hz i hD
  · exact Set.indicator_of_notMem h _

/-- Both joint contractions of the exact active star are absolutely
integrable. The unchanged masked column imposes the common energy cut
through the equality of active conserving totals. -/
theorem delayMaskedStar_contractions_integrable (p : Packets x) (A : CollisionData)
    (ϑ : Cutoff) (W : Windows) (n : ℕ) {D : ℝ} (u v : x.H.E)
    (hu : boundedEnergy x D u) (hv : boundedEnergy x D v) (a : Spins n) :
    let K := pairKernel A c false
    let U := maskedSpectator W n u a
    let V := maskedSpectator W n v a
    let μ := (volume : Measure (Shell n)).prod (p.measure 2 2)
    Integrable (fun z : Shell n × (Shell 2 × Shell 2) =>
      contraction K (U z.1) (transform ϑ none (V z.1)) z.2) μ ∧
    Integrable (fun z : Shell n × (Shell 2 × Shell 2) =>
      contraction K (transform ϑ none (U z.1)) (V z.1) z.2) μ := by
  let K := pairKernel A c false
  let μ := p.measure 2 2
  let ν : Measure (Shell n) := volume
  have hμ : Conservation μ := p.coarea 2 2 (by decide) (by decide)
  let := conservation_sigmaFinite hμ
  obtain ⟨hL, hR⟩ := ae_shell_projections hμ (local_marginals hμ)
  let νid := (MeasurePreserving.id ν).quasiMeasurePreserving
  have hc := (quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae hμ.1
  have hK := measurable_pairKernel A c false
  have hW : ShellWeightedMarginals p K D :=
    pairWeightedMarginals_of_fibreSchur p K hK (pairFibreSchurBound_of_energy_normalized
      (pairFibreSchurBound_energyNormalized A c false D))
  constructor
  · let U := maskedSpectatorInput W n u a
    let V (k : Shell n) := cartesian c (transform ϑ none (maskedSpectator W n v a k))
    have h := integrable_cartesian_contraction_of_weightedMarginals p (by decide : 2 ≤ 2)
      (by decide : 2 ≤ 2) K hK hW U V (maskedSpectatorInput_memLp W n u a)
      (delayMaskedSpectator_star_cartesian_memLp ϑ W n v a) (by
        filter_upwards [hc, (QuasiMeasurePreserving.prodMap νid hL).ae
          (maskedSpectatorInput_energy_support W n u a hu)] with z hz hzu hD
        exact Or.inl (hzu (hD.elim id (fun h' => show D < (total z.2.1).1 by rwa [hz.2.2]))))
    refine h.congr ?_
    filter_upwards [hc] with z hz
    have ht := invariant_cartesian_of_massShell (c := c)
      (transform ϑ none (maskedSpectator W n v a z.1)) hz.2.1
    simp only [U, V, K, invariant_maskedSpectatorInput, contraction, ht]
  · let U (k : Shell n) := cartesian c (transform ϑ none (maskedSpectator W n u a k))
    let V := maskedSpectatorInput W n v a
    have h := integrable_cartesian_contraction_of_weightedMarginals p (by decide : 2 ≤ 2)
      (by decide : 2 ≤ 2) K hK hW U V (delayMaskedSpectator_star_cartesian_memLp ϑ W n u a)
      (maskedSpectatorInput_memLp W n v a) (by
        filter_upwards [hc, (QuasiMeasurePreserving.prodMap νid hR).ae
          (maskedSpectatorInput_energy_support W n v a hv)] with z hz hzv hD
        exact Or.inr (hzv (hD.elim (fun h' => show D < (total z.2.2).1 by rwa [← hz.2.2]) id)))
    refine h.congr ?_
    filter_upwards [hc] with z hz
    have ht := invariant_cartesian_of_massShell (c := c)
      (transform ϑ none (maskedSpectator W n u a z.1)) hz.1
    simp only [U, V, K, invariant_maskedSpectatorInput, contraction, ht]

/-- The exact active-star matrix entry admits the two principal values,
the two absolute conserving section integrals, and the outer integral. -/
theorem delayMaskedStar_sections (p : Packets x) (A : CollisionData)
    (ϑ : Cutoff) {M : UpperMesh} (d : Design c M) (n : ℕ) {D : ℝ} (u v : x.H.E)
    (hu : boundedEnergy x D u) (hv : boundedEnergy x D v) :
    Canonical.RadialForms.Sections x
      (Canonical.RadialPulse.masked d (2+n) (Canonical.RadialForms.active p ϑ none (pairKernel A c false)))
      (Canonical.RadialPulse.maskedDomain d (2+n)
        (Canonical.RadialForms.activeDomain p ϑ none (pairKernel A c false))) n u v := by
  intro a
  have := conservation_sigmaFinite (p.coarea 2 2 (by decide) (by decide))
  obtain ⟨hR, hL⟩ := delayMaskedStar_contractions_integrable p A ϑ d.windows n u v hu hv a
  refine ⟨?_, (hR.integral_prod_left.sub hL.integral_prod_left).div_const 4⟩
  filter_upwards [delayMaskedSpectator_star_domain d.windows ϑ n u a,
    delayMaskedSpectator_star_domain d.windows ϑ n v a, hR.prod_right_ae, hL.prod_right_ae]
    with k hDu hDv hIR hIL
  exact ⟨hDu.1, hDv.1, hDu.2, hDv.2, hIR, hIL⟩

open private delayPna_boundedEnergy from QG.Scalar.Scattering.Delay.DelayCircleGenerator

/-- The unmodified star relation has an entry at every pair of Hilbert
arguments on the selected piece. -/
theorem delayStar_entry_exists (p : Packets x) (A : CollisionData)
    (ϑ : Cutoff) {M : UpperMesh} (d : Design c M) (n : ℕ) (a : ℤ) (u v : x.H.E) :
    ∃ z, Canonical.RadialPulse.star A p ϑ d n a u v z := by
  let Pu := Pna x d (2+n) a u
  let Pv := Pna x d (2+n) a v
  refine ⟨_, ?_, rfl⟩
  exact delayMaskedStar_sections p A ϑ d n Pu Pv
    (delayPna_boundedEnergy x d (2+n) a u) (delayPna_boundedEnergy x d (2+n) a v)

end QG.Scalar.Scattering
