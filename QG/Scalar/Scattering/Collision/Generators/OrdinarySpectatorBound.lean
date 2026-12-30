import QG.Scalar.Scattering.Collision.Generators.OrdinaryWaveWeight
import QG.Scalar.Scattering.Collision.Generators.OrdinaryWeightedFibre
import QG.Scalar.Scattering.Collision.Occupation.WeightedMarkPairing
import QG.Scalar.Scattering.Collision.Generators.LiftSymmetry

/-! Schur pairing of the ordinary block with two all-active removal waves. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Boson.Removal

variable {c : Constants} {x : Realized c} {r s : ℕ}

def ordinaryPacketEntry (M : KernelRS r s) {n : ℕ} (u v : x.H.E)
    (i : Spins r) (j : Spins s) (z : Modes n × (Shell r × Shell s)) : ℂ :=
  conj (spectator x v z.1.1 z.1.2 z.2.2 j) * M z.2.1 z.2.2 i j *
    spectator x u z.1.1 z.1.2 z.2.1 i

/-- Asymmetric Schur bounds for compensated entries on the actual conserving
measure. The square roots of the two densities multiply to the norm of the
normalized entry times the two invariant Jacobians. -/
def ActiveWeightedMarginals (p : Packets x) {r s : ℕ} (K : KernelRS r s)
    (i : Spins r) (j : Spins s) (θ : Shell r × Shell s → ℝ) (C E : ℝ≥0∞) : Prop :=
  ((p.measure r s).withDensity (fun z =>
    ENNReal.ofReal (‖K z.1 z.2 i j‖ * θ z * (jac c z.1)^2))).map
      (fun z => c.hbar⁻¹ • z.1) ≤ C • volume ∧
  ((p.measure r s).withDensity (fun z =>
    ENNReal.ofReal (‖K z.1 z.2 i j‖ * (θ z)⁻¹ * (jac c z.2)^2))).map
      (fun z => c.hbar⁻¹ • z.2) ≤ E • volume

/-- Two compensated Cartesian marginals give the Schur bound for a fixed
spin entry, with arbitrary shared spectator occupation. -/
theorem activeWeighted_packetEntry_bound (p : Packets x) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (M K : KernelRS r s) {n : ℕ} (u v : x.H.E)
    {D : ℝ} (hD : 0 ≤ D) (hu : boundedEnergy x D u) (hv : boundedEnergy x D v)
    (i : Spins r) (j : Spins s) (hK : Measurable (fun z : Shell r × Shell s => K z.1 z.2 i j))
    (hMK : ∀ᵐ z ∂p.measure r s, M z.1 z.2 i j =
      K z.1 z.2 i j * (Real.sqrt (activeEnergyProduct z.1) * Real.sqrt (activeEnergyProduct z.2) : ℝ))
    (θ : Shell r × Shell s → ℝ) (hθ : Measurable θ) (hθ₀ : ∀ z, 0 < θ z)
    {C E : ℝ≥0∞} (hC : C ≠ ⊤) (hE : E ≠ ⊤) (hdom : ActiveWeightedMarginals p K i j θ C E) :
    let μ := (dm n).prod (p.measure r s)
    Integrable (ordinaryPacketEntry M (n := n) u v i j) μ ∧
      ‖∫ z, ordinaryPacketEntry M (n := n) u v i j z ∂μ‖ ≤
        Real.sqrt (C.toReal * (∫ z, ‖activeEnergyWave c (x.F.wave (r+n) u) z‖^2
          ∂(dm n).prod (dm r))) *
        Real.sqrt (E.toReal * (∫ z, ‖activeEnergyWave c (x.F.wave (s+n) v) z‖^2
          ∂(dm n).prod (dm s))) := by
  intro μ
  let ρ := p.measure r s
  have : SigmaFinite ρ := conservation_sigmaFinite (p.coarea r s hr hs)
  let κ := dm n
  let l (z : Shell r × Shell s) : Shell r := c.hbar⁻¹ • z.1
  let rmap (z : Shell r × Shell s) : Shell s := c.hbar⁻¹ • z.2
  let bL (z : Shell r × Shell s) : Modes r := (l z, i)
  let bR (z : Shell r × Shell s) : Modes s := (rmap z, j)
  obtain ⟨hLq, hRq⟩ := ae_shell_projections (p.coarea r s hr hs)
    (local_marginals (p.coarea r s hr hs))
  have hlQ : Measure.QuasiMeasurePreserving l ρ volume :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell r)) (inv_ne_zero c.quantum.ne')).comp hLq
  have hrQ : Measure.QuasiMeasurePreserving rmap ρ volume :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell s)) (inv_ne_zero c.quantum.ne')).comp hRq
  have hbL : Measure.QuasiMeasurePreserving bL ρ (dm r) := quasiMeasurePreserving_mk_const_count hlQ i
  have hbR : Measure.QuasiMeasurePreserving bR ρ (dm s) := quasiMeasurePreserving_mk_const_count hrQ j
  let fL (z : Shell r × Shell s) : ℝ := ‖K z.1 z.2 i j‖ * θ z
  let fR (z : Shell r × Shell s) : ℝ := ‖K z.1 z.2 i j‖ * (θ z)⁻¹
  have hfL₀ (z) : 0 ≤ fL z := mul_nonneg (norm_nonneg _) (hθ₀ z).le
  have hfR₀ (z) : 0 ≤ fR z := mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (hθ₀ z).le)
  have hfL : Measurable fL := hK.norm.mul hθ
  have hfR : Measurable fR := hK.norm.mul hθ.inv
  let JL (z : Shell r × Shell s) : ℝ := jac c z.1
  let JR (z : Shell r × Shell s) : ℝ := jac c z.2
  have hJL : Measurable JL := by unfold JL jac; fun_prop
  have hJR : Measurable JR := by unfold JR jac; fun_prop
  let wL (z : Shell r × Shell s) : ℝ := Real.sqrt (fL z) * |JL z|
  let wR (z : Shell r × Shell s) : ℝ := Real.sqrt (fR z) * |JR z|
  have hwL : Measurable wL := (Real.continuous_sqrt.measurable.comp hfL).mul hJL.abs
  have hwR : Measurable wR := (Real.continuous_sqrt.measurable.comp hfR).mul hJR.abs
  have hWL (z : Shell r × Shell s) : (wL z)^2 = fL z * (JL z)^2 := by
    dsimp only [wL]
    rw [mul_pow, Real.sq_sqrt (hfL₀ z), sq_abs]
  have hWR (z : Shell r × Shell s) : (wR z)^2 = fR z * (JR z)^2 := by
    dsimp only [wR]
    rw [mul_pow, Real.sq_sqrt (hfR₀ z), sq_abs]
  have hdL : (ρ.withDensity (fun z => ENNReal.ofReal (wL z ^ 2))).map bL ≤ C • dm r := by
    apply map_mk_const_le_prod_count hlQ.measurable
    simpa only [hWL] using hdom.1
  have hdR : (ρ.withDensity (fun z => ENNReal.ofReal (wR z ^ 2))).map bR ≤ E • dm s := by
    apply map_mk_const_le_prod_count hrQ.measurable
    simpa only [hWR] using hdom.2
  let F := activeEnergyWave c (r := r) (n := n) (x.F.wave (r+n) u)
  let G := activeEnergyWave c (r := s) (n := n) (x.F.wave (s+n) v)
  have hF : MemLp F 2 (κ.prod (dm r)) := activeEnergyWave_memLp u hD hu
  have hG : MemLp G 2 (κ.prod (dm s)) := activeEnergyWave_memLp v hD hv
  obtain ⟨hL, hLsq⟩ := weighted_measure_wave_sq hbL hwL (fun _ => by unfold wL; positivity) hC hdL hF
  obtain ⟨hR, hRsq⟩ := weighted_measure_wave_sq hbR hwR (fun _ => by unfold wR; positivity) hE hdR hG
  let g (z : Modes n × (Shell r × Shell s)) : ℂ :=
    conj ((JR z.2 : ℂ) * G (z.1, bR z.2)) * K z.2.1 z.2.2 i j *
      ((JL z.2 : ℂ) * F (z.1, bL z.2))
  have hg : AEStronglyMeasurable g μ := by
    have hl := hF.aestronglyMeasurable.comp_quasiMeasurePreserving
      (QuasiMeasurePreserving.prodMap (MeasurePreserving.id κ).quasiMeasurePreserving hbL)
    have hr' := hG.aestronglyMeasurable.comp_quasiMeasurePreserving
      (QuasiMeasurePreserving.prodMap (MeasurePreserving.id κ).quasiMeasurePreserving hbR)
    have hJLc : AEStronglyMeasurable (fun z : Modes n × (Shell r × Shell s) => (JL z.2 : ℂ)) μ :=
      (Complex.measurable_ofReal.comp (hJL.comp measurable_snd)).aestronglyMeasurable
    have hJRc : AEStronglyMeasurable (fun z : Modes n × (Shell r × Shell s) => (JR z.2 : ℂ)) μ :=
      (Complex.measurable_ofReal.comp (hJR.comp measurable_snd)).aestronglyMeasurable
    exact ((hJRc.mul hr').star.mul (hK.comp measurable_snd).aestronglyMeasurable).mul (hJLc.mul hl)
  have hfg : ordinaryPacketEntry M (n := n) u v i j =ᵐ[μ] g := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hMK] with z hz
    have hsL : c.hbar • l z.2 = z.2.1 := by
      unfold l
      rw [smul_smul, mul_inv_cancel₀ c.quantum.ne', one_smul]
    have hsR : c.hbar • rmap z.2 = z.2.2 := by
      unfold rmap
      rw [smul_smul, mul_inv_cancel₀ c.quantum.ne', one_smul]
    simp only [ordinaryPacketEntry, hz, spectator, invariant, g, JL, JR, F, G, activeEnergyWave,
      bL, bR, hsL, hsR, Boson.Removal.join, l, rmap, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
    ring
  have hnorm (z) : ‖g z‖ =
      (wL z.2 * ‖F (z.1, bL z.2)‖) * (wR z.2 * ‖G (z.1, bR z.2)‖) := by
    have he : Real.sqrt (fL z.2) * Real.sqrt (fR z.2) = ‖K z.2.1 z.2.2 i j‖ := by
      rw [← Real.sqrt_mul (hfL₀ z.2)]
      have hprod : fL z.2 * fR z.2 = ‖K z.2.1 z.2.2 i j‖^2 := by
        dsimp only [fL, fR]
        field_simp [(hθ₀ z.2).ne']
      rw [hprod, Real.sqrt_sq (norm_nonneg _)]
    simp only [g, wL, wR, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    rw [← he]
    ring
  have hiProd := (memLp_one_iff_integrable).mp (hL.mul hR)
  refine ⟨(hiProd.mono' hg (ae_of_all _ fun z => (hnorm z).le)).congr hfg.symm, ?_⟩
  rw [integral_congr_ae hfg]
  calc
    _ ≤ ∫ z, ‖g z‖ ∂μ := norm_integral_le_integral_norm _
    _ = _ := integral_congr_ae (ae_of_all _ hnorm)
    _ ≤ Real.sqrt (∫ z, (wL z.2 * ‖F (z.1, bL z.2)‖)^2 ∂μ) *
        Real.sqrt (∫ z, (wR z.2 * ‖G (z.1, bR z.2)‖)^2 ∂μ) :=
      integral_mul_le_sqrt_integral_sq_mul hL hR (fun _ => by unfold wL; positivity)
        (fun _ => by unfold wR; positivity)
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hLsq) (Real.sqrt_le_sqrt hRsq)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end QG.Scalar.Scattering
