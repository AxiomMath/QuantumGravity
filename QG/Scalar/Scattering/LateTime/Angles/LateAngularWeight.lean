import QG.Scalar.Scattering.LateTime.Angles.LateLabChart
import QG.Scalar.Scattering.LateTime.Groups.LateGroupWeight
import QG.Scalar.Scattering.LateTime.Groups.LateGroupLine

/-! Coarea and the two Cartesian Jacobians at fixed active energy.
The phase is expressed relative to an arbitrary outgoing partition. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private clusterSphere_cis_add from QG.Scalar.Scattering.Clustering.ClusterSphere
open private LateTreeBound lateTree_mul from QG.Scalar.Scattering.LateTime.Waves.LateTreeJet
open private lateOrdinary_ofReal_bound from QG.Scalar.Scattering.LateTime.Groups.LateOrdinaryJet
open private LateLabDomain LateLabDomain.mk lateLab_real_pow lateLab_mass_bound lateLab_jac_bound
  lateLab_jac_inv_bound from QG.Scalar.Scattering.LateTime.Angles.LateLabWeight
open private measurable_jac from QG.Scalar.Scattering.LowerClock.LiftIntegrability

variable {c : Constants} {m l n : ℕ}

def lateAngularWeightLab (c : Constants) (m l : ℕ)
    (z : Shell (2+m) × Shell (2+l)) : ℂ :=
  ((invariantMass (total z.2)^(2*m) : ℝ) : ℂ) *
    (jac c z.1 : ℂ) * (((jac c z.2)⁻¹ : ℝ) : ℂ)

theorem late_angular_weight_jet (c : Constants) (m l : ℕ) :
    ∃ b : ℕ, ∃ C ≥ (0:ℝ), ∀ δ ∈ Ioc (0:ℝ) 1, ∀ (p : Shell (2+m)) (q : Shell (2+l)),
      total p = total q → total q ∈ futureCone → (total q).1 ≤ 1 →
      δ ≤ invariantMass (total q) → (∀ a, δ ≤ ‖p a‖) → (∀ a, δ ≤ ‖q a‖) →
      LateLabJet (lateAngularWeightLab c m l) (p,q) (C/δ^b) := by
  have hM := lateOrdinary_ofReal_bound.mpr (lateLab_real_pow (lateLab_mass_bound (2+m) (2+l)) (2*m))
  have hj := lateOrdinary_ofReal_bound.mpr (lateLab_jac_bound c (2+m) (2+l))
  have hji := lateOrdinary_ofReal_bound.mpr (lateLab_jac_inv_bound c (2+m) (2+l))
  have hF : LateTreeBound LateLabDomain (fun _ => lateAngularWeightLab c m l) :=
    lateTree_mul (lateTree_mul hM hj) hji
  obtain ⟨b,C,hC,h⟩ := hF
  refine ⟨b,C,hC,fun δ hδ p q hpq hq he hm hp hl => h δ hδ (p,q) (LateLabDomain.mk hpq hq he hm ?_)⟩
  rintro (i|j)
  · exact hp i
  exact hl j

def lateAngularInput (c : Constants) (p : Shell (2+l) → Shell (2+m))
    (z : Shell n × Shell (2+l)) : Shell n × Shell (2+m) :=
  (z.1,c.hbar⁻¹ • p (c.hbar • z.2))

def lateAngularChange (c : Constants)
    (π : SignedPhasePartition (2+m+n)) (σ : SignedPhasePartition (2+l+n))
    (p : Shell (2+l) → Shell (2+m)) (z : Shell n × Shell (2+l)) : ℝ :=
  lateGroupFrequency π (lateGroupLabel (lateAngularInput c p z)) -
    lateGroupFrequency σ (lateGroupLabel z)

def lateAngularDensity (c : Constants) (K : KernelRS (2+m) (2+l))
    (i : Spins (2+m)) (j : Spins (2+l)) (p : Shell (2+l) → Shell (2+m))
    (z : Shell n × Shell (2+l)) : ℂ :=
  let q := c.hbar • z.2
  lateAngularWeightLab c m l (p q,q) * K (p q) q i j

def lateAngularSample (c : Constants) (K : KernelRS (2+m) (2+l))
    (i : Spins (2+m)) (j : Spins (2+l)) (t : ℝ)
    (π : SignedPhasePartition (2+m+n)) (σ : SignedPhasePartition (2+l+n))
    (f : Shell n × Shell (2+m) → ℂ) (p : Shell (2+l) → Shell (2+m)) :
    Shell n × Shell (2+l) → ℂ :=
  lateGroupWeight t (lateAngularDensity c K i j p) (lateAngularChange c π σ p)
    (lateAngularInput c p) f

variable {K : KernelRS (2+m) (2+l)} {i : Spins (2+m)} {j : Spins (2+l)}
    {t : ℝ} {π : SignedPhasePartition (2+m+n)} {σ : SignedPhasePartition (2+l+n)}
    {f : Shell n × Shell (2+m) → ℂ} {p : Shell (2+m) → Shell (2+l) → Shell (2+m)}

private theorem late_angular_phase (hπ : FieldMany π) (hσ : FieldMany σ)
    (r : Shell (2+l) → Shell (2+m)) (z : Shell n × Shell (2+l)) :
    signedPhaseFactor c σ t (lateGroupLabel z) * lateAngularSample c K i j t π σ f r z =
      let q := c.hbar • z.2
      lateAngularWeightLab c m l (r q,q) * K (r q) q i j *
        lateGroupTerm c π t f (lateAngularInput c r z) := by
  obtain ⟨_,hp,_⟩ := hπ
  obtain ⟨_,hs,_⟩ := hσ
  simp only [lateAngularSample,lateGroupWeight,lateAngularDensity,lateGroupTerm,
    late_group_factor hp,late_group_factor hs,lateAngularChange]
  let x := lateGroupFrequency σ (lateGroupLabel z)
  let y := lateGroupFrequency π (lateGroupLabel (lateAngularInput c r z))
  have h : cis (-t*x) * cis (-t*(y-x)) = cis (-t*y) := by
    rw [← clusterSphere_cis_add]
    congr 1
    ring
  rw [mul_left_comm,← mul_assoc (cis _) (cis _),h]

theorem measurable_lateAngularSample (hπ : FieldMany π) (hσ : FieldMany σ)
    (hK : Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j))
    (hf : Measurable (lateGroupTerm c π t f))
    (hp : ∀ q, Measurable (fun u => p u q)) (z : Shell n × Shell (2+l)) :
    Measurable (fun u => lateAngularSample c K i j t π σ f (p u) z) := by
  let q := c.hbar • z.2
  let a := signedPhaseFactor c σ t (lateGroupLabel z)
  have ha : a ≠ 0 := norm_ne_zero_iff.mp ((signedPhaseFactor_norm _ _ _ _).trans_ne one_ne_zero)
  have h : Measurable (fun u => a * lateAngularSample c K i j t π σ f (p u) z) := by
    unfold a
    simp_rw [late_angular_phase hπ hσ]
    have hw : Measurable (fun u => lateAngularWeightLab c m l (p u q,q)) := by
      unfold lateAngularWeightLab
      dsimp only
      exact ((Complex.measurable_ofReal.comp ((measurable_jac c (2+m)).comp
        (hp q))).const_mul _).mul_const _
    exact (hw.mul (hK.comp ((hp q).prodMk measurable_const))).mul (hf.comp
      (measurable_const.prodMk ((hp q).const_smul c.hbar⁻¹)))
  simpa only [inv_mul_cancel_left₀ ha] using h.const_mul a⁻¹

theorem late_angular_sample_integral (hπ : FieldMany π) (hσ : FieldMany σ)
    (hK : Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j))
    (hf : Measurable (lateGroupTerm c π t f))
    {z : Shell n × Shell (2+l)} (hp : Measurable (fun u => p u (c.hbar • z.2)))
    (hm : LateLabMeasure (fun u => p u (c.hbar • z.2)) (total (c.hbar • z.2))) :
    lateAngularRow c K i j (lateGroupTerm c π t f) z =
      signedPhaseFactor c σ t (lateGroupLabel z) *
        ∫ u, lateAngularSample c K i j t π σ f (p u) z ∂occupationRestMeasure m := by
  let q := c.hbar • z.2
  let U := lateGroupTerm c π t f
  let F (v : Shell (2+m)) := K v q i j * ((jac c v : ℂ) * U (z.1,c.hbar⁻¹ • v))
  have hF : Measurable F :=
    (hK.comp (measurable_id'.prodMk measurable_const)).mul
      ((Complex.measurable_ofReal.comp (measurable_jac c (2+m))).mul (hf.comp
        (measurable_const.prodMk (measurable_id'.const_smul c.hbar⁻¹))))
  have hM : 0 ≤ invariantMass (total q) := Real.sqrt_nonneg _
  change (∫ v, F v ∂occupationFibreMeasure m (total q)) / (jac c q : ℂ) = _
  change occupationFibreMeasure m (total q) = _ at hm
  rw [hm,integral_smul_measure,ENNReal.toReal_ofReal (pow_nonneg hM _),
    integral_map hp.aemeasurable hF.aestronglyMeasurable,Complex.real_smul,
    ← integral_const_mul,← integral_div,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [late_angular_phase hπ hσ]
  simp only [lateAngularWeightLab,lateAngularInput,q,F,U,Complex.ofReal_inv,div_eq_mul_inv]
  ring

end QG.Scalar.Scattering
