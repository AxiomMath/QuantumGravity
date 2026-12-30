import QG.Scalar.Scattering.Collision.Occupation.WeightedMarkPairing
import QG.Scalar.Scattering.LowerClock.LiftIntegrability

/-! Bounds for radial contractions from asymmetric Cartesian marginals. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

/-- The two Cartesian columns may be different radial transforms. Each
projected marginal supplies one factor of the absolute pairing estimate. -/
theorem lowerClock_weighted_contraction_bound {X Y Z S : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace S]
    {κ : Measure X} {ν : Measure Y} {η : Measure Z} {ρ : Measure S}
    [SFinite κ] [SFinite ν] [SFinite η] [SFinite ρ]
    {l : S → Y} {r : S → Z} (hl : Measure.QuasiMeasurePreserving l ρ ν)
    (hr : Measure.QuasiMeasurePreserving r ρ η)
    {wL wR : S → ℝ} (hL : Measurable wL) (hR : Measurable wR)
    (hwL : ∀ s, 0 ≤ wL s) (hwR : ∀ s, 0 ≤ wR s)
    {C E : ℝ≥0∞} (hC : C ≠ ⊤) (hE : E ≠ ⊤)
    (hdomL : (ρ.withDensity (fun z => ENNReal.ofReal (wL z^2))).map l ≤ C • ν)
    (hdomR : (ρ.withDensity (fun z => ENNReal.ofReal (wR z^2))).map r ≤ E • η)
    {u : X × Y → ℂ} {v : X × Z → ℂ}
    (hu : MemLp u 2 (κ.prod ν)) (hv : MemLp v 2 (κ.prod η))
    {F : X × S → ℂ} (hF : AEStronglyMeasurable F (κ.prod ρ))
    (hsize : ∀ᵐ z ∂κ.prod ρ,
      ‖F z‖ ≤ (wL z.2 * ‖u (z.1, l z.2)‖) * (wR z.2 * ‖v (z.1, r z.2)‖)) :
    Integrable F (κ.prod ρ) ∧
      (∫ z, ‖F z‖ ∂κ.prod ρ) ≤
        Real.sqrt (C.toReal * ∫ z, ‖u z‖^2 ∂κ.prod ν) *
        Real.sqrt (E.toReal * ∫ z, ‖v z‖^2 ∂κ.prod η) := by
  let a (z : X × S) := wL z.2 * ‖u (z.1, l z.2)‖
  let b (z : X × S) := wR z.2 * ‖v (z.1, r z.2)‖
  obtain ⟨ha, haSq⟩ := weighted_measure_wave_sq hl hL hwL hC hdomL hu
  obtain ⟨hb, hbSq⟩ := weighted_measure_wave_sq hr hR hwR hE hdomR hv
  have hab : Integrable (fun z => a z * b z) (κ.prod ρ) :=
    memLp_one_iff_integrable.mp (ha.mul hb)
  have hi : Integrable F (κ.prod ρ) := hab.mono' hF hsize
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ z, a z * b z ∂κ.prod ρ := integral_mono_ae hi.norm hab hsize
    _ ≤ Real.sqrt (∫ z, (a z)^2 ∂κ.prod ρ) *
        Real.sqrt (∫ z, (b z)^2 ∂κ.prod ρ) :=
      integral_mul_le_sqrt_integral_sq_mul ha hb
        (fun z => mul_nonneg (hwL z.2) (norm_nonneg _))
        (fun z => mul_nonneg (hwR z.2) (norm_nonneg _))
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt haSq) (Real.sqrt_le_sqrt hbSq)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- A Cartesian active coefficient with fixed spectator spin can be
estimated on any measurable physical cut. The same result applies
when either Cartesian column has been radially transformed. -/
theorem lowerClock_cartesian_active_entry_bound {c : Constants} {x : Realized c}
    (p : Packets x) {r s n : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (K : Shell r × Shell s → ℂ) (hK : Measurable K)
    (U : Set (Shell r × Shell s)) (hU : MeasurableSet U)
    (wL wR : Shell r × Shell s → ℝ) (hL : Measurable wL) (hR : Measurable wR)
    (hwL : ∀ z, 0 ≤ wL z) (hwR : ∀ z, 0 ≤ wR z)
    (hsize : ∀ᵐ z ∂(p.measure r s).restrict U,
      ‖K z‖ * |jac c z.1| * |jac c z.2| ≤ wL z * wR z)
    {C E : ℝ≥0∞} (hC : C ≠ ⊤) (hE : E ≠ ⊤)
    (hdomL : (((p.measure r s).restrict U).withDensity (fun z => ENNReal.ofReal (wL z^2))).map
      (fun z => c.hbar⁻¹ • z.1) ≤ C • volume)
    (hdomR : (((p.measure r s).restrict U).withDensity (fun z => ENNReal.ofReal (wR z^2))).map
      (fun z => c.hbar⁻¹ • z.2) ≤ E • volume)
    (u : Shell n → Sector r) (v : Shell n → Sector s) (i : Spins r) (j : Spins s)
    (hu : MemLp (fun z : Shell n × Shell r => u z.1 z.2 i) 2
      ((volume : Measure (Shell n)).prod volume))
    (hv : MemLp (fun z : Shell n × Shell s => v z.1 z.2 j) 2
      ((volume : Measure (Shell n)).prod volume))
    (hcut : ∀ᵐ z : Shell n × (Shell r × Shell s) ∂(volume : Measure (Shell n)).prod (p.measure r s),
      z.2 ∉ U → u z.1 (c.hbar⁻¹ • z.2.1) i = 0 ∨ v z.1 (c.hbar⁻¹ • z.2.2) j = 0 ∨ K z.2 = 0) :
    let ρ := (volume : Measure (Shell n)).prod (p.measure r s)
    let F (z : Shell n × (Shell r × Shell s)) :=
      conj (invariant c (v z.1) z.2.2 j) * K z.2 * invariant c (u z.1) z.2.1 i
    Integrable F ρ ∧
      (∫ z, ‖F z‖ ∂ρ) ≤
        Real.sqrt (C.toReal * ∫ z : Shell n × Shell r, ‖u z.1 z.2 i‖^2) *
        Real.sqrt (E.toReal * ∫ z : Shell n × Shell s, ‖v z.1 z.2 j‖^2) := by
  intro ρ F
  let κ := (volume : Measure (Shell n))
  let μ := (p.measure r s).restrict U
  let l (z : Shell r × Shell s) := c.hbar⁻¹ • z.1
  let rmap (z : Shell r × Shell s) := c.hbar⁻¹ • z.2
  let hμ := p.coarea r s hr hs
  let : SigmaFinite (p.measure r s) := conservation_sigmaFinite hμ
  obtain ⟨hpl, hpr⟩ := ae_shell_projections hμ (local_marginals hμ)
  have hl : Measure.QuasiMeasurePreserving l μ volume :=
    ((Measure.quasiMeasurePreserving_smul (volume : Measure (Shell r))
      (inv_ne_zero c.quantum.ne')).comp hpl).mono_left
        (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hright : Measure.QuasiMeasurePreserving rmap μ volume :=
    ((Measure.quasiMeasurePreserving_smul (volume : Measure (Shell s))
      (inv_ne_zero c.quantum.ne')).comp hpr).mono_left
        (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  let κid := (MeasurePreserving.id κ).quasiMeasurePreserving
  have huc := hu.aestronglyMeasurable.comp_quasiMeasurePreserving (QuasiMeasurePreserving.prodMap κid hl)
  have hvc := hv.aestronglyMeasurable.comp_quasiMeasurePreserving (QuasiMeasurePreserving.prodMap κid hright)
  have hJL : Measurable (fun z : Shell n × (Shell r × Shell s) => (jac c z.2.1 : ℂ)) := by
    unfold jac
    fun_prop
  have hJR : Measurable (fun z : Shell n × (Shell r × Shell s) => (jac c z.2.2 : ℂ)) := by
    unfold jac
    fun_prop
  have hF : AEStronglyMeasurable F (κ.prod μ) := by
    change AEStronglyMeasurable (fun z : Shell n × (Shell r × Shell s) =>
      conj ((jac c z.2.2 : ℂ) * v z.1 (rmap z.2) j) * K z.2 *
        ((jac c z.2.1 : ℂ) * u z.1 (l z.2) i)) (κ.prod μ)
    exact (((hJR.aestronglyMeasurable.mul hvc).star.mul
      (hK.comp measurable_snd).aestronglyMeasurable).mul (hJL.aestronglyMeasurable.mul huc))
  have hbound : ∀ᵐ z ∂κ.prod μ,
      ‖F z‖ ≤ (wL z.2 * ‖u z.1 (l z.2) i‖) * (wR z.2 * ‖v z.1 (rmap z.2) j‖) := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := κ) (ν := μ)).ae hsize] with z hz
    simp only [F, invariant, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ = (‖K z.2‖ * |jac c z.2.1| * |jac c z.2.2|) *
          (‖u z.1 (l z.2) i‖ * ‖v z.1 (rmap z.2) j‖) := by dsimp only [l, rmap]; ring
      _ ≤ (wL z.2 * wR z.2) * (‖u z.1 (l z.2) i‖ * ‖v z.1 (rmap z.2) j‖) :=
        mul_le_mul_of_nonneg_right hz (by positivity)
      _ = _ := by ring
  obtain ⟨hi, hb⟩ := lowerClock_weighted_contraction_bound hl hright hL hR hwL hwR hC hE
    hdomL hdomR hu hv hF hbound
  let Z := (Prod.snd : Shell n × (Shell r × Shell s) → Shell r × Shell s) ⁻¹' U
  have hZ : MeasurableSet Z := measurable_snd hU
  have hρ : κ.prod μ = ρ.restrict Z := by
    have he : Z = (univ : Set (Shell n)) ×ˢ U := by ext z; simp [Z]
    rw [he, ← Measure.prod_restrict, Measure.restrict_univ]
  have hFz : Z.indicator F =ᵐ[ρ] F := by
    filter_upwards [hcut] with z hz
    by_cases hz' : z ∈ Z
    · exact indicator_of_mem hz' _
    · rw [indicator_of_notMem hz']
      rcases hz hz' with h | h | h <;> simp [F, invariant, h]
  rw [hρ] at hi hb
  refine ⟨((integrable_indicator_iff hZ).2 hi).congr hFz, ?_⟩
  rw [← integral_indicator hZ] at hb
  have hf : Z.indicator (fun z => ‖F z‖) =ᵐ[ρ] fun z => ‖F z‖ := by
    filter_upwards [hFz] with z hz
    by_cases h : z ∈ Z
    · exact indicator_of_mem h _
    · simpa only [indicator_of_notMem h, norm_zero] using congrArg norm hz
  exact (integral_congr_ae hf).symm.le.trans hb

end QG.Scalar.Scattering
