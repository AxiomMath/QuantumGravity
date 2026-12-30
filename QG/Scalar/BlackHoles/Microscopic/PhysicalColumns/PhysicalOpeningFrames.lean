import QG.Canonical.BlackHoles.ClockChart
import QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningOrientation

/-! The coherent opening map of Volume V on the product of the actual proper-frame Haar
measures. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Jp angle)
open QG.Canonical.BH.IdleLaw (Frames oriented)
open QG.Scalar.Binding (VacancySO3 vacancySO3Haar)
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalOpeningFrames

open private partnerVacancySO3_embedding partnerSpinFrame_cover partnerSpinFrame_closed
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorHaar
open private orientation_integrable from QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningOrientation
open private partnerSpinFrame_mul partnerSpinFrame_transpose from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularAssembly

/-- Proper-frame Haar probability, in the ambient matrix coordinates of the chart. -/
def frameHaar : Measure Mat3 := Measure.map (Subtype.val : VacancySO3 → Mat3) vacancySO3Haar

theorem frameHaar_uniform : uniformFrames frameHaar := by
  let f : VacancySO3 → Mat3 := Subtype.val
  have hf : Measurable f := partnerVacancySO3_embedding.measurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance, ?_, ?_⟩
  · exact (ae_map_iff hf.aemeasurable partnerSpinFrame_closed.measurableSet).2
      (Eventually.of_forall partnerSpinFrame_cover)
  · intro g hg
    let G : VacancySO3 := ⟨g, Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff' Axis ℝ).mpr hg.1, hg.2⟩⟩
    have hm : Measurable (fun A : Mat3 => g * A) := (continuous_const.mul continuous_id).measurable
    change Measure.map (fun A : Mat3 => g * A) (Measure.map f vacancySO3Haar) = _
    rw [Measure.map_map hm hf]
    change Measure.map (f ∘ fun q : VacancySO3 => G * q) vacancySO3Haar = _
    rw [← Measure.map_map hf (measurable_const_mul G),
      (measurePreserving_mul_left vacancySO3Haar G).map_eq]
    rfl

/-- The canonical opening frames, with the supplied finite old action
and entrance unchanged. -/
def frames (s : IdleLaw.Setting) {n m : ℕ}
    (rotate : Mat3 → Unitary (Dits n) (Dits n))
    (action : ∀ g h, spinFrame g → spinFrame h → rotate (g * h) = (rotate h).trans (rotate g))
    (spin : ∀ v w, ∃ p ∈ Driven.degree ⌊r s.1 ^ 2⌋₊,
      ∀ g, spinFrame g → p g = ⟪v, rotate g w⟫_ℂ)
    (enter : Iso (Dits n) (Dits m)) : Frames s n m where
  μ := frameHaar
  uniform := frameHaar_uniform
  χ := openingOrientationKernel s
  central := fun g h _ _ => openingOrientationKernel_central s g h
  spectrum := openingOrientationKernel_spectrum s
  norm := openingOrientationKernel_norm frameHaar_uniform s
  rotate := rotate
  action := action
  spin := spin
  enter := enter

/-- The literal resolution field of the canonical opening. -/
theorem resolution {s : IdleLaw.Setting} (d : IdleLaw.Mesh s)
    {n m : ℕ}
    (rotate : Mat3 → Unitary (Dits n) (Dits n))
    (action : ∀ g h, spinFrame g → spinFrame h → rotate (g * h) = (rotate h).trans (rotate g))
    (spin : ∀ v w, ∃ p ∈ Driven.degree ⌊r s.1 ^ 2⌋₊,
      ∀ g, spinFrame g → p g = ⟪v, rotate g w⟫_ℂ)
    (enter : Iso (Dits n) (Dits m)) (hC : Real.pi ^ 4 / 4 ≤ d.C) :
    let L := frames s rotate action spin enter
    (∫ g, angle g ^ 2 * L.χ g ^ 2 ∂L.μ) ≤ d.C / (Jp s : ℝ) ^ 2 :=
  (openingOrientationKernel_resolution frameHaar_uniform s).trans
    (div_le_div_of_nonneg_right hC (sq_nonneg _))

section Oriented

variable {s : IdleLaw.Setting} {n m : ℕ} (L : Frames s n m)

local instance : BorelSpace Mat3 := inferInstanceAs (BorelSpace (Axis → Axis → ℝ))
local instance : SecondCountableTopology Mat3 :=
  inferInstanceAs (SecondCountableTopology (Axis → Axis → ℝ))

private theorem degree_continuous {k : ℕ} {f : Mat3 → ℂ} (hf : f ∈ Driven.degree k) :
    Continuous f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, _, i, j, rfl⟩ := hf
    exact continuous_finsetProd _ fun a _ =>
      Complex.continuous_ofReal.comp (continuous_id.matrix_elem (i a) (j a))
  | zero => exact continuous_const
  | add f g _ _ hf hg => exact hf.add hg
  | smul z f _ hf => exact continuous_const.mul hf

theorem kernel_continuous : Continuous L.χ := by
  have h := Complex.continuous_re.comp (degree_continuous L.spectrum)
  change Continuous (fun g => (L.χ g : ℂ).re) at h
  simpa only [Complex.ofReal_re] using h

private theorem relative_continuous : Continuous (fun p : Mat3 × Mat3 => p.1.transpose * p.2) :=
  continuous_fst.matrix_transpose.mul continuous_snd

private theorem coefficient_continuous (v w : (Dits n).E) :
    ContinuousOn (fun g => ⟪v, L.rotate g w⟫_ℂ) {g | spinFrame g} := by
  obtain ⟨p, hp, h⟩ := L.spin v w
  exact (degree_continuous hp).continuousOn.congr fun g hg => (h g hg).symm

theorem rotation_continuous (v : (Dits n).E) :
    ContinuousOn (fun g => L.rotate g v) {g | spinFrame g} := by
  change ContinuousOn ((WithLp.toLp 2) ∘ fun g i => (L.rotate g v) i) _
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  exact (coefficient_continuous L (ket i) v).congr fun g _ =>
    (EuclideanSpace.basisFun_inner _ _ _ _).symm

private theorem inverse_rotation_continuous (v : (Dits n).E) :
    ContinuousOn (fun g => (L.rotate g).symm v) {g | spinFrame g} := by
  change ContinuousOn ((WithLp.toLp 2) ∘ fun g i => ((L.rotate g).symm v) i) _
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  have he (g : Mat3) : ((L.rotate g).symm v) i = conj ⟪v, L.rotate g (ket i)⟫_ℂ := by
    calc
      _ = ⟪ket i, (L.rotate g).symm v⟫_ℂ := by
        simpa only [ket, EuclideanSpace.basisFun_repr] using
          (EuclideanSpace.basisFun (Fin n) ℂ).repr_apply_apply ((L.rotate g).symm v) i
      _ = ⟪L.rotate g (ket i), v⟫_ℂ := by
        rw [← (L.rotate g).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      _ = _ := (inner_conj_symm _ _).symm
  simp_rw [he]
  exact Complex.continuous_conj.comp_continuousOn (coefficient_continuous L v (ket i))

theorem oriented_continuous (v : (Dits n).E) :
    ContinuousOn (fun p : Mat3 × Mat3 => oriented L p.1 p.2 v) {p | spinFrame p.1} := by
  unfold oriented
  exact ((kernel_continuous L).comp relative_continuous).continuousOn.smul
    (L.enter.continuous.comp_continuousOn ((inverse_rotation_continuous L v).comp
      continuous_fst.continuousOn fun _ h => h))

/-- The first Haar variable is proper almost everywhere. The second
enters only through the polynomial kernel. -/
theorem oriented_aestronglyMeasurable (v : (Dits n).E) :
    AEStronglyMeasurable (fun p : Mat3 × Mat3 => oriented L p.1 p.2 v) (L.μ.prod L.μ) := by
  let := L.uniform.1
  have h : ∀ᵐ p : Mat3 × Mat3 ∂L.μ.prod L.μ, p ∈ {p | spinFrame p.1} :=
    Measure.quasiMeasurePreserving_fst.ae L.uniform.2.1
  rw [← Measure.restrict_eq_self_of_ae_mem h]
  exact (oriented_continuous L v).aestronglyMeasurable
    (partnerSpinFrame_closed.measurableSet.preimage measurable_fst)

private theorem left_preserving {g : Mat3} (hg : spinFrame g) :
    MeasurePreserving (fun h : Mat3 => g * h) L.μ L.μ :=
  ⟨(continuous_const.mul continuous_id).measurable, L.uniform.2.2 g hg⟩

private theorem kernel_section_integral {g : Mat3} (hg : spinFrame g) :
    (∫ h, L.χ (g.transpose * h) ^ 2 ∂L.μ) = 1 := by
  let hm := left_preserving L (partnerSpinFrame_transpose hg)
  have hf : Continuous (fun h => L.χ h ^ 2) := (kernel_continuous L).pow 2
  rw [← integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable, hm.map_eq]
  exact L.norm

theorem relative_kernel_integrable :
    Integrable (fun p : Mat3 × Mat3 => L.χ (p.1.transpose * p.2) ^ 2) (L.μ.prod L.μ) := by
  let := L.uniform.1
  have hf := ((kernel_continuous L).comp relative_continuous).pow 2
  refine (integrable_prod_iff hf.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [L.uniform.2.1] with g hg
    exact (left_preserving L (partnerSpinFrame_transpose hg)).integrable_comp_of_integrable
      (orientation_integrable L.uniform ((kernel_continuous L).pow 2))
  · apply (integrable_const (1 : ℝ)).congr
    filter_upwards [L.uniform.2.1] with g hg
    change (1 : ℝ) = ∫ h, ‖L.χ (g.transpose * h) ^ 2‖ ∂L.μ
    simp_rw [Real.norm_of_nonneg (sq_nonneg (L.χ (g.transpose * _)))]
    exact (kernel_section_integral L hg).symm

theorem relative_kernel_integral :
    (∫ p : Mat3 × Mat3, L.χ (p.1.transpose * p.2) ^ 2 ∂L.μ.prod L.μ) = 1 := by
  let := L.uniform.1
  rw [integral_prod _ (relative_kernel_integrable L), ← show (∫ _ : Mat3, (1 : ℝ) ∂L.μ) = 1 by simp]
  apply integral_congr_ae
  filter_upwards [L.uniform.2.1] with g hg
  exact kernel_section_integral L hg

theorem oriented_norm_sq (g h : Mat3) (v : (Dits n).E) :
    ‖oriented L g h v‖ ^ 2 = L.χ (g.transpose * h) ^ 2 * ‖v‖ ^ 2 := by
  rw [oriented, norm_smul, L.enter.norm_map, (L.rotate g).symm.norm_map,
    mul_pow, Real.norm_eq_abs, sq_abs]

theorem oriented_memLp (v : (Dits n).E) :
    MemLp (fun p : Mat3 × Mat3 => oriented L p.1 p.2 v) 2 (L.μ.prod L.μ) := by
  apply (memLp_two_iff_integrable_sq_norm (oriented_aestronglyMeasurable L v)).2
  simp_rw [oriented_norm_sq L]
  exact (relative_kernel_integrable L).mul_const _

theorem oriented_norm_integral (v : (Dits n).E) :
    (∫ p : Mat3 × Mat3, ‖oriented L p.1 p.2 v‖ ^ 2 ∂L.μ.prod L.μ) = ‖v‖ ^ 2 := by
  simp_rw [oriented_norm_sq L]
  rw [integral_mul_const, relative_kernel_integral L, one_mul]

private theorem oriented_toLp_norm (v : (Dits n).E) :
    ‖(oriented_memLp L v).toLp (fun p : Mat3 × Mat3 => oriented L p.1 p.2 v)‖ = ‖v‖ := by
  let q : Lp (Dits m).E 2 (L.μ.prod L.μ) :=
    (oriented_memLp L v).toLp (fun p : Mat3 × Mat3 => oriented L p.1 p.2 v)
  have hh : ⟪q, q⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def]
    calc
      _ = ∫ p : Mat3 × Mat3, ((‖oriented L p.1 p.2 v‖ ^ 2 : ℝ) : ℂ) ∂L.μ.prod L.μ := by
        apply integral_congr_ae
        filter_upwards [(oriented_memLp L v).coeFn_toLp] with p hp
        change q p = oriented L p.1 p.2 v at hp
        rw [hp, ← inner_self_ofReal_re, inner_self_eq_norm_sq]
        rfl
      _ = _ := by rw [integral_complex_ofReal, oriented_norm_integral L v]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖q‖ ^ 2 = ‖v‖ ^ 2
  have hr := congrArg Complex.re hh
  change RCLike.re ⟪q, q⟫_ℂ = (((‖v‖ ^ 2 : ℝ) : ℂ).re) at hr
  simpa only [inner_self_eq_norm_sq, Complex.ofReal_re] using hr

/-- The coherent opening map into the two-frame Hilbert space. -/
def orientedIsometry : (Dits n).E →ₗᵢ[ℂ] Lp (Dits m).E 2 (L.μ.prod L.μ) where
  toFun v := (oriented_memLp L v).toLp (fun p => oriented L p.1 p.2 v)
  map_add' v w := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Eventually.of_forall (fun p => by simp [oriented, smul_add])
  map_smul' z v := by
    change _ = z • (oriented_memLp L v).toLp _
    rw [← MemLp.toLp_const_smul z (oriented_memLp L v)]
    apply MemLp.toLp_congr
    exact Eventually.of_forall (fun p => by simp [oriented, smul_comm (L.χ _) z])
  norm_map' := oriented_toLp_norm L

theorem orientedIsometry_ae (v : (Dits n).E) :
    orientedIsometry L v =ᵐ[L.μ.prod L.μ] fun p => oriented L p.1 p.2 v :=
  (oriented_memLp L v).coeFn_toLp

theorem oriented_left {a g h : Mat3} (ha : spinFrame a) (hg : spinFrame g) (v : (Dits n).E) :
    oriented L (a * g) (a * h) (L.rotate a v) = oriented L g h v := by
  have hrel : (a * g).transpose * (a * h) = g.transpose * h := by
    rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc a.transpose a h, ha.1, one_mul]
  rw [oriented, hrel, L.action a g ha hg, LinearIsometryEquiv.symm_trans]
  simp [oriented]

/-- Simultaneous left action on the frame pair, in the manuscript's
inverse-pullback convention. -/
theorem oriented_pullback {a g h : Mat3} (ha : spinFrame a) (hg : spinFrame g) (v : (Dits n).E) :
    oriented L (a.transpose * g) (a.transpose * h) v = oriented L g h (L.rotate a v) := by
  have hAt := partnerSpinFrame_transpose ha
  have he : a * a.transpose = 1 := by simpa only [Matrix.transpose_transpose] using hAt.1
  simpa only [← mul_assoc, he, one_mul] using
    (oriented_left L (h := a.transpose * h) ha (partnerSpinFrame_mul hAt hg) v).symm

/-- Pullback by the same spatial rotation on both Haar coordinates
preserves their product measure. -/
theorem simultaneousLeft_preserving {a : Mat3} (ha : spinFrame a) :
    MeasurePreserving (fun p : Mat3 × Mat3 => (a.transpose * p.1, a.transpose * p.2))
      (L.μ.prod L.μ) (L.μ.prod L.μ) := by
  let := L.uniform.1
  exact (left_preserving L (partnerSpinFrame_transpose ha)).prod
    (left_preserving L (partnerSpinFrame_transpose ha))

/-- Intertwining in the product Haar Hilbert space. -/
theorem orientedIsometry_intertwines {a : Mat3} (ha : spinFrame a) (v : (Dits n).E) :
    Lp.compMeasurePreserving (fun p : Mat3 × Mat3 => (a.transpose * p.1, a.transpose * p.2))
      (simultaneousLeft_preserving L ha) (orientedIsometry L v) =
        orientedIsometry L (L.rotate a v) := by
  let := L.uniform.1
  apply Lp.ext
  have hcoe := (simultaneousLeft_preserving L ha).quasiMeasurePreserving.ae_eq_comp
    (orientedIsometry_ae L v)
  have hg : ∀ᵐ p : Mat3 × Mat3 ∂L.μ.prod L.μ, spinFrame p.1 :=
    (measurePreserving_fst (μ := L.μ) (ν := L.μ)).quasiMeasurePreserving.ae L.uniform.2.1
  filter_upwards [Lp.coeFn_compMeasurePreserving (orientedIsometry L v)
    (simultaneousLeft_preserving L ha), hcoe, orientedIsometry_ae L (L.rotate a v), hg] with
      p hp hq hrot hframe
  exact hp.trans (hq.trans ((oriented_pullback L ha hframe v).trans hrot.symm))

end Oriented
end QG.Scalar.Microscopic.PhysicalOpeningFrames
