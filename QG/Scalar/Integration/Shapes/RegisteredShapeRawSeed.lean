import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningContinuation

/-! Haar measurability and a uniform proper-frame norm bound for the original partner seed. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical
open scoped Classical ComplexConjugate Topology

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic.PhysicalOpeningFrames (kernel_continuous)
open private signed_continuous from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningContinuation
open private partnerSpinFrame_closed from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorHaar
open private degree_continuous kernel_section_integral from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningFrames
open private orientation_integrable from QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningOrientation

set_option autoImplicit false

local instance : BorelSpace Mat3 := inferInstanceAs (BorelSpace (Axis → Axis → ℝ))
local instance : SecondCountableTopology Mat3 :=
  inferInstanceAs (SecondCountableTopology (Axis → Axis → ℝ))

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {gates : Gates F d}
    {m n : ℕ} {L : Canonical.BH.IdleLaw.Frames s n (dimension d m)}
    {D : PartnerFrame.Data s L.μ} {P : PartnerPorts.Data x H F d D}
    {S : Canonical.BH.OldSource.Sections x L} {Y : Walk x H gates}
    (A : PartnerEntry.Admission (QG.Scalar.Microscopic.physicalHistoryAxes P) S) (T : PartnerWalk.Data Y P)

private abbrev ProperFrame := {g : Mat3 // spinFrame g}

private theorem admission_continuous (a : PartnerFrame.Signs) (v : (Dits n).E) :
    Continuous (fun g : ProperFrame => A.rotate g.val a v) := by
  let B : (Dits n).E →L[ℂ] x.H.E := S.pre.toContinuousLinearMap
  have h (g : ProperFrame) : A.rotate g.val a v =
      B.adjoint ((QG.Scalar.Microscopic.physicalHistoryAxes P).full g.val a (B v)) := by
    change A.rotate g.val a v = B.adjoint ((QG.Scalar.Microscopic.physicalHistoryAxes P).full g.val a (S.pre v))
    rw [A.action g.val g.property a v]
    exact (DFunLike.congr_fun S.pre.adjoint_comp_self _).symm
  simp only [h]
  exact B.adjoint.continuous.comp (signed_continuous x a (B v))

private theorem inverseAdmission_ae (a : PartnerFrame.Signs) (v : (Dits n).E) :
    AEStronglyMeasurable (fun g : Mat3 => (A.rotate g a).symm v) L.μ := by
  have h : Continuous (fun g : ProperFrame => (A.rotate g.val a).symm v) := by
    let U (g : ProperFrame) : Unitary (Dits n) (Dits n) := A.rotate g.val a
    change Continuous (fun g => (U g).symm v)
    refine continuous_iff_continuousAt.mpr fun g => ?_
    let u := (U g).symm v
    have hf := ((admission_continuous A a u).continuousAt (x := g)).tendsto
    change Tendsto (fun k => U k u) (𝓝 g) (𝓝 (U g u)) at hf
    have hc : Tendsto (fun _ : ProperFrame => v) (𝓝 g) (𝓝 v) := tendsto_const_nhds
    have hd : Tendsto (fun k => dist v (U k u)) (𝓝 g) (𝓝 0) := by
      simpa only [u, LinearIsometryEquiv.apply_symm_apply, dist_self] using hc.dist hf
    change Tendsto (fun k => (U k).symm v) (𝓝 g) (𝓝 u)
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine hd.congr fun k => ?_
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (U k).isometry.dist_eq ((U k).symm v) u
  have hc : ContinuousOn (fun g : Mat3 => (A.rotate g a).symm v) {g | spinFrame g} :=
    continuousOn_iff_continuous_domRestrict.mpr h
  have hm := hc.aestronglyMeasurable (μ := L.μ) partnerSpinFrame_closed.measurableSet
  have he : L.μ.restrict {g | spinFrame g} = L.μ :=
    Measure.restrict_eq_self_of_ae_mem L.uniform.2.1
  rwa [he] at hm

private theorem partnerCoefficient_measurable (a : PartnerFrame.Signs) (k : D.Index) :
    StronglyMeasurable (fun g : Mat3 => D.partner L.χ g a k) := by
  let : IsProbabilityMeasure L.μ := L.uniform.1
  have h : Continuous (fun q : Mat3 × Mat3 =>
      conj (D.basis k.1 q.2) * L.χ (q.1.transpose * q.2)) :=
    (Complex.continuous_conj.comp ((degree_continuous (D.angular k.1)).comp continuous_snd)).mul
      (Complex.continuous_ofReal.comp
        ((kernel_continuous L).comp (continuous_fst.matrix_transpose.mul continuous_snd)))
  exact stronglyMeasurable_const.mul (h.stronglyMeasurable.integral_prod_right' (ν := L.μ))

/-- The original seed is strongly measurable almost everywhere for its entrance Haar measure. -/
theorem rawSeed_measurable (a : PartnerFrame.Signs) (j : Fin n) :
    AEStronglyMeasurable (fun g : Mat3 => PartnerEntry.seed A T g a (ket j)) L.μ := by
  unfold PartnerEntry.seed
  apply Finset.aestronglyMeasurable_fun_sum
  intro i _
  apply Finset.aestronglyMeasurable_fun_sum
  intro k _
  have hi : Continuous (fun v : (Dits n).E => L.enter v i) :=
    (PiLp.continuous_apply 2 _ i).comp L.enter.continuous
  have h := (hi.comp_aestronglyMeasurable (inverseAdmission_ae A a (ket j))).mul
    (partnerCoefficient_measurable (D := D) a k).aestronglyMeasurable
  simp only [div_eq_mul_inv]
  exact (h.mul aestronglyMeasurable_const).smul aestronglyMeasurable_const

private theorem partnerCoefficient_norm_le {g : Mat3} (hg : spinFrame g)
    (a : PartnerFrame.Signs) (k : D.Index) : ‖D.partner L.χ g a k‖ ≤ 1 := by
  let u := D.basis k.1
  let v (h : Mat3) := L.χ (g.transpose * h)
  have hu : Continuous u := degree_continuous (D.angular k.1)
  have hv : Continuous v := (kernel_continuous L).comp (continuous_const.mul continuous_id)
  have hU : (∫ h, ‖u h‖ ^ 2 ∂L.μ) = 1 := by
    have h := D.orthogonal k.1 k.1
    simp only [ite_true] at h
    have he (h : Mat3) : conj (u h) * u h = ((‖u h‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    simp_rw [show D.basis k.1 = u from rfl, he] at h
    exact_mod_cast (integral_complex_ofReal.symm.trans h)
  have hV : (∫ h, v h ^ 2 ∂L.μ) = 1 := kernel_section_integral L hg
  have hUI : Integrable (fun h => ‖u h‖ ^ 2) L.μ :=
    orientation_integrable L.uniform (hu.norm.pow 2)
  have hVI : Integrable (fun h => v h ^ 2) L.μ :=
    orientation_integrable L.uniform (hv.pow 2)
  have hprod : Integrable (fun h => ‖conj (u h) * (v h : ℂ)‖) L.μ :=
    orientation_integrable L.uniform
      ((Complex.continuous_conj.comp hu).mul (Complex.continuous_ofReal.comp hv)).norm
  have hInt : ‖∫ h, conj (u h) * (v h : ℂ) ∂L.μ‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ h, (‖u h‖ ^ 2 + v h ^ 2) / 2 ∂L.μ := by
        refine integral_mono hprod ((hUI.add hVI).div_const _) fun h => ?_
        simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [sq_nonneg (‖u h‖ - |v h|), sq_abs (v h)]
      _ = 1 := by rw [integral_div, integral_add hUI hVI, hU, hV]; norm_num
  have hchar : ‖PartnerFrame.character k.2 a‖ = 1 := by
    rcases k with ⟨k, ⟨k₁, k₂⟩⟩
    rcases a with ⟨a₁, a₂⟩
    cases k₁ <;> cases k₂ <;> cases a₁ <;> cases a₂ <;> simp [PartnerFrame.character]
  change ‖PartnerFrame.character k.2 a / 2 * ∫ h, conj (u h) * (v h : ℂ) ∂L.μ‖ ≤ 1
  rw [norm_mul, norm_div, hchar]
  norm_num
  linarith

/-- A uniform bound over proper frames for the seed on the supplied walk and admission. -/
theorem rawSeed_bound (a : PartnerFrame.Signs) (j : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, spinFrame g → ‖PartnerEntry.seed A T g a (ket j)‖ ≤ C := by
  refine ⟨(Fintype.card (Fin (dimension d m)) : ℝ) * (Fintype.card D.Index : ℝ) * ‖x.o‖,
    by positivity, ?_⟩
  intro g hg
  let u := L.enter ((A.rotate g a).symm (ket j))
  have hu : ‖u‖ = 1 := by
    rw [show u = L.enter ((A.rotate g a).symm (ket j)) from rfl,
      L.enter.norm_map, LinearIsometryEquiv.norm_map]
    exact (EuclideanSpace.basisFun _ ℂ).norm_eq_one j
  have hbody (i : Fin (dimension d m)) (k : D.Index) : ‖T.body m i (some k) x.o‖ ≤ ‖x.o‖ := by
    by_cases h : PartnerWalk.legal s m (some k)
    · exact (T.isometry m i (some k) h x.o).le
    · simp [T.invalid m i (some k) h]
  unfold PartnerEntry.seed
  calc
    _ ≤ ∑ i, ‖∑ k : D.Index, (u i * D.partner L.χ g a k / 2) • T.body m i (some k) x.o‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin (dimension d m), ∑ _ : D.Index, ‖x.o‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul, norm_div, norm_mul]
      have hi : ‖u i‖ ≤ 1 := (PiLp.norm_apply_le u i).trans hu.le
      have hk := partnerCoefficient_norm_le (D := D) hg a k
      have hmul : ‖u i‖ * ‖D.partner L.χ g a k‖ ≤ 1 :=
        (mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans (by simpa only [one_mul] using hk)
      refine (mul_le_mul (div_le_one_of_le₀ ?_ (by norm_num)) (hbody i k)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact hmul.trans (by norm_num)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
