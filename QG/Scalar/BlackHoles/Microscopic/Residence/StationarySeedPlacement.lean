import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryPlacedResidence
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningFrames
import QG.Canonical.BlackHoles.PartnerEntry

/-! The original angular partner seed provides a coherent placed
logical entrance on each proper frame and each sign. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ComplexConjugate Matrix Matrix.Norms.L2Operator Topology InnerProductSpace

namespace QG.Scalar.Microscopic.StationaryExterior

open StationaryFirstZeroTrace
open private Body from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorTerminalTail
open private jointInitial jointInitial_norm_sq from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorResidenceTransfer
open private partnerLoad from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPrefixLoad
open private degree_continuous kernel_section_integral from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningFrames
open private partnerFrameDegree_translate from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularAssembly
open private partnerVacancySO3_embedding from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorHaar

section AngularKernel

variable {s : IdleLaw.Setting} {n N : ℕ} (L : Canonical.BH.IdleLaw.Frames s n N) (D : PartnerFrame.Data s L.μ)

private def kernelCoefficient (g : Mat3) (j : Fin D.n) : ℂ :=
  ∫ h, conj (D.basis j h) * L.χ (g.transpose * h) ∂L.μ

private theorem character_square (a b : PartnerFrame.Signs) :
    PartnerFrame.character a b ^ 2 = 1 := by
  rcases a with ⟨a₁,a₂⟩
  rcases b with ⟨b₁,b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> norm_num [PartnerFrame.character]

private theorem character_norm (a b : PartnerFrame.Signs) :
    ‖PartnerFrame.character a b‖ = 1 := by
  have h := congrArg norm (character_square a b)
  rw [norm_pow, norm_one] at h
  nlinarith [norm_nonneg (PartnerFrame.character a b)]

private theorem kernel_expansion (g h : Mat3) (hh : spinFrame h) :
    (∑ j, kernelCoefficient L D g j * D.basis j h) = (L.χ (g.transpose * h) : ℂ) :=
  (D.complete _ (partnerFrameDegree_translate L.spectrum g.transpose) h hh).symm

private theorem character_gram (a b : PartnerFrame.Signs) :
    (∑ e : PartnerFrame.Signs, PartnerFrame.character e a * PartnerFrame.character e b) =
      if a = b then 4 else 0 := by
  rcases a with ⟨a₁,a₂⟩
  rcases b with ⟨b₁,b₂⟩
  simp only [PartnerFrame.Signs, Fintype.sum_prod_type, Fintype.sum_bool]
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> norm_num [PartnerFrame.character]

/-- The actual degree basis reconstructs the translated opening kernel
with its canonical two sign characters. -/
theorem physicalPartner_reproduce (g h : Mat3) (hh : spinFrame h) (a b : PartnerFrame.Signs) :
    (∑ j : D.Index, D.partner L.χ g a j * D.section j h b) =
      if a = b then 2 * (L.χ (g.transpose * h) : ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  have hs (j : Fin D.n) :
      (∑ e : PartnerFrame.Signs, D.partner L.χ g a (j,e) * D.section (j,e) h b) =
        (kernelCoefficient L D g j * D.basis j h / 2) *
          (∑ e : PartnerFrame.Signs, PartnerFrame.character e a * PartnerFrame.character e b) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    change (PartnerFrame.character e a / 2 * kernelCoefficient L D g j) *
      (D.basis j h * PartnerFrame.character e b) = _
    ring
  simp_rw [hs, character_gram]
  by_cases hEq : a = b
  · simp only [ite_eq_left hEq]
    rw [← Finset.sum_mul, ← Finset.sum_div, kernel_expansion L D g h hh]
    ring
  · simp [hEq]

private theorem kernel_gram (g : Mat3) (hg : spinFrame g) :
    ∑ j, ‖kernelCoefficient L D g j‖ ^ 2 = 1 := by
  let z := kernelCoefficient L D g
  let f (h : Mat3) := ∑ j, z j * D.basis j h
  have hGram (i j : Fin D.n) : Integrable (fun h => conj (D.basis i h) * D.basis j h) L.μ := by
    let f₀ : Mat3 → ℂ := fun h => conj (D.basis i h) * D.basis j h
    have hc : Continuous f₀ := (Complex.continuous_conj.comp (degree_continuous (D.angular i))).mul
      (degree_continuous (D.angular j))
    change Integrable f₀ L.μ
    rw [partnerUniformFrames_eq_map L.uniform]
    exact (integrable_map_measure hc.aestronglyMeasurable
      partnerVacancySO3_embedding.measurable.aemeasurable).mpr
      ((hc.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have hExpand (h : Mat3) :
      conj (f h) * f h =
        ∑ i, ∑ j, conj (z i) * conj (D.basis i h) * (z j * D.basis j h) := by
    simp only [f, map_sum, map_mul]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
  have hIntegral : (∫ h, conj (f h) * f h ∂L.μ) = ∑ j, conj (z j) * z j := by
    simp_rw [hExpand]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      have hm (j : Fin D.n) : Integrable
          (fun h => conj (z i) * conj (D.basis i h) * (z j * D.basis j h)) L.μ := by
        convert (hGram i j).const_mul (conj (z i) * z j) using 1
        ext h
        ring
      rw [integral_finsetSum _ (fun j _ => hm j)]
      calc
        _ = ∑ j, (conj (z i) * z j) * (if i = j then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← D.orthogonal i j, ← integral_const_mul]
          congr 1
          ext h
          ring
        _ = _ := by simp
    · intro i _
      apply integrable_finsetSum
      intro j _
      convert (hGram i j).const_mul (conj (z i) * z j) using 1
      ext h
      ring
  have hnorm : (∫ h, conj (f h) * f h ∂L.μ) = 1 := calc
    _ = ∫ h, ((L.χ (g.transpose * h) ^ 2 : ℝ) : ℂ) ∂L.μ := by
      apply integral_congr_ae
      filter_upwards [L.uniform.2.1] with h hh
      rw [show f h = _ from kernel_expansion L D g h hh, Complex.conj_ofReal, Complex.ofReal_pow, pow_two]
    _ = 1 := by rw [integral_complex_ofReal, kernel_section_integral L hg, Complex.ofReal_one]
  rw [hIntegral] at hnorm
  simpa only [Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.one_re] using congrArg Complex.re hnorm

/-- The original partner angular factor is normalized before the fixed
conversion from probability signs to counting signs. -/
theorem seed_partner_norm_sq {g : Mat3} (a : PartnerFrame.Signs) (hg : spinFrame g) :
    ∑ j : D.Index, ‖D.partner L.χ g a j‖ ^ 2 = 1 := by
  have hk := kernel_gram L D g hg
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ j, ‖kernelCoefficient L D g j‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      change (∑ b : PartnerFrame.Signs,
        ‖(PartnerFrame.character b a / 2) * kernelCoefficient L D g j‖ ^ 2) = _
      simp only [norm_mul, norm_div, character_norm, Complex.norm_two, mul_pow]
      simp [PartnerFrame.Signs]; ring
    _ = _ := hk


end AngularKernel

variable {s : IdleLaw.Setting} {n : ℕ}
  {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier} {d : Mesh s}
  {initial : ℕ} (root : UpperLevel (d := d) initial)
  {L' : Canonical.BH.IdleLaw.Frames s n (dimension d root.val)} {D : PartnerFrame.Data s L'.μ}
  {P' : PartnerPorts.Data x H F d D}
  {W : PartnerSplit.Data P'} {S : QG.Canonical.BH.OldSource.Sections x L'}
  (admission : PartnerEntry.Admission W S)

/-- Supply the admission using the old signed action on its original
sections. The angular reproduction is forced by the frame laws. -/
def physicalAdmission
    (rotate : Mat3 → PartnerFrame.Signs → Unitary (Dits n) (Dits n))
    (unsigned : ∀ g, spinFrame g → rotate g (false,false) = L'.rotate g)
    (action : ∀ g, spinFrame g → ∀ a v, W.full g a (S.pre v) = S.pre (rotate g a v)) :
    PartnerEntry.Admission W S :=
  ⟨rotate, unsigned, action, fun g h _ hh a b => physicalPartner_reproduce L' D g h hh a b⟩

/-- The coefficients of the original seed before the fixed
counting-sign factor `1/2`. -/
def seedCoefficients (g : Mat3) (a : PartnerFrame.Signs) (v : (Dits n).E)
    (j : D.Index) (i : Fin (dimension d root.val)) : ℂ :=
  L'.enter ((admission.rotate g a).symm v) i * D.partner L'.χ g a j

/-- The literal seed agrees with its original angular coefficients
and the original normalization on the installed transport. -/
theorem seed_eq_placedInitial
    (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P')
    (E : ExteriorFallbackMargins d)
    (hmargin : 3 * (P'.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
    (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
      ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))
    (g : Mat3) (a : PartnerFrame.Signs) (v : (Dits n).E) :
    PartnerEntry.seed admission (data G A K E hmargin decay) g a v =
      (1 / 2 : ℂ) • placedInitial (x := x) root (seedCoefficients root admission g a v) := by
  unfold PartnerEntry.seed placedInitial jointInitial partnerLoad seedCoefficients
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  change (_ : ℂ) • partnerBody x d D root.val i (some j) x.o = _
  congr 1
  ring

/-- The exact coefficient matrix gives an isometric placement of the
original entrance before probability-to-counting normalization. -/
def placedSeed {g : Mat3} (a : PartnerFrame.Signs) (hg : spinFrame g)
    (hroot : threshold s < mass s root.val) : Iso (Dits n) (Body (x := x) (d := d) (D := D)) :=
  { toFun := fun v => placedInitial (x := x) root (seedCoefficients root admission g a v)
    map_add' := fun u v => by
      simp only [placedInitial, jointInitial, seedCoefficients, partnerLoad, map_add,
        PiLp.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
    map_smul' := fun k u => by
      simp only [placedInitial, jointInitial, seedCoefficients, partnerLoad, map_smul,
        PiLp.smul_apply, Finset.smul_sum, smul_smul, smul_eq_mul, mul_assoc,
        RingHom.id_apply]
    norm_map' := fun v => by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change ‖placedInitial (x := x) root (seedCoefficients root admission g a v)‖ ^ 2 = ‖v‖ ^ 2
      rw [placedInitial, jointInitial_norm_sq (x := x) root hroot]
      simp only [seedCoefficients, norm_mul, mul_pow, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [seed_partner_norm_sq L' D a hg, mul_one, ← EuclideanSpace.norm_sq_eq,
        L'.enter.norm_map, (admission.rotate g a).symm.norm_map] }

theorem placedSeed_apply {g : Mat3} (a : PartnerFrame.Signs) (hg : spinFrame g)
    (hroot : threshold s < mass s root.val) (v : (Dits n).E) :
    placedSeed root admission a hg hroot v =
      placedInitial (x := x) root (seedCoefficients root admission g a v) := rfl


/-- The normalized literal seed is in the same initial body/partner
span as the original augmented walk. -/
theorem placedSeed_mem_initial
    (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P')
    (E : ExteriorFallbackMargins d)
    (hmargin : 3 * (P'.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
    (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
      ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))
    {g : Mat3} (a : PartnerFrame.Signs) (hg : spinFrame g)
    (hroot : threshold s < mass s root.val) (v : (Dits n).E) :
    placedSeed root admission a hg hroot v ∈
      PartnerComparison.initial (data G A K E hmargin decay) root.val := by
  let M : Submodule ℂ (partnerBodyHilbert x d D).E :=
    Submodule.span ℂ (Set.range fun p : Fin (dimension d root.val) × D.Index =>
      partnerBody x d D root.val p.1 (some p.2) x.o)
  change placedSeed root admission a hg hroot v ∈ M
  rw [placedSeed_apply, placedInitial, jointInitial]
  apply M.sum_mem
  intro j _
  unfold partnerLoad
  apply M.sum_mem
  intro i _
  exact M.smul_mem _ (Submodule.subset_span ⟨(i,j), rfl⟩)

end QG.Scalar.Microscopic.StationaryExterior
