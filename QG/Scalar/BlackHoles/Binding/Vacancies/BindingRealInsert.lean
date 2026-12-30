import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameEnergyLift
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceCoefficients
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyPatchBanks

/-! Real insertion by pairing a physical vacancy side with its reflected mate. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding

/-- The real normalization for two orthogonal copies of one vector. -/
def bindingRealWeight : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem bindingRealWeight_norm_sq : ‖bindingRealWeight‖ ^ 2 = 2⁻¹ := by
  rw [bindingRealWeight, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow, Real.sq_sqrt (by norm_num)]

section Pair

variable {K E : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (J : K ≃ₛₗᵢ[starRingEnd ℂ] K) (M : E ≃ₛₗᵢ[starRingEnd ℂ] E)
variable (S : K →ₗᵢ[ℂ] E) (hApart : ∀ v w, ⟪S v, M (S w)⟫_ℂ = 0)

include hApart in
/-- A side isometry and its orthogonal conjugate mate form one normalized linear isometry. -/
def bindingRealInsert : K →ₗᵢ[ℂ] E where
  toFun v := bindingRealWeight • (S v + M (S (J v)))
  map_add' v w := by
    simp only [map_add, ← smul_add]
    congr 1
    abel
  map_smul' a v := by
    simp only [RingHom.id_apply, map_smul, map_smulₛₗ, starRingEnd_self_apply, ← smul_add]
    exact smul_comm bindingRealWeight a _
  norm_map' v := by
    change ‖bindingRealWeight • (S v + M (S (J v)))‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hApart v (J v))
    simp only [← pow_two] at h
    rw [norm_smul, mul_pow, bindingRealWeight_norm_sq, h]
    simp only [LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]
    ring

theorem bindingRealInsert_apply (v : K) :
    bindingRealInsert J M S hApart v = bindingRealWeight • (S v + M (S (J v))) :=
  rfl

/-- The normalization is real and the two summands are exchanged by the involutions. -/
theorem bindingRealInsert_mate (hJ : Function.Involutive J) (hM : Function.Involutive M) (v : K) :
    M (bindingRealInsert J M S hApart v) = bindingRealInsert J M S hApart (J v) := by
  simp only [bindingRealInsert_apply, map_smulₛₗ, map_add]
  rw [show (starRingEnd ℂ) bindingRealWeight = bindingRealWeight from Complex.conj_ofReal _,
    hJ v, hM (S (J v)), add_comm]

/-- Lift an operator when the side intertwines both it and its mate conjugate. -/
theorem bindingRealInsert_intertwines (P Q : K → K) (A : E →ₗ[ℂ] E) (B : E → E)
    (hJ : Function.Semiconj J P Q) (hM : Function.Semiconj M B A)
    (hP : Function.Semiconj S P A) (hQ : Function.Semiconj S Q B) (v : K) :
    A (bindingRealInsert J M S hApart v) = bindingRealInsert J M S hApart (P v) := by
  rw [bindingRealInsert_apply, bindingRealInsert_apply, map_smul, map_add, hP v, hJ v,
    hQ (J v), hM (S (J v))]

end Pair

/-- The canonical Fock mate as an anti-linear isometric equivalence. -/
def bindingRealFockMate {H : Hilbert} {hbar : ℝ} {F : Fock H hbar} (T : Symmetries F) :
    H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E where
  toFun := T.mate
  invFun := T.mate
  left_inv := T.involutive
  right_inv := T.involutive
  map_add' v w := by
    apply ext_inner_left ℂ
    intro z
    obtain ⟨u, rfl⟩ := T.involutive.surjective z
    rw [inner_add_right, T.anti, T.anti, T.anti, inner_add_right, map_add]
  map_smul' a v := by
    apply ext_inner_left ℂ
    intro z
    obtain ⟨u, rfl⟩ := T.involutive.surjective z
    rw [inner_smul_right, T.anti, T.anti, inner_smul_right, map_mul]
  norm_map' v := by
    change ‖T.mate v‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), T.anti]
    exact Complex.conj_re _

@[simp] theorem bindingRealFockMate_apply {H : Hilbert} {hbar : ℝ}
    {F : Fock H hbar} (T : Symmetries F) (v : H.E) :
    bindingRealFockMate T v = T.mate v := rfl

namespace VacancyFrameFamily

section Insert

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ) {c : Constants} (x : Realized c)
variable {I : Set ℝ} (hI : MeasurableSet I) {b : ℝ} (hb : ∀ d ∈ I, d ≤ b)
variable (J : K ≃ₛₗᵢ[starRingEnd ℂ] K) (L : K →ₗᵢ[ℂ] VacancyFrameL2 I)

private abbrev sideInsert : VacancyFrameL2 I →ₗᵢ[ℂ] x.H.E :=
  let P := F.toVacancyOrbitFamily.insertSupport j
  F.frameFockInsert j x hI hb (Or.inl rfl : P.side = P.side ∨ P.side = P.mate)

private abbrev mateInsert : VacancyFrameL2 I →ₗᵢ[ℂ] x.H.E :=
  let P := F.toVacancyOrbitFamily.insertSupport j
  F.frameFockInsert j x hI hb (Or.inr rfl : P.mate = P.side ∨ P.mate = P.mate)

private theorem side_mate_apart (v w : K) :
    ⟪sideInsert F j x hI hb (L v),
      x.θ.boundary.symmetry.mate (sideInsert F j x hI hb (L w))⟫_ℂ = 0 := by
  rw [show x.θ.boundary.symmetry.mate (sideInsert F j x hI hb (L w)) =
    mateInsert F j x hI hb (vacancyFrameCoefficientMate hI (L w)) from
      F.frameFockInsert_mate j x hI hb (L w)]
  exact F.frameFockInsert_side_mate_orthogonal j x hI hb _ _

/-- Pair the framed physical side with its mate after applying the source involution. -/
def frameFockRealInsert : K →ₗᵢ[ℂ] x.H.E :=
  bindingRealInsert J (bindingRealFockMate x.θ.boundary.symmetry)
    ((sideInsert F j x hI hb).comp L) (side_mate_apart F j x hI hb L)

theorem frameFockRealInsert_apply (v : K) :
    F.frameFockRealInsert j x hI hb J L v =
      bindingRealWeight • (sideInsert F j x hI hb (L v) +
        mateInsert F j x hI hb (vacancyFrameCoefficientMate hI (L (J v)))) := by
  change bindingRealWeight • (sideInsert F j x hI hb (L v) +
    x.θ.boundary.symmetry.mate (sideInsert F j x hI hb (L (J v)))) = _
  rw [show x.θ.boundary.symmetry.mate (sideInsert F j x hI hb (L (J v))) =
    mateInsert F j x hI hb (vacancyFrameCoefficientMate hI (L (J v))) from
      F.frameFockInsert_mate j x hI hb (L (J v))]

/-- The actual Fock mate intertwines the supplied source involution. -/
theorem frameFockRealInsert_mate (hJ : Function.Involutive J) (v : K) :
    x.θ.boundary.symmetry.mate (F.frameFockRealInsert j x hI hb J L v) =
      F.frameFockRealInsert j x hI hb J L (J v) :=
  bindingRealInsert_mate J (bindingRealFockMate x.θ.boundary.symmetry)
    ((sideInsert F j x hI hb).comp L) (side_mate_apart F j x hI hb L)
    hJ x.θ.boundary.symmetry.involutive v

/-- The physical scalar sign is fixed by the parity of the occupied sector. -/
theorem frameFockRealInsert_sign (v : K) :
    x.θ.boundary.symmetry.sign (F.frameFockRealInsert j x hI hb J L v) =
      ((-1 : ℂ) ^ (m + 2)) • F.frameFockRealInsert j x hI hb J L v := by
  rw [frameFockRealInsert_apply, map_smul, map_add]
  rw [show x.θ.boundary.symmetry.sign (sideInsert F j x hI hb (L v)) =
    ((-1 : ℂ) ^ (m + 2)) • sideInsert F j x hI hb (L v) from
      F.frameFockInsert_sign j x hI hb (Or.inl rfl) (L v)]
  rw [show x.θ.boundary.symmetry.sign
    (mateInsert F j x hI hb (vacancyFrameCoefficientMate hI (L (J v)))) =
      ((-1 : ℂ) ^ (m + 2)) • mateInsert F j x hI hb
        (vacancyFrameCoefficientMate hI (L (J v))) from
      F.frameFockInsert_sign j x hI hb (Or.inr rfl) _]
  rw [← smul_add, smul_comm]

/-- A source sign with the matching scalar parity is intertwined exactly. -/
theorem frameFockRealInsert_sign_intertwines (P : K → K)
    (hP : ∀ v, P v = ((-1 : ℂ) ^ (m + 2)) • v) (v : K) :
    x.θ.boundary.symmetry.sign (F.frameFockRealInsert j x hI hb J L v) =
      F.frameFockRealInsert j x hI hb J L (P v) := by
  rw [frameFockRealInsert_sign, hP, map_smul]

end Insert

end VacancyFrameFamily

private theorem bindingReal_reads_pair {c : Constants} (x : Realized c)
    {I : Set ℝ} (hI : MeasurableSet I) (V : Vacancy x I) {u v : x.H.E}
    (hu : V.reads u) (hv : V.reads v) :
    V.reads (bindingRealWeight • (u + v)) := by
  let S := VacancyPatchBanks.readSubspace x V hI
  have h := VacancyPatchBanks.mem_readSubspace x V hI
  exact (h _).mp (S.smul_mem _ (S.add_mem ((h _).mpr hu) ((h _).mpr hv)))

/-- The real five-particle insertion has the complete canonical vacancy reads. -/
theorem vacancyFrameFockRealFive_reads {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {c : Constants} (x : Realized c) (j : ℕ) {I : Set ℝ} (hI : MeasurableSet I)
    {b : ℝ} (hb : ∀ d ∈ I, d ≤ b)
    (J : K ≃ₛₗᵢ[starRingEnd ℂ] K) (L : K →ₗᵢ[ℂ] VacancyFrameL2 I) (v : K) :
    (vacancyFramePatch x I j).reads (vacancyFrameFive.frameFockRealInsert j x hI hb J L v) := by
  rw [VacancyFrameFamily.frameFockRealInsert_apply]
  exact bindingReal_reads_pair x hI _
    (vacancyFrameFockFive_reads x j hI hb (Or.inl rfl) _)
    (vacancyFrameFockFive_reads x j hI hb (Or.inr rfl) _)

/-- The real six-particle insertion has the complete canonical vacancy reads. -/
theorem vacancyFrameFockRealSix_reads {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {c : Constants} (x : Realized c) (j : ℕ) {I : Set ℝ} (hI : MeasurableSet I)
    {b : ℝ} (hb : ∀ d ∈ I, d ≤ b)
    (J : K ≃ₛₗᵢ[starRingEnd ℂ] K) (L : K →ₗᵢ[ℂ] VacancyFrameL2 I) (v : K) :
    (vacancyFramePatch x I j).reads (vacancyFrameSix.frameFockRealInsert j x hI hb J L v) := by
  rw [VacancyFrameFamily.frameFockRealInsert_apply]
  exact bindingReal_reads_pair x hI _
    (vacancyFrameFockSix_reads x j hI hb (Or.inl rfl) _)
    (vacancyFrameFockSix_reads x j hI hb (Or.inr rfl) _)

open private vacancyFrameCoefficientMate_ae vacancyFrameReflection_reference_preserving
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameFockMate
open private vacancyFrameCoefficientRotation_ae vacancyFrameRotation_reference_preserving
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameFockRotation

private theorem bindingReal_cut_congr {I : Set ℝ} {A B : Set VacancyTotals} (h : A = B)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (f : VacancyFrameL2 I) :
    vacancyFrameCoefficientCut hA f = vacancyFrameCoefficientCut hB f := by
  subst B
  rfl

private theorem bindingReal_cut_mate {I : Set ℝ} (hI : MeasurableSet I)
    {A : Set VacancyTotals} (hA : MeasurableSet A) (f : VacancyFrameL2 I) :
    vacancyFrameCoefficientCut hA (vacancyFrameCoefficientMate hI f) =
      vacancyFrameCoefficientMate hI
        (vacancyFrameCoefficientCut (vacancyReflectTotals_measurePreserving.measurable hA) f) := by
  have hDouble : vacancyReflectTotals ⁻¹' (vacancyReflectTotals ⁻¹' A) = A := by
    ext z
    change vacancyReflectTotals (vacancyReflectTotals z) ∈ A ↔ z ∈ A
    rw [vacancyReflectTotals_involutive]
  exact (bindingReal_cut_congr hDouble _ hA _).symm.trans
    (vacancyFrameCoefficientMate_cut hI (vacancyReflectTotals_measurePreserving.measurable hA) f).symm

private theorem bindingReal_rotation_reflection (R : VacancyRotation) (z : VacancyFrameCoordinates) :
    (vacancyFrameRotation R).symm (vacancyFrameReflection.symm z) =
      vacancyFrameReflection.symm ((vacancyFrameRotation R).symm z) := by
  let h := vacancySpatialRotationMatrix R
  change ((z.1.1, R.val.symm (-z.1.2)), h⁻¹ * (z.2 * vacancyFrameHalfTurn⁻¹)) =
    ((z.1.1, -(R.val.symm z.1.2)), (h⁻¹ * z.2) * vacancyFrameHalfTurn⁻¹)
  rw [map_neg, mul_assoc]

/-- Simultaneous physical rotation commutes with conjugate reflection of the framed coefficient. -/
theorem vacancyFrameCoefficientMate_rotation {I : Set ℝ} (hI : MeasurableSet I)
    (R : VacancyRotation) (f : VacancyFrameL2 I) :
    vacancyFrameCoefficientMate hI (vacancyFrameCoefficientRotation hI R f) =
      vacancyFrameCoefficientRotation hI R (vacancyFrameCoefficientMate hI f) := by
  let e := vacancyFrameRotation R
  let m := vacancyFrameReflection
  have hM := (vacancyFrameReflection_reference_preserving I hI).symm.quasiMeasurePreserving.ae
    (vacancyFrameCoefficientRotation_ae hI R f)
  have hR := (vacancyFrameRotation_reference_preserving I hI R).symm.quasiMeasurePreserving.ae
    (vacancyFrameCoefficientMate_ae hI f)
  apply Lp.ext
  filter_upwards [vacancyFrameCoefficientMate_ae hI (vacancyFrameCoefficientRotation hI R f),
    vacancyFrameCoefficientRotation_ae hI R (vacancyFrameCoefficientMate hI f), hM, hR]
    with z hLeft hRight hAtM hAtR
  change vacancyFrameCoefficientRotation hI R f (m.symm z) = f (e.symm (m.symm z)) at hAtM
  change vacancyFrameCoefficientMate hI f (e.symm z) = conj (f (m.symm (e.symm z))) at hAtR
  rw [hLeft, hRight]
  change conj (vacancyFrameCoefficientRotation hI R f (m.symm z)) =
    vacancyFrameCoefficientMate hI f (e.symm z)
  rw [hAtM, hAtR, bindingReal_rotation_reflection R]

private theorem bindingReal_scale_cancel (c : Constants) :
    (c.length / c.hbar) * (c.hbar / c.length) = 1 := by
  have hL : c.length ≠ 0 := (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)).ne'
  have hH : c.hbar ≠ 0 := c.quantum.ne'
  field_simp

private theorem bindingReal_physicalMomentum_charge (c : Constants) (z : VacancyTotals) :
    BindingSourceCoefficients.physicalMomentum c (vacancyChargeCoordinates c z) = z.2 := by
  change (c.length / c.hbar) • ((c.hbar / c.length) • z.2) = z.2
  rw [smul_smul, bindingReal_scale_cancel, one_smul]

private theorem bindingReal_momentum_preimage (c : Constants) (A : Set Space3) :
    vacancyChargeCoordinates c ⁻¹' (BindingSourceCoefficients.physicalMomentum c ⁻¹' A) =
      Prod.snd ⁻¹' A := by
  ext z
  change BindingSourceCoefficients.physicalMomentum c (vacancyChargeCoordinates c z) ∈ A ↔ z.2 ∈ A
  rw [bindingReal_physicalMomentum_charge]

private theorem bindingReal_energy_preimage (c : Constants) (U : Set ℝ) :
    vacancyChargeCoordinates c ⁻¹' (Prod.fst ⁻¹' ((fun e : ℝ => (c.length / c.hbar) * e) ⁻¹' U)) =
      Prod.fst ⁻¹' U := by
  ext z
  change (c.length / c.hbar) * ((c.hbar / c.length) * z.1) ∈ U ↔ z.1 ∈ U
  rw [← mul_assoc, bindingReal_scale_cancel, one_mul]

namespace VacancyFrameFamily

section Covariance

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ) {c : Constants} (x : Realized c)
variable {I : Set ℝ} (hI : MeasurableSet I) {b : ℝ} (hb : ∀ d ∈ I, d ≤ b)
variable (J : K ≃ₛₗᵢ[starRingEnd ℂ] K) (L : K →ₗᵢ[ℂ] VacancyFrameL2 I)

/-- A physical charge cut is preserved when the input supplies both the cut and its reflection. -/
theorem frameFockRealInsert_chargeCut {B : Set Four} (hB : MeasurableSet B)
    (P Q : K → K) (hJP : ∀ v, J (P v) = Q (J v))
    (hP : ∀ v, L (P v) = vacancyFrameCoefficientCut (vacancyChargeCoordinates_measurable c hB) (L v))
    (hQ : ∀ v, L (Q v) = vacancyFrameCoefficientCut
      (vacancyReflectTotals_measurePreserving.measurable (vacancyChargeCoordinates_measurable c hB)) (L v))
    (v : K) :
    x.F.charge.P B (F.frameFockRealInsert j x hI hb J L v) =
      F.frameFockRealInsert j x hI hb J L (P v) := by
  rw [frameFockRealInsert_apply, frameFockRealInsert_apply, map_smul, map_add]
  have hs : x.F.charge.P B (sideInsert F j x hI hb (L v)) = sideInsert F j x hI hb (L (P v)) := by
    rw [hP]
    exact (F.frameFockInsert_intertwines j x hI hb (Or.inl rfl) hB (L v)).symm
  have hm : x.F.charge.P B (mateInsert F j x hI hb (vacancyFrameCoefficientMate hI (L (J v)))) =
      mateInsert F j x hI hb (vacancyFrameCoefficientMate hI (L (J (P v)))) := by
    rw [hJP, hQ, ← bindingReal_cut_mate]
    exact (F.frameFockInsert_intertwines j x hI hb (Or.inr rfl) hB _).symm
  rw [hs, hm]

/-- The exact momentum-mask law in the physical momentum units of the input. -/
theorem frameFockRealInsert_momentumCut {A : Set Space3} (hA : MeasurableSet A)
    (P Q : K → K) (hJP : ∀ v, J (P v) = Q (J v))
    (hP : ∀ v, L (P v) = vacancyFrameCoefficientCut (measurable_snd hA) (L v))
    (hQ : ∀ v, L (Q v) = vacancyFrameCoefficientCut
      (measurable_snd ((measurable_neg : Measurable fun p : Space3 => -p) hA)) (L v))
    (v : K) :
    BindingSourceCoefficients.momentumCut x.F A (F.frameFockRealInsert j x hI hb J L v) =
      F.frameFockRealInsert j x hI hb J L (P v) := by
  let B := BindingSourceCoefficients.physicalMomentum c ⁻¹' A
  have hB : MeasurableSet B := ((measurable_const_smul (c.length / c.hbar)).comp measurable_snd) hA
  apply F.frameFockRealInsert_chargeCut j x hI hb J L hB P Q hJP
  · intro w
    exact (hP w).trans (bindingReal_cut_congr (bindingReal_momentum_preimage c A).symm _ _ _)
  · intro w
    refine (hQ w).trans (bindingReal_cut_congr ?_ _ _ _)
    exact congrArg (fun D => vacancyReflectTotals ⁻¹' D) (bindingReal_momentum_preimage c A).symm

/-- The actual Fock energy cut on the scaled physical bin agrees with the input cut. -/
theorem frameFockRealInsert_energyCut {U : Set ℝ} (hU : MeasurableSet U)
    (P : K → K) (hJP : Function.Commute J P)
    (hP : ∀ v, L (P v) = vacancyFrameCoefficientCut (measurable_fst hU) (L v)) (v : K) :
    x.F.energy.P ((fun e : ℝ => (c.length / c.hbar) * e) ⁻¹' U)
        (F.frameFockRealInsert j x hI hb J L v) =
      F.frameFockRealInsert j x hI hb J L (P v) := by
  let D := (fun e : ℝ => (c.length / c.hbar) * e) ⁻¹' U
  have hD : MeasurableSet D := (measurable_const.mul measurable_id) hU
  change x.F.energy.P D _ = _
  rw [x.F.totalEnergy D hD]
  apply F.frameFockRealInsert_chargeCut j x hI hb J L (measurable_fst hD) P P hJP
  · intro w
    exact (hP w).trans (bindingReal_cut_congr (bindingReal_energy_preimage c U).symm _ _ _)
  · intro w
    refine (hP w).trans (bindingReal_cut_congr ?_ _ _ _)
    exact congrArg (fun D => vacancyReflectTotals ⁻¹' D) (bindingReal_energy_preimage c U).symm

/-- If the supplied side coefficient is supported in the bin, the real insertion is supported there. -/
theorem frameFockRealInsert_energyBin {U : Set ℝ} (hU : MeasurableSet U)
    (hSupport : ∀ v, vacancyFrameCoefficientCut (measurable_fst hU) (L v) = L v) (v : K) :
    x.F.energy.P ((fun e : ℝ => (c.length / c.hbar) * e) ⁻¹' U)
        (F.frameFockRealInsert j x hI hb J L v) = F.frameFockRealInsert j x hI hb J L v :=
  F.frameFockRealInsert_energyCut j x hI hb J L hU id (fun _ => rfl)
    (fun w => (hSupport w).symm) v

omit L in
/-- The normalized product profile gives exact support in the designated Fock energy bin. -/
theorem frameFockRealInsert_energyLift_bin {U : Set ℝ} {r : ℝ}
    (hU : MeasurableSet U) (hBound : Bornology.IsBounded U) (hPos : 0 < volume U)
    (hRegion : U ×ˢ Metric.ball (0 : Space3) r ⊆ vacancyRegion I)
    (C : K →ₗᵢ[ℂ] VacancyMomentumFrameL2 r) (v : K) :
    let L := (vacancyFrameEnergyLift hU hBound hPos hRegion).comp C
    x.F.energy.P ((fun e : ℝ => (c.length / c.hbar) * e) ⁻¹' U)
        (F.frameFockRealInsert j x hI hb J L v) = F.frameFockRealInsert j x hI hb J L v :=
  F.frameFockRealInsert_energyBin j x hI hb J _ hU
    (fun w => vacancyFrameEnergyLift_energyCut hU hBound hPos hRegion (C w)) v

/-- The actual rest-Lorentz rotation intertwines the input rotation on both reflected sides. -/
theorem frameFockRealInsert_rotation (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (P : K → K) (hJP : Function.Commute J P)
    (hP : ∀ v, L (P v) = vacancyFrameCoefficientRotation hI (vacancyLorentzRotation A hA) (L v))
    (v : K) :
    x.F.boost A (F.frameFockRealInsert j x hI hb J L v) =
      F.frameFockRealInsert j x hI hb J L (P v) := by
  rw [frameFockRealInsert_apply, frameFockRealInsert_apply, map_smul, map_add]
  have hs : x.F.boost A (sideInsert F j x hI hb (L v)) = sideInsert F j x hI hb (L (P v)) := by
    rw [hP]
    exact F.frameFockInsert_rotation j x hI hb (Or.inl rfl) A hA (L v)
  have hm : x.F.boost A (mateInsert F j x hI hb (vacancyFrameCoefficientMate hI (L (J v)))) =
      mateInsert F j x hI hb (vacancyFrameCoefficientMate hI (L (J (P v)))) := by
    rw [hJP, hP, vacancyFrameCoefficientMate_rotation]
    exact F.frameFockInsert_rotation j x hI hb (Or.inr rfl) A hA _
  rw [hs, hm]

end Covariance

end VacancyFrameFamily

end QG.Scalar.Binding
