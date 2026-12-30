import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertMap
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFibreCovariance
import QG.Boson.Actions
import QG.Boson.Boost

/-! Rest-fixing Lorentz transformations on the actual vacancy insertion. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped BigOperators InnerProductSpace ComplexConjugate ENNReal Classical

namespace QG.Scalar.Binding

private def vacancySpatialPart (A : Lorentz) : Space3 →ₗ[ℝ] Space3 :=
  (LinearMap.snd ℝ ℝ Space3).comp (A.L.toLinearMap.comp (LinearMap.inr ℝ ℝ Space3))

private theorem vacancyRest_time (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (x : Four) :
    (A.L x).1 = x.1 := by
  have h := A.metric (1, 0) x
  rw [hA] at h
  simpa [minkowski] using h

private theorem vacancyRest_spatial (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (x : Four) :
    (A.L x).2 = vacancySpatialPart A x.2 := by
  have h : x = x.1 • (1, 0) + (0, x.2) := by ext <;> simp
  conv_lhs => rw [h]
  rw [map_add, map_smul, hA]
  change x.1 • (0 : Space3) + (A.L (0, x.2)).2 = _
  rw [smul_zero, zero_add]
  rfl

private theorem vacancyInverse_rest (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    (QG.Boson.inverseBoost A).L (1, 0) = (1, 0) := by
  apply A.L.injective
  change A.L (A.L.symm (1, 0)) = A.L (1, 0)
  rw [A.L.apply_symm_apply, hA]

private theorem vacancyRest_momentum (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (k : Space3) : QG.Boson.momentumMap A k = vacancySpatialPart A k :=
  vacancyRest_spatial A hA (nullVec k)

/-- The spatial part of a proper Lorentz transformation fixing the time axis. -/
def vacancyLorentzRotation (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) : VacancyRotation := by
  let R : Space3 ≃ₗᵢ[ℝ] Space3 :=
    { toLinearEquiv :=
        { vacancySpatialPart A with
          invFun := vacancySpatialPart (QG.Boson.inverseBoost A)
          left_inv := fun k => by
            change vacancySpatialPart (QG.Boson.inverseBoost A) (vacancySpatialPart A k) = k
            rw [← vacancyRest_momentum A hA,
              ← vacancyRest_momentum _ (vacancyInverse_rest A hA), QG.Boson.momentum_inverse]
          right_inv := fun k => by
            change vacancySpatialPart A (vacancySpatialPart (QG.Boson.inverseBoost A) k) = k
            rw [← vacancyRest_momentum _ (vacancyInverse_rest A hA),
              ← vacancyRest_momentum A hA, QG.Boson.momentum_inverse_right] }
      norm_map' := fun k => by
        change ‖vacancySpatialPart A k‖ = ‖k‖
        rw [← vacancyRest_momentum A hA, ← QG.Boson.momentum_time_eq]
        exact vacancyRest_time A hA (nullVec k) }
  have hdiag : A.L.toLinearMap =
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (vacancySpatialPart A) := by
    apply LinearMap.ext
    intro x
    exact Prod.ext (vacancyRest_time A hA x) (vacancyRest_spatial A hA x)
  have hd := A.proper
  rw [hdiag, LinearMap.det_prodMap, LinearMap.det_id, one_mul] at hd
  exact ⟨R, hd⟩

theorem vacancyLorentzRotation_apply (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (x : Four) : A.L x = (x.1, (vacancyLorentzRotation A hA).val x.2) :=
  Prod.ext (vacancyRest_time A hA x) (vacancyRest_spatial A hA x)

theorem vacancyLorentzRotation_inverse_apply (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (x : Four) : A.L.symm x = (x.1, (vacancyLorentzRotation A hA).val.symm x.2) :=
  Prod.ext (vacancyRest_time _ (vacancyInverse_rest A hA) x)
    (vacancyRest_spatial _ (vacancyInverse_rest A hA) x)

/-- At nonzero momentum the scalar amplitude is pulled by the inverse spatial rotation. -/
theorem vacancyLorentzRotation_scalar (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (a : Amp) {k : Space3} (hk : k ≠ 0) :
    transformAmp A a k sc = a ((vacancyLorentzRotation A hA).val.symm k) sc := by
  unfold transformAmp
  rw [vacancyLorentzRotation_inverse_apply A hA]
  change (Real.sqrt (‖(vacancyLorentzRotation A hA).val.symm k‖ / ‖k‖) : ℂ) * _ = _
  rw [LinearIsometryEquiv.norm_map, div_self (norm_ne_zero_iff.mpr hk),
    Real.sqrt_one, Complex.ofReal_one, one_mul]
  rfl

private theorem vacancyLorentzRotation_inverse_scalar (A : Lorentz)
    (hA : A.L (1, 0) = (1, 0)) (a : Amp) {k : Space3} (hk : k ≠ 0) :
    transformAmp (QG.Boson.inverseBoost A) a k sc = a ((vacancyLorentzRotation A hA).val k) sc :=
  vacancyLorentzRotation_scalar (QG.Boson.inverseBoost A) (vacancyInverse_rest A hA) a hk

theorem vacancyIsometryTotals_measurePreserving (L : Space3 ≃ₗᵢ[ℝ] Space3) :
    MeasurePreserving (vacancyIsometryTotals L)
      (volume : Measure VacancyTotals) (volume : Measure VacancyTotals) :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod L.measurePreserving

@[simp] private theorem vacancyIsometryTotals_mem_region {I : Set ℝ} (L : Space3 ≃ₗᵢ[ℝ] Space3)
    (z : VacancyTotals) : vacancyIsometryTotals L z ∈ vacancyRegion I ↔ z ∈ vacancyRegion I := by
  simp [vacancyIsometryTotals, vacancyRegion]

section Coefficients
variable {I : Set ℝ}

private def vacancyCoefficientCompose (L : Space3 ≃ₗᵢ[ℝ] Space3) :
    vacancyCoefficients I →ₗᵢ[ℂ] vacancyCoefficients I := by
  let T : VacancyAmbient →ₗᵢ[ℂ] VacancyAmbient :=
    Lp.compMeasurePreservingₗᵢ ℂ (vacancyIsometryTotals L) (vacancyIsometryTotals_measurePreserving L)
  refine
    { toFun := fun f => ⟨T f.val, ?_⟩
      map_add' := fun f g => Subtype.ext (T.map_add f.val g.val)
      map_smul' := fun a f => Subtype.ext (T.map_smul a f.val)
      norm_map' := fun f => T.norm_map f.val }
  have hs : ∀ᵐ z ∂volume, z ∉ vacancyRegion I → f.val z = 0 := f.property
  filter_upwards [Lp.coeFn_compMeasurePreserving f.val (vacancyIsometryTotals_measurePreserving L),
    (vacancyIsometryTotals_measurePreserving L).quasiMeasurePreserving.ae hs] with z hz hw
  intro hn
  exact hz.trans (hw (fun h => hn ((vacancyIsometryTotals_mem_region L z).mp h)))

private theorem vacancyCoefficientCompose_ae (L : Space3 ≃ₗᵢ[ℝ] Space3) (f : vacancyCoefficients I) :
    (vacancyCoefficientCompose L f).val =ᵐ[volume] f.val ∘ vacancyIsometryTotals L :=
  Lp.coeFn_compMeasurePreserving f.val (vacancyIsometryTotals_measurePreserving L)

private theorem vacancyCoefficientCompose_inverse (L : Space3 ≃ₗᵢ[ℝ] Space3)
    (f : vacancyCoefficients I) :
    vacancyCoefficientCompose L.symm (vacancyCoefficientCompose L f) = f := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [vacancyCoefficientCompose_ae L.symm (vacancyCoefficientCompose L f),
    (vacancyIsometryTotals_measurePreserving L.symm).quasiMeasurePreserving.ae
      (vacancyCoefficientCompose_ae L f)] with z hz hw
  rw [hz]
  exact hw.trans (by simp [vacancyIsometryTotals])

/-- The unitary pull of Lebesgue coefficients by the inverse spatial rotation. -/
def vacancyCoefficientRotation (I : Set ℝ) (R : VacancyRotation) :
    vacancyCoefficients I ≃ₗᵢ[ℂ] vacancyCoefficients I where
  __ := vacancyCoefficientCompose R.val.symm
  invFun := vacancyCoefficientCompose R.val
  left_inv := vacancyCoefficientCompose_inverse R.val.symm
  right_inv := vacancyCoefficientCompose_inverse R.val

theorem vacancyCoefficientRotation_ae (R : VacancyRotation) (f : vacancyCoefficients I) :
    (vacancyCoefficientRotation I R f).val =ᵐ[volume]
      fun z => f.val (z.1, R.val.symm z.2) :=
  vacancyCoefficientCompose_ae R.val.symm f

theorem vacancyCoefficientRotation_rep_ae (R : VacancyRotation) (f : vacancyCoefficients I) :
    vacancyCoefficientRep (vacancyCoefficientRotation I R f) =ᵐ[volume]
      vacancyCoefficientRep f ∘ vacancyIsometryTotals R.val.symm := by
  filter_upwards [vacancyCoefficientRep_ae (vacancyCoefficientRotation I R f),
    vacancyCoefficientRotation_ae R f,
    (vacancyIsometryTotals_measurePreserving R.val.symm).quasiMeasurePreserving.ae
      (vacancyCoefficientRep_ae f)] with z hz hpull hrep
  exact hz.trans (hpull.trans hrep.symm)

end Coefficients

private theorem vacancyShape_isometry {n : ℕ} (L : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell n) :
    shape (vacancyShellIsometry L n k) = vacancyShellIsometry L n (shape k) := by
  have hc : centred (vacancyShellIsometry L n k) = vacancyShellIsometry L n (centred k) := by
    funext i
    simp only [centred, vacancyShellIsometry_apply, map_sub, map_smul, map_sum]
  funext i
  simp only [shape, hc, vacancyShellIsometry_apply, L.norm_map, map_smul]

private theorem vacancyPhysicalMass_rotate {c : Constants} {m : ℕ} [NeZero m]
    (R : VacancyRotation) {S : Set (Shell (m + 1))} (hS : MeasurableSet S)
    (hpre : vacancyShellIsometry R.val (m + 1) ⁻¹' S = S) (z : VacancyTotals) :
    (vacancyPhysicalDisintegration c m).atTotals (vacancyIsometryTotals R.val z) S =
      (vacancyPhysicalDisintegration c m).atTotals z S := by
  change vacancyMovingFibre c (z.1, R.val z.2) S = vacancyMovingFibre c z S
  rw [← vacancyMovingFibre_rotate c R z]
  change Measure.map (vacancyShellIsometry R.val (m + 1)) (vacancyMovingFibre c z) S = _
  rw [Measure.map_apply (vacancyShellIsometry R.val (m + 1)).continuous.measurable hS, hpre]

private theorem vacancyPhysicalCopyWave_rotate {c : Constants} {m : ℕ} [NeZero m]
    (R : VacancyRotation) {S T : Set (Shell (m + 1))} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hpreS : vacancyShellIsometry R.val (m + 1) ⁻¹' S = S)
    (hpreT : vacancyShellIsometry R.val (m + 1) ⁻¹' T = T)
    (f : VacancyTotals → ℂ) (k : Shell (m + 1)) :
    vacancyCopyWave (vacancyPhysicalDisintegration c m) S T f
        (vacancyShellIsometry R.val (m + 1) k) =
      vacancyCopyWave (vacancyPhysicalDisintegration c m) S T
        (f ∘ vacancyIsometryTotals R.val) k := by
  let D := vacancyPhysicalDisintegration c m
  let z := vacancyTotals c k
  let J := vacancyShellIsometry R.val (m + 1)
  have hside (U : Set (Shell (m + 1))) (hU : MeasurableSet U) (hpre : J ⁻¹' U = U) :
      U.indicator (fun _ => (2 : ℝ≥0∞)⁻¹ * (D.atTotals (vacancyIsometryTotals R.val z) U)⁻¹)
          (J k) =
        U.indicator (fun _ => (2 : ℝ≥0∞)⁻¹ * (D.atTotals z U)⁻¹) k := by
    rw [vacancyPhysicalMass_rotate R hU hpre z]
    have hk : J k ∈ U ↔ k ∈ U := by
      change k ∈ J ⁻¹' U ↔ k ∈ U
      rw [hpre]
    by_cases hm : k ∈ U
    · rw [Set.indicator_of_mem (hk.mpr hm), Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem (fun h => hm (hk.mp h)), Set.indicator_of_notMem hm]
  unfold vacancyCopyWave
  rw [vacancyTotals_isometry]
  let weight (v : VacancyTotals) (q : Shell (m + 1)) : ℝ≥0∞ :=
    S.indicator (fun _ => (2 : ℝ≥0∞)⁻¹ * (D.atTotals v S)⁻¹) q +
    T.indicator (fun _ => (2 : ℝ≥0∞)⁻¹ * (D.atTotals v T)⁻¹) q
  change (Real.sqrt (weight (vacancyIsometryTotals R.val z) (J k)).toReal : ℂ) *
      f (vacancyIsometryTotals R.val z) =
    (Real.sqrt (weight z k).toReal : ℂ) * f (vacancyIsometryTotals R.val z)
  simp only [weight, hside S hS hpreS, hside T hT hpreT]

/-- The normalized wave with pulled coefficients, evaluated on the rotated shell. -/
theorem VacancyOrbitFamily.physicalCopyWave_rotation_ae {c : Constants} {m : ℕ} [NeZero m]
    (O : VacancyOrbitFamily (m + 1)) (j : ℕ) (R : VacancyRotation) {I : Set ℝ}
    (f : vacancyCoefficients I) :
    (fun k => vacancyCopyWave (vacancyPhysicalDisintegration c m)
        (O.insertSupport j).side (O.insertSupport j).mate
        (vacancyCoefficientRep (vacancyCoefficientRotation I R f))
        (vacancyShellIsometry R.val (m + 1) k)) =ᵐ[volume]
      vacancyCopyWave (vacancyPhysicalDisintegration c m)
        (O.insertSupport j).side (O.insertSupport j).mate (vacancyCoefficientRep f) := by
  let P := O.insertSupport j
  let J := vacancyShellIsometry R.val (m + 1)
  let D := vacancyPhysicalDisintegration c m
  have hS : J ⁻¹' P.side = P.side := by
    ext k
    change shape (J k) ∈ (O.patch j).side ↔ shape k ∈ (O.patch j).side
    rw [vacancyShape_isometry]
    exact O.invariant j R (Equiv.refl _) (shape k)
  have hT : J ⁻¹' P.mate = P.mate := by
    ext k
    change shape (J k) ∈ (fun y : Shell (m + 1) => -y) '' (O.patch j).side ↔
      shape k ∈ (fun y : Shell (m + 1) => -y) '' (O.patch j).side
    rw [vacancyShape_isometry]
    exact O.mate_invariant j R (Equiv.refl _) (shape k)
  have hrep := (vacancyShellIsometry_measurePreserving R.val (m + 1)).quasiMeasurePreserving.ae
    ((vacancyTotals_quasiMeasurePreserving D).ae (vacancyCoefficientRotation_rep_ae R f))
  filter_upwards [hrep] with k hk
  rw [vacancyPhysicalCopyWave_rotate R P.sideMeasured P.mateMeasured hS hT]
  change vacancyCoefficientRep (vacancyCoefficientRotation I R f) (vacancyTotals c (J k)) =
    vacancyCoefficientRep f (vacancyIsometryTotals R.val.symm (vacancyTotals c (J k))) at hk
  rw [show vacancyTotals c (J k) = vacancyIsometryTotals R.val (vacancyTotals c k)
    from vacancyTotals_isometry c R.val k] at hk
  have hinv (z : VacancyTotals) :
      vacancyIsometryTotals R.val.symm (vacancyIsometryTotals R.val z) = z := by
    simp [vacancyIsometryTotals]
  rw [hinv] at hk
  simp only [vacancyCopyWave, Function.comp_apply, hk, P]

section ActualFock
variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)

private def vacancyRotationFockSectors : QG.Boson.Sectors H :=
  ⟨F.wave, F.valid, F.inner, F.full⟩

private theorem vacancyRotationFockExp_eq (a : Amp) (ha : Amplitude a) :
    (vacancyRotationFockSectors F).expVec a = F.expVec a := by
  apply (vacancyRotationFockSectors F).ext
  intro n
  exact ((vacancyRotationFockSectors F).exponential ha n).trans (F.exponential a ha n).symm

private theorem vacancyFock_boost_inverse_coherent (A : Lorentz) (a : Amp) (ha : Amplitude a) :
    F.boost A (F.expVec (transformAmp (QG.Boson.inverseBoost A) a)) = F.expVec a := by
  have hb := QG.Boson.transform_valid (QG.Boson.inverseBoost A) ha
  rw [F.helicity A _ hb]
  have hab : transformAmp A (transformAmp (QG.Boson.inverseBoost A) a) =ᵐ[volume] a := by
    exact QG.Boson.transform_inverse (QG.Boson.inverseBoost A) ha
  rw [← vacancyRotationFockExp_eq F _ (QG.Boson.transform_valid A hb),
    ← vacancyRotationFockExp_eq F a ha]
  exact (vacancyRotationFockSectors F).expVec_congr (QG.Boson.transform_valid A hb) ha hab

private theorem vacancyFock_scalar_coherent_pairing {n : ℕ} {v : H.E} {w : Shell n → ℂ}
    (hw : F.wave n v =ᵐ[volume] vacancyScalarSector w)
    (hzero : ∀ m, m ≠ n → F.wave m v =ᵐ[volume] 0) (a : Amp) (ha : Amplitude a) :
    ⟪F.expVec a, v⟫_ℂ =
      ∫ k, conj (exponentialSector a n k (vacancyScalarSpin n)) * w k := by
  rw [vacancyFock_pairing F (F.exponential a ha n) hw hzero]
  simp [sectorInner, vacancyScalarSector, mul_ite]

private theorem vacancyExponential_inverse_scalar_ae (A : Lorentz)
    (hA : A.L (1, 0) = (1, 0)) (a : Amp) (n : ℕ) :
    (fun k => exponentialSector (transformAmp (QG.Boson.inverseBoost A) a) n k (vacancyScalarSpin n))
      =ᵐ[volume] fun k => exponentialSector a n
        (vacancyShellIsometry (vacancyLorentzRotation A hA).val n k) (vacancyScalarSpin n) := by
  have hlegs : ∀ᵐ k : Shell n ∂volume, ∀ i, k i ≠ 0 :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => (volume : Measure Space3)) i).ae QG.Boson.ae_momentum_ne_zero
  filter_upwards [hlegs] with k hk
  simp only [exponentialSector, vacancyScalarSpin, vacancyShellIsometry_apply]
  congr 1
  exact Finset.prod_congr rfl fun i _ => vacancyLorentzRotation_inverse_scalar A hA a (hk i)

private theorem vacancyFock_boost_singleScalar (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    {n : ℕ} {u v : H.E} {w w' : Shell n → ℂ}
    (hu : F.wave n u =ᵐ[volume] vacancyScalarSector w)
    (hv : F.wave n v =ᵐ[volume] vacancyScalarSector w')
    (huzero : ∀ m, m ≠ n → F.wave m u =ᵐ[volume] 0)
    (hvzero : ∀ m, m ≠ n → F.wave m v =ᵐ[volume] 0)
    (hrot : (fun k => w' (vacancyShellIsometry (vacancyLorentzRotation A hA).val n k))
      =ᵐ[volume] w) :
    F.boost A u = v := by
  let R := (vacancyLorentzRotation A hA).val
  let J := vacancyShellIsometry R n
  apply QG.Recognition.eqByTotal (v := fun f : QG.Boson.ValidAmp => F.expVec f)
  · rw [QG.Recognition.totalSpan, QG.Boson.coherent_range]
    exact F.total
  · intro f
    let a : Amp := f
    let b := transformAmp (QG.Boson.inverseBoost A) a
    have ha : Amplitude a := f.property
    have hb : Amplitude b := QG.Boson.transform_valid _ ha
    let g := fun k => conj (exponentialSector a n k (vacancyScalarSpin n)) * w' k
    change ⟪F.expVec a, F.boost A u⟫_ℂ = ⟪F.expVec a, v⟫_ℂ
    calc
      ⟪F.expVec a, F.boost A u⟫_ℂ = ⟪F.boost A (F.expVec b), F.boost A u⟫_ℂ := by
        rw [vacancyFock_boost_inverse_coherent F A a ha]
      _ = ⟪F.expVec b, u⟫_ℂ := (F.boost A).inner_map_map _ _
      _ = ∫ k, conj (exponentialSector b n k (vacancyScalarSpin n)) * w k :=
        vacancyFock_scalar_coherent_pairing F hu huzero b hb
      _ = ∫ k, g (J k) := by
        apply integral_congr_ae
        filter_upwards [vacancyExponential_inverse_scalar_ae A hA a n, hrot] with k hk hr
        change exponentialSector b n k (vacancyScalarSpin n) =
          exponentialSector a n (J k) (vacancyScalarSpin n) at hk
        change w' (J k) = w k at hr
        simp only [g, hk, hr]
      _ = ∫ k, g k := (vacancyShellIsometry_measurePreserving R n).integral_comp
        J.toHomeomorph.toMeasurableEquiv.measurableEmbedding g
      _ = ⟪F.expVec a, v⟫_ℂ := (vacancyFock_scalar_coherent_pairing F hv hvzero a ha).symm

end ActualFock

/-- The realized Fock rotation intertwines the physical insertion and the
unitary inverse-momentum pull on coefficients. -/
theorem VacancyOrbitFamily.physicalInsert_rotation {m : ℕ} [NeZero m]
    (O : VacancyOrbitFamily (m + 1)) {c : Constants} (x : Realized c) (j : ℕ)
    {I : Set ℝ} (hI : MeasurableSet I) (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (f : vacancyCoefficients I) :
    x.F.boost A (O.physicalInsert x j hI f) =
      O.physicalInsert x j hI (vacancyCoefficientRotation I (vacancyLorentzRotation A hA) f) := by
  let R := vacancyLorentzRotation A hA
  let D := vacancyPhysicalDisintegration c m
  let P := O.insertSupport j
  let g := vacancyCoefficientRotation I R f
  exact vacancyFock_boost_singleScalar x.F A hA
    (P.insert_wave D x hI (O.insertSupport_mass c j I) f)
    (P.insert_wave D x hI (O.insertSupport_mass c j I) g)
    (O.physicalInsert_other x j hI f) (O.physicalInsert_other x j hI g)
    (O.physicalCopyWave_rotation_ae j R f)

end QG.Scalar.Binding
