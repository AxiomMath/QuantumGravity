import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertMap
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFibreCovariance
import QG.Boson.Mate
import QG.Boson.Coordinates

/-! The actual Fock mate and scalar sign on the vacancy insertion. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped BigOperators InnerProductSpace ComplexConjugate Classical

namespace QG.Scalar.Binding

theorem vacancyReflectTotals_measurePreserving :
    MeasurePreserving vacancyReflectTotals
      (volume : Measure VacancyTotals) (volume : Measure VacancyTotals) :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure Space3))

@[simp] theorem vacancyReflectTotals_involutive (z : VacancyTotals) :
    vacancyReflectTotals (vacancyReflectTotals z) = z := by
  simp [vacancyReflectTotals]

@[simp] theorem vacancyReflectTotals_mem_region {I : Set ℝ} (z : VacancyTotals) :
    vacancyReflectTotals z ∈ vacancyRegion I ↔ z ∈ vacancyRegion I := by
  simp [vacancyReflectTotals, vacancyRegion]

section Coefficients

variable {I : Set ℝ}

private def coefficientMateRep (f : vacancyCoefficients I) : VacancyTotals → ℂ :=
  fun z => conj (f.val (vacancyReflectTotals z))

private theorem coefficientMateRep_memLp (f : vacancyCoefficients I) :
    MemLp (coefficientMateRep f) 2 volume :=
  ((Lp.memLp f.val).comp_measurePreserving vacancyReflectTotals_measurePreserving).star

private def coefficientMateVector (f : vacancyCoefficients I) : vacancyCoefficients I := by
  refine ⟨(coefficientMateRep_memLp f).toLp (coefficientMateRep f), ?_⟩
  have hsupport : ∀ᵐ z ∂volume, z ∉ vacancyRegion I → f.val z = 0 := f.property
  filter_upwards [(coefficientMateRep_memLp f).coeFn_toLp,
    vacancyReflectTotals_measurePreserving.quasiMeasurePreserving.ae hsupport] with z hz hs
  intro h
  simp only [hz, coefficientMateRep, hs (fun h' => h ((vacancyReflectTotals_mem_region z).1 h')), map_zero]

private theorem coefficientMateVector_ae (f : vacancyCoefficients I) :
    (coefficientMateVector f).val =ᵐ[volume] fun z => conj (f.val (vacancyReflectTotals z)) :=
  (coefficientMateRep_memLp f).coeFn_toLp

private theorem coefficientMateVector_sq (f : vacancyCoefficients I) :
    coefficientMateVector (coefficientMateVector f) = f := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [coefficientMateVector_ae (coefficientMateVector f),
    vacancyReflectTotals_measurePreserving.quasiMeasurePreserving.ae (coefficientMateVector_ae f)]
    with z hz hw
  simp only [hz, hw, vacancyReflectTotals_involutive, starRingEnd_self_apply]

private theorem coefficientMateVector_add (f g : vacancyCoefficients I) :
    coefficientMateVector (f + g) = coefficientMateVector f + coefficientMateVector g := by
  apply Subtype.ext
  apply Lp.ext
  have hsource := vacancyReflectTotals_measurePreserving.quasiMeasurePreserving.ae
    (Lp.coeFn_add f.val g.val)
  filter_upwards [coefficientMateVector_ae (f + g), coefficientMateVector_ae f,
    coefficientMateVector_ae g, Lp.coeFn_add (coefficientMateVector f).val
      (coefficientMateVector g).val, hsource] with z hfg hf hg hadd hin
  change (coefficientMateVector f + coefficientMateVector g).val z = _ at hadd
  rw [hfg, hadd]
  change conj ((f + g).val (vacancyReflectTotals z)) =
    (coefficientMateVector f).val z + (coefficientMateVector g).val z
  change (f + g).val (vacancyReflectTotals z) = f.val (vacancyReflectTotals z) +
      g.val (vacancyReflectTotals z) at hin
  rw [hin, map_add, hf, hg]

private theorem coefficientMateVector_smul (a : ℂ) (f : vacancyCoefficients I) :
    coefficientMateVector (a • f) = conj a • coefficientMateVector f := by
  apply Subtype.ext
  apply Lp.ext
  have hsource := vacancyReflectTotals_measurePreserving.quasiMeasurePreserving.ae
    (Lp.coeFn_smul a f.val)
  filter_upwards [coefficientMateVector_ae (a • f), coefficientMateVector_ae f,
    Lp.coeFn_smul (conj a) (coefficientMateVector f).val, hsource] with z haf hf hsmul hin
  change (conj a • coefficientMateVector f).val z = _ at hsmul
  rw [haf, hsmul]
  change conj ((a • f).val (vacancyReflectTotals z)) =
    conj a * (coefficientMateVector f).val z
  change (a • f).val (vacancyReflectTotals z) = a * f.val (vacancyReflectTotals z) at hin
  rw [hin, map_mul, hf]

private theorem coefficientMateVector_norm (f : vacancyCoefficients I) :
    ‖coefficientMateVector f‖ = ‖f‖ := by
  change ‖(coefficientMateRep_memLp f).toLp (coefficientMateRep f)‖ = ‖f.val‖
  rw [Lp.norm_toLp, Lp.norm_def]
  change (eLpNorm (conj (f.val ∘ vacancyReflectTotals)) 2 volume).toReal = _
  rw [eLpNorm_conj, eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f.val)
    vacancyReflectTotals_measurePreserving]

/-- Conjugate momentum reflection is an anti-linear isometric involution
on all Lebesgue coefficients in each physical strip and cone. -/
def vacancyCoefficientMate (I : Set ℝ) :
    vacancyCoefficients I ≃ₛₗᵢ[starRingEnd ℂ] vacancyCoefficients I where
  toFun := coefficientMateVector
  invFun := coefficientMateVector
  left_inv := coefficientMateVector_sq
  right_inv := coefficientMateVector_sq
  map_add' := coefficientMateVector_add
  map_smul' := coefficientMateVector_smul
  norm_map' := coefficientMateVector_norm

theorem vacancyCoefficientMate_ae (f : vacancyCoefficients I) :
    (vacancyCoefficientMate I f).val =ᵐ[volume] fun z => conj (f.val (vacancyReflectTotals z)) :=
  coefficientMateVector_ae f

theorem vacancyCoefficientMate_rep_ae (f : vacancyCoefficients I) :
    vacancyCoefficientRep (vacancyCoefficientMate I f) =ᵐ[volume]
      fun z => conj (vacancyCoefficientRep f (vacancyReflectTotals z)) := by
  filter_upwards [vacancyCoefficientRep_ae (vacancyCoefficientMate I f),
    vacancyCoefficientMate_ae f,
    vacancyReflectTotals_measurePreserving.quasiMeasurePreserving.ae (vacancyCoefficientRep_ae f)]
    with z hz hmate hrep
  rw [hz, hmate, hrep]

end Coefficients

private theorem vacancyShape_neg {n : ℕ} (k : Shell n) : shape (-k) = -shape k := by
  have hc : centred (-k) = -centred k := by
    funext i
    simp only [centred, Pi.neg_apply, Finset.sum_neg_distrib, smul_neg]
    abel
  unfold shape
  rw [hc]
  funext i
  simp only [Pi.neg_apply, norm_neg, smul_neg]

private theorem vacancyOrbitMate_support {n : ℕ} (O : VacancyOrbitFamily n) (j : ℕ) :
    (O.insertSupport j).mate = (fun k : Shell n => -k) '' (O.insertSupport j).side := by
  ext k
  change shape k ∈ (fun y : Shell n => -y) '' (O.patch j).side ↔
    k ∈ (fun q : Shell n => -q) '' (shape ⁻¹' (O.patch j).side)
  constructor
  · rintro ⟨y, hy, he⟩
    refine ⟨-k, ?_, neg_neg k⟩
    change shape (-k) ∈ (O.patch j).side
    rwa [vacancyShape_neg, ← he, neg_neg]
  · rintro ⟨q, hq, rfl⟩
    exact ⟨shape q, hq, (vacancyShape_neg q).symm⟩

/-- The physical two-sided wave intertwines the coefficient mate without
a symmetry assumption on the input coefficient. -/
theorem vacancyPhysicalCopyWave_mate {c : Constants} {m : ℕ} [NeZero m]
    {S : Set (Shell (m + 1))} (hS : MeasurableSet S) (f : VacancyTotals → ℂ)
    (k : Shell (m + 1)) :
    vacancyCopyWave (vacancyPhysicalDisintegration c m) S ((fun q : Shell (m + 1) => -q) '' S)
        (fun z => conj (f (vacancyReflectTotals z))) k =
      conj (vacancyCopyWave (vacancyPhysicalDisintegration c m) S ((fun q : Shell (m + 1) => -q) '' S)
        f (-k)) := by
  let W := vacancyCopyWave (vacancyPhysicalDisintegration c m) S ((fun q : Shell (m + 1) => -q) '' S)
  have hfactor (g : VacancyTotals → ℂ) (q : Shell (m + 1)) :
      W g q = W 1 q * g (vacancyTotals c q) := by
    simp [W, vacancyCopyWave]
  have href : W 1 (-k) = conj (W 1 k) :=
    vacancyPhysicalCopyWave_reflect hS (f := 1) (fun _ => by simp) k
  change W (fun z => conj (f (vacancyReflectTotals z))) k = conj (W f (-k))
  rw [hfactor _ k, hfactor f (-k), href, vacancyTotals_neg, map_mul, starRingEnd_self_apply]

section ActualFock

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)

private def symmetryFockSectors : QG.Boson.Sectors H :=
  ⟨F.wave, F.valid, F.inner, F.full⟩

private theorem eqByFockCoherentPairing {v w : H.E}
    (h : ∀ f, Amplitude f → ⟪F.expVec f, v⟫_ℂ = ⟪F.expVec f, w⟫_ℂ) : v = w := by
  apply QG.Recognition.eqByTotal (v := fun f : QG.Boson.ValidAmp => F.expVec f)
  · rw [QG.Recognition.totalSpan, QG.Boson.coherent_range]
    exact F.total
  · exact fun f => h f f.property

private theorem symmetryFockExpVec_eq (f : Amp) (hf : Amplitude f) :
    (symmetryFockSectors F).expVec f = F.expVec f := by
  apply (symmetryFockSectors F).ext
  intro n
  exact ((symmetryFockSectors F).exponential hf n).trans (F.exponential f hf n).symm

private theorem symmetryFockMate_eq (T : Symmetries F) (v : H.E) :
    T.mate v = (symmetryFockSectors F).mate v := by
  let S := symmetryFockSectors F
  apply eqByFockCoherentPairing F
  intro f hf
  have hMate : S.mate (F.expVec f) = F.expVec (realMate f) := by
    rw [← symmetryFockExpVec_eq F f hf, ← symmetryFockExpVec_eq F _ (QG.Boson.mate_valid hf)]
    exact S.onMate f hf
  have h1 := T.anti (T.mate (F.expVec f)) v
  have h2 := S.anti (S.mate (F.expVec f)) v
  rw [T.involutive, T.onMate f hf] at h1
  rw [S.mate_sq, hMate] at h2
  exact h1.trans h2.symm

/-- The realized Fock mate has the conjugate-reflected sector formula. -/
theorem vacancyFock_wave_mate (T : Symmetries F) (v : H.E) (n : ℕ) :
    F.wave n (T.mate v) =ᵐ[volume] QG.Boson.mateSector (F.wave n v) := by
  rw [symmetryFockMate_eq F T v]
  exact (symmetryFockSectors F).wave_mate v n

private theorem vacancyFock_coherent_single_pairing {n : ℕ} {v : H.E} {w : Sector n}
    (hw : F.wave n v =ᵐ[volume] w)
    (hzero : ∀ m, m ≠ n → F.wave m v =ᵐ[volume] 0)
    (f : Amp) (hf : Amplitude f) :
    ⟪F.expVec f, v⟫_ℂ = sectorInner (exponentialSector f n) w := by
  rw [← (F.inner (F.expVec f) v).tsum_eq]
  rw [tsum_eq_single n, QG.Boson.sectorInner_congr (F.exponential f hf n) hw]
  intro m hm
  rw [QG.Boson.sectorInner_congr EventuallyEq.rfl (hzero m hm)]
  simp [sectorInner]

private theorem vacancySign_scalar_pairing {n : ℕ} (a : Amp) (w : Shell n → ℂ) :
    sectorInner (exponentialSector (signAmp a) n) (vacancyScalarSector w) =
      (-1 : ℂ) ^ n * sectorInner (exponentialSector a n) (vacancyScalarSector w) := by
  let σ₀ : Spins n := fun _ => sc
  have hw (k : Shell n) (σ : Spins n) :
      vacancyScalarSector w k σ = if σ = σ₀ then w k else 0 := rfl
  have hσ (k : Shell n) :
      exponentialSector (signAmp a) n k σ₀ = (-1 : ℂ) ^ n * exponentialSector a n k σ₀ := by
    simp only [σ₀, signAmp, ite_true, exponentialSector]
    have hprod : (∏ i : Fin n, -a (k i) sc) = ∏ i : Fin n, (-1 : ℂ) * a (k i) sc :=
      Finset.prod_congr rfl fun _ _ => (neg_one_mul _).symm
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_div_assoc]
  rw [sectorInner, sectorInner, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  simp_rw [hw]
  rw [Finset.sum_eq_single σ₀, Finset.sum_eq_single σ₀]
  · rw [ite_eq_left rfl, hσ, map_mul, map_pow, map_neg, map_one, mul_assoc]
  all_goals
    simp +contextual

/-- The actual scalar sign acts by the occupation parity on every
single-sector all-scalar vector. -/
theorem vacancyFock_sign_singleScalar (T : Symmetries F) {n : ℕ} {v : H.E} {w : Shell n → ℂ}
    (hw : F.wave n v =ᵐ[volume] vacancyScalarSector w)
    (hzero : ∀ m, m ≠ n → F.wave m v =ᵐ[volume] 0) :
    T.sign v = ((-1 : ℂ) ^ n) • v := by
  apply eqByFockCoherentPairing F
  intro a ha
  have hs : T.sign (F.expVec (signAmp a)) = F.expVec a := by
    rw [T.onSign _ (QG.Boson.sign_valid ha), QG.Boson.sign_involutive a]
  calc
    ⟪F.expVec a, T.sign v⟫_ℂ = ⟪T.sign (F.expVec (signAmp a)), T.sign v⟫_ℂ := by rw [hs]
    _ = ⟪F.expVec (signAmp a), v⟫_ℂ := T.sign.inner_map_map _ _
    _ = (-1 : ℂ) ^ n * ⟪F.expVec a, v⟫_ℂ := by
      rw [vacancyFock_coherent_single_pairing F hw hzero _ (QG.Boson.sign_valid ha),
        vacancyFock_coherent_single_pairing F hw hzero _ ha, vacancySign_scalar_pairing]
    _ = ⟪F.expVec a, ((-1 : ℂ) ^ n) • v⟫_ℂ := (inner_smul_right _ _ _).symm

end ActualFock

namespace VacancyOrbitFamily

variable {m : ℕ} [NeZero m] (O : VacancyOrbitFamily (m + 1))
variable {c : Constants} (x : Realized c) (j : ℕ) {I : Set ℝ} (hI : MeasurableSet I)

private theorem physicalInsert_scalar_wave (f : vacancyCoefficients I) :
    x.F.wave (m + 1) (O.physicalInsert x j hI f) =ᵐ[volume]
      vacancyScalarSector (vacancyCopyWave (vacancyPhysicalDisintegration c m)
        (O.insertSupport j).side (O.insertSupport j).mate (vacancyCoefficientRep f)) :=
  (O.insertSupport j).insert_wave (vacancyPhysicalDisintegration c m) x hI
    (O.insertSupport_mass c j I) f

/-- The boundary mate intertwines the physical orbit insertion and the
anti-linear momentum reflection on the full coefficient subspace. -/
theorem physicalInsert_mate (f : vacancyCoefficients I) :
    x.θ.boundary.symmetry.mate (O.physicalInsert x j hI f) =
      O.physicalInsert x j hI (vacancyCoefficientMate I f) := by
  let T := x.θ.boundary.symmetry
  let D := vacancyPhysicalDisintegration c m
  apply (symmetryFockSectors x.F).ext
  intro n
  change x.F.wave n (T.mate (O.physicalInsert x j hI f)) =ᵐ[volume]
    x.F.wave n (O.physicalInsert x j hI (vacancyCoefficientMate I f))
  have hm := vacancyFock_wave_mate x.F T (O.physicalInsert x j hI f) n
  by_cases hn : n = m + 1
  · subst n
    have hmate := hm.trans (QG.Boson.mateSector_congr (O.physicalInsert_scalar_wave x j hI f))
    have hrep := (vacancyTotals_quasiMeasurePreserving D).ae (vacancyCoefficientMate_rep_ae f)
    filter_upwards [hmate, O.physicalInsert_scalar_wave x j hI (vacancyCoefficientMate I f), hrep]
      with k hleft hright h
    rw [hleft, hright, vacancyOrbitMate_support O j]
    funext σ
    change conj (if σ = (fun _ => sc) then _ else 0) = if σ = (fun _ => sc) then _ else 0
    by_cases hσ : σ = fun _ => sc
    · rw [ite_eq_left hσ, ite_eq_left hσ, ← vacancyPhysicalCopyWave_mate (O.insertSupport j).sideMeasured]
      change vacancyCoefficientRep (vacancyCoefficientMate I f) (vacancyTotals c k) =
        conj (vacancyCoefficientRep f (vacancyReflectTotals (vacancyTotals c k))) at h
      simp only [vacancyCopyWave, h]
    · simp only [ite_eq_right hσ, map_zero]
  · have hmate := hm.trans (QG.Boson.mateSector_congr (O.physicalInsert_other x j hI f n hn))
    filter_upwards [hmate, O.physicalInsert_other x j hI (vacancyCoefficientMate I f) n hn]
      with k hleft hright
    rw [hleft, hright]
    funext σ
    exact map_zero (starRingEnd ℂ)

/-- The boundary scalar sign of a physical orbit insertion is precisely
the parity of its all-scalar occupation. -/
theorem physicalInsert_sign (f : vacancyCoefficients I) :
    x.θ.boundary.symmetry.sign (O.physicalInsert x j hI f) =
      ((-1 : ℂ) ^ (m + 1)) • O.physicalInsert x j hI f :=
  vacancyFock_sign_singleScalar x.F x.θ.boundary.symmetry
    (O.physicalInsert_scalar_wave x j hI f) (O.physicalInsert_other x j hI f)

end VacancyOrbitFamily

end QG.Scalar.Binding
