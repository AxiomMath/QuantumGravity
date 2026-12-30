import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAffine
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrent

/-! Canonical mode energies and their finite sums on the actual areal cut. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped BigOperators ENNReal Interval NNReal

namespace QG.Scalar.Measurements.Stations

open private modeEnergy from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore
open private affine_clock_integral from QG.Scalar.Measurements.Stations.MarkedRadius
open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b τ : ℝ} {z : Label} {χ : Test} {θ : Param}

def seedMasterAngular (positive : Bool) (j : ModeIndex) : ℝ :=
  let n := (order positive j : ℝ)
  n*(n+1)

def seedMasterModeEnergy (positive : Bool) (B : ℝ) (F : Profile) (j : ModeIndex) : ℝ :=
  (modeEnergy positive B F j).toReal

theorem seedMasterAngular_nonneg (positive : Bool) (j : ModeIndex) :
    0 ≤ seedMasterAngular positive j := by
  unfold seedMasterAngular
  positivity

theorem seedMasterModeEnergy_nonneg (positive : Bool) (B : ℝ) (F : Profile) (j : ModeIndex) :
    0 ≤ seedMasterModeEnergy positive B F j :=
  ENNReal.toReal_nonneg

theorem seedMasterModeEnergy_hasSum {positive : Bool} {B : ℝ} {F : Profile}
    (hF : energyDomain positive B F) :
    HasSum (seedMasterModeEnergy positive B F) (energyForm positive B F).toReal := by
  let E := modeEnergy positive B F
  have hTotal : (∑' j, E j) ≠ ⊤ := hF.2.2.ne
  have hFinite := ENNReal.ne_top_of_tsum_ne_top (f := E) hTotal
  change HasSum (fun j => (E j).toReal) (∑' j, E j).toReal
  rw [ENNReal.tsum_toReal_eq (f := E) hFinite]
  exact ENNReal.hasSum_toReal hTotal

private theorem seedMasterModeEnergy_eq_integral {positive : Bool} {B : ℝ} {F : Profile}
    (hF : energyDomain positive B F) (j : ModeIndex) :
    seedMasterModeEnergy positive B F j =
      ∫ t in Ioo 0 B, (deriv (F j) t)^2 + seedMasterAngular positive j*(F j t/t)^2 := by
  let g := fun t => (deriv (F j) t)^2 + seedMasterAngular positive j*(F j t/t)^2
  have hm : Measurable g :=
    ((measurable_deriv (F j)).pow_const 2).add
      (measurable_const.mul (((hF.1.1 j).1.div measurable_id).pow_const 2))
  have hg : 0 ≤ᵐ[volume.restrict (Ioo 0 B)] g :=
    Eventually.of_forall fun t => add_nonneg (sq_nonneg _)
      (mul_nonneg (seedMasterAngular_nonneg positive j) (sq_nonneg _))
  exact (integral_eq_lintegral_of_nonneg_ae hg hm.aestronglyMeasurable).symm

private theorem seedMaster_affineCutCoefficients (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {d : QuotientPoint → ℝ} {K : ℝ}
    (hV : ∀ p ∈ P.U ×ˢ P.S, P.fields.V p = p.2*d p)
    (hk : ∀ r ∈ Ioc 0 (P.realize hχ hz).rim, (P.realize hχ hz).k (0,r) ≤ K) :
    let D := P.realize hχ hz
    ∀ r ∈ Ioc 0 D.rim,
      (1 ≤ D.k (0,r) ∧ D.k (0,r) ≤ K) ∧
      (r ≤ D.affine r ∧ D.affine r ≤ K*r) ∧
      (1 ≤ d (0,r) ∧ d (0,r) ≤ K) := by
  intro D r hr
  have hLower := radial_clock_lower P hχ hz
  have hk₀ : 1 ≤ D.k (0,r) := (hLower r (Ioc_subset_Icc_self hr)).1
  have hK : 0 ≤ K := zero_le_one.trans (hk₀.trans (hk r hr))
  let Knn : ℝ≥0 := ⟨K,hK⟩
  have hUpper (s : ℝ) (hs : s ∈ Ioc 0 D.rim) : |D.k (0,s)| ≤ Knn := by
    rw [abs_of_nonneg (zero_le_one.trans (hLower s (Ioc_subset_Icc_self hs)).1)]
    exact hk s hs
  obtain ⟨hInt, hAffine⟩ := affine_clock_integral D (K := Knn) hUpper
    ⟨le_rfl,hr.1.le.trans hr.2⟩ (Ioc_subset_Icc_self hr) hr.1.le
  rw [D.ends.1, sub_zero] at hAffine
  have hAffineUpper : D.affine r ≤ K*r := by
    rw [← hAffine]
    calc
      _ ≤ ∫ s in 0..r, K := intervalIntegral.integral_mono_on_of_le_Ioo hr.1.le hInt
        intervalIntegrable_const fun s hs => hk s ⟨hs.1,hs.2.le.trans hr.2⟩
      _ = K*r := by simp [mul_comm]
  let V (s : ℝ) := P.fields.V (0,s)
  have hLift (s : ℝ) (hs : s ∈ Icc 0 r) : (0,s) ∈ P.U ×ˢ P.S :=
    ⟨P.zero_u,P.arc ⟨hs.1,hs.2.trans hr.2⟩⟩
  have hCont : ContinuousOn V (Icc 0 r) :=
    P.fields.smooth.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      hLift
  have hV' (s : ℝ) (hs : s ∈ Ioo 0 r) : HasDerivAt V (D.k (0,s)) s :=
    P.fields.radialEinstein (0,s) (hLift s (Ioo_subset_Icc_self hs)) hs.1
  have hVertex : V 0 = 0 := (P.fields.vertex 0 P.zero_u).2.2.2.2
  have hVint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le hCont hV' hInt
  rw [hVertex, sub_zero, hAffine] at hVint
  have hClockLower := (hLower r (Ioc_subset_Icc_self hr)).2
  have hSpeed : D.affine r = r*d (0,r) :=
    hVint.trans (hV (0,r) (hLift r ⟨hr.1.le,le_rfl⟩))
  refine ⟨⟨hk₀,hk r hr⟩,⟨hClockLower,hAffineUpper⟩,?_⟩
  rw [hSpeed] at hClockLower hAffineUpper
  exact ⟨(le_of_mul_le_mul_left (by simpa only [mul_one] using hClockLower) hr.1),
    le_of_mul_le_mul_left (by simpa only [mul_comm K r] using hAffineUpper) hr.1⟩

/-- The marked sums use the canonical angular weights and the physical
areal scalar current. Both constants are independent of the finite list. -/
theorem seedMaster_affineModes (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z)
    (d : QuotientPoint → ℝ) (hd : ContinuousOn d (P.U ×ˢ P.S))
    (hV : ∀ p ∈ P.U ×ˢ P.S, P.fields.V p = p.2*d p)
    {K : ℝ} (hk : ∀ r ∈ Ioc 0 (P.realize hχ hz).rim, (P.realize hχ hz).k (0,r) ≤ K)
    {ι : Type*} [Fintype ι] (j : ι → ModeIndex) (Y : ι → QuotientPoint → ℝ)
    {positive : Bool} {F : Profile} (hF : energyDomain positive (P.realize hχ hz).B F)
    (hRead : ∀ i r, r ∈ Ioc 0 (P.realize hχ hz).rim →
      F (j i) ((P.realize hχ hz).affine r) = Y i (0,r)) :
    let D := P.realize hχ hz
    let cut := ∫ r in (0 : ℝ)..D.rim,
      ∑ i, seedMasterEnergy d P.fields.k (seedMasterAngular positive (j i)) (Y i) (0,r)
    (∑ i, seedMasterModeEnergy positive D.B F (j i)) ≤ cut ∧
      cut ≤ (K^2 + 4*D.B^2)*(∑ i, seedMasterModeEnergy positive D.B F (j i)) := by
  classical
  intro D cut
  have hCoeff := seedMaster_affineCutCoefficients P hχ hz hV hk
  have hdm : AEMeasurable (fun r : ℝ => d (0,r)) (volume.restrict (Ioo 0 D.rim)) :=
    (hd.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hr => ⟨P.zero_u,P.arc (Ioo_subset_Icc_self hr)⟩)).aemeasurable measurableSet_Ioo
  let G (i : ι) (r : ℝ) :=
    seedMasterEnergy d P.fields.k (seedMasterAngular positive (j i)) (Y i) (0,r)
  let E (i : ι) := seedMasterModeEnergy positive D.B F (j i)
  let C := K^2 + 4*D.B^2
  have hSingle (i : ι) : IntervalIntegrable (G i) volume 0 D.rim ∧
      E i ≤ (∫ r in 0..D.rim, G i r) ∧ (∫ r in 0..D.rim, G i r) ≤ C*E i := by
    have hFin : modeEnergy positive D.B F (j i) < ⊤ :=
      (ENNReal.le_tsum (f := modeEnergy positive D.B F) (j i)).trans_lt hF.2.2
    have hRead' : EqOn (fun r => Y i (0,r)) (F (j i) ∘ D.affine) (Ioc 0 D.rim) :=
      fun r hr => (hRead i r hr).symm
    obtain ⟨hI,hl,hu⟩ := seedMaster_affineEnergy_integral D
      (seedMasterAngular_nonneg positive (j i)) (fun r hr => (hCoeff r hr).1)
      (fun r hr => (hCoeff r hr).2.1) (fun r hr => (hCoeff r hr).2.2)
      hdm (hF.2.1 (j i)) ((hF.1.1 (j i)).2 0 (by simp)) (hF.1.1 (j i)).1 hRead' hFin
    change IntegrableOn (G i) (Ioo 0 D.rim) at hI
    change (∫ t in Ioo 0 D.B, (deriv (F (j i)) t)^2 +
      seedMasterAngular positive (j i)*(F (j i) t/t)^2) ≤
      (∫ r in Ioo 0 D.rim, G i r) at hl
    change (∫ r in Ioo 0 D.rim, G i r) ≤ C *
      (∫ t in Ioo 0 D.B, (deriv (F (j i)) t)^2 +
        seedMasterAngular positive (j i)*(F (j i) t/t)^2) at hu
    have hrim : 0 ≤ D.rim := P.rim_pos.le
    rw [← seedMasterModeEnergy_eq_integral hF (j i)] at hl hu
    rw [intervalIntegral.integral_of_le hrim, integral_Ioc_eq_integral_Ioo]
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hrim).2 ?_,hl,hu⟩
    simpa only [IntegrableOn, restrict_Ioo_eq_restrict_Ioc] using hI
  have hSum : cut = ∑ i, ∫ r in 0..D.rim, G i r :=
    intervalIntegral.integral_finsetSum fun i _ => (hSingle i).1
  rw [hSum]
  refine ⟨Finset.sum_le_sum fun i _ => (hSingle i).2.1,?_⟩
  change (∑ i, ∫ r in 0..D.rim, G i r) ≤ C * ∑ i, E i
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (hSingle i).2.2

end QG.Scalar.Measurements.Stations
