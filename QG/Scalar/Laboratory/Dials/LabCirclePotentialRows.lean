import QG.Scalar.Laboratory.Dials.LabCircleFourierCompact
import QG.Scalar.Laboratory.Controls.LabVectorFourierPotential
import QG.Scalar.Laboratory.Dials.LabCircleResidual

/-! The exact residual rows of the physical addressed dial in Haar L². -/

noncomputable section
open AddCircle Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Laboratory
open ScalarModel Canonical.Timing
open ScalarModel.Lab (Ordinary Means Step Frequency ω)

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {t : List (ℝ × ℝ)}

open private clockFrequencyIndex from QG.Scalar.Laboratory.Dials.LabCircleWeight
open private vectorMonomial from QG.Scalar.Laboratory.Controls.LabVectorFourier

local instance labPotentialPositivePeriod : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩

def labCirclePotentialMap (C : Circle D S ε y g t) : C(AddCircle (16 : ℝ), Op x.H) :=
  ⟨liftIoc (16 : ℝ) (-8) C.B,
    liftIoc_continuous (C.periodic (-8)).symm (C.regular.1 0).continuous.continuousOn⟩

private theorem labCircleFourierCoeff_lift (F : ℝ → x.H.E) (n : ℤ) :
    fourierCoeff (liftIoc (16 : ℝ) (-8) F) n =
      fourierCoeffOn (show (-8 : ℝ) < 8 by norm_num) F n := by
  rw [fourierCoeff_eq_intervalIntegral _ _ (-8), fourierCoeffOn_eq_integral]
  have hT : (8 : ℝ) - (-8) = 16 := by norm_num
  rw [hT, show (-8 : ℝ) + 16 = 8 by norm_num]
  congr 1
  rw [intervalIntegral.integral_of_le (by norm_num : (-8 : ℝ) ≤ 8),
    intervalIntegral.integral_of_le (by norm_num : (-8 : ℝ) ≤ 8)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z hz
  have hz' : z ∈ Ioc (-8 : ℝ) (-8+16) := by rwa [show (-8 : ℝ) + 16 = 8 by norm_num]
  have hp := liftIoc_coe_apply (f := F) (p := (16 : ℝ)) hz'
  simpa only using congrArg (fun e : x.H.E => fourier (-n) (z : AddCircle (16 : ℝ)) • e) hp

private theorem labCircleFourier_coe {r : ℕ} (k : Frequency r) (z : ℝ) :
    fourier (clockFrequencyIndex k) (z : AddCircle (16 : ℝ)) = cis (ω k*z) := by
  rw [fourier_coe_apply, cis, ω]
  congr 1
  simp only [clockFrequencyIndex, Int.cast_sub, Int.cast_natCast]
  push_cast
  ring

private theorem labCircleFourier_neg_coe {r : ℕ} (k : Frequency r) (z : ℝ) :
    fourier (-(clockFrequencyIndex k)) (z : AddCircle (16 : ℝ)) = cis (-ω k*z) := by
  rw [fourier_coe_apply, cis, ω]
  congr 1
  simp only [clockFrequencyIndex, Int.cast_neg, Int.cast_sub, Int.cast_natCast]
  push_cast
  ring

private theorem labCircleFrequency_sum {r : ℕ} {E : Type*} [AddCommMonoid E] (f : ℤ → E) :
    (∑ k : Frequency r, f (clockFrequencyIndex k)) = ∑ n ∈ Finset.Icc (- (r : ℤ)) (r : ℤ), f n := by
  apply Finset.sum_bij (fun k _ => clockFrequencyIndex k)
  · intro k _
    have hk := k.isLt
    simp only [Finset.mem_Icc, clockFrequencyIndex]
    omega
  · intro k _ l _ h
    apply Fin.ext
    unfold clockFrequencyIndex at h
    omega
  · intro n hn
    have h := Finset.mem_Icc.mp hn
    have ha : 0 ≤ n + (r : ℤ) := by omega
    have hk : (n + (r : ℤ)).toNat < 2*r+1 := by omega
    refine ⟨⟨(n + (r : ℤ)).toNat, hk⟩, Finset.mem_univ _, ?_⟩
    unfold clockFrequencyIndex
    simp only [Int.toNat_of_nonneg ha]
    omega
  · intro k _
    rfl

private theorem labCircleFourierCut_ae (f : Lp x.H.E 2 (@haarAddCircle 16 _)) (r : ℕ) :
    labVectorFourierCut (Finset.Icc (-(r : ℤ)) (r : ℤ)) f =ᵐ[haarAddCircle]
      (fun z : AddCircle (16 : ℝ) =>
        ∑ k : Frequency r, fourier (clockFrequencyIndex k) z • fourierCoeff f (clockFrequencyIndex k)) := by
  let u (n : ℤ) : Lp x.H.E 2 (@haarAddCircle 16 _) :=
    labVectorFourierMode n (fourierCoeff f n)
  have hs : labVectorFourierCut (Finset.Icc (-(r : ℤ)) (r : ℤ)) f =
      ∑ k : Frequency r, u (clockFrequencyIndex k) :=
    (labVectorFourierCut_apply _ _).trans (labCircleFrequency_sum (r := r) u).symm
  rw [hs]
  have hPoint (k : Frequency r) :
      u (clockFrequencyIndex k) =ᵐ[haarAddCircle]
      (fun z : AddCircle (16 : ℝ) =>
        fourier (clockFrequencyIndex k) z • fourierCoeff f (clockFrequencyIndex k)) :=
    ContinuousMap.coeFn_toAEEqFun haarAddCircle
      (vectorMonomial (T := (16 : ℝ)) (clockFrequencyIndex k) (fourierCoeff f (clockFrequencyIndex k)))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun k : Frequency r => u (clockFrequencyIndex k)),
    ae_all_iff.mpr hPoint] with z hz hall
  simp only [Finset.sum_apply] at hz
  refine hz.trans (Finset.sum_congr rfl fun k _ => hall k)

private theorem labCircleLiftColumn_fourierLp {C : Circle D S ε y g t} (P : Trajectory C)
    (hS : 0 < S) {v : ℝ → x.H.E} (hv : Continuous v) (a : Icc (-S) (4*S))
    {r : ℕ} (k : Frequency r) :
    labCircleLiftColumn C k a (fun θ => P.U θ a (v θ)) =
      (4 / C.weight r) • fourierCoeff (labCircleProfileLp P hS hv a) (clockFrequencyIndex k) := by
  have h := labCircleLiftColumn_eq_fourierCoeffOn P hS a.property k v (fun _ => (1 : Op x.H))
  simp only [one_apply_eq_self] at h
  rw [← labCircleFourierCoeff_lift] at h
  rw [h]
  congr 1
  exact congrFun (fourierCoeff_congr_ae
    (ContinuousMap.coeFn_toAEEqFun haarAddCircle (labCircleProfileMap P hS hv a))).symm _

private theorem labCircleActualPotential_fourierLp {C : Circle D S ε y g t} (P : Trajectory C)
    (hS : 0 < S) {v : ℝ → x.H.E} (hv : Continuous v) (a : Icc (-S) (4*S))
    {r : ℕ} (k : Frequency r) :
    labCircleLiftColumn C k a (fun θ => C.B (a/S+θ) (P.U θ a (v θ))) =
      (4 / C.weight r) • fourierCoeff
        (labVectorPotential (labCirclePotentialMap C) (labCircleProfileLp P hS hv a))
        (clockFrequencyIndex k) := by
  rw [labCircleLiftColumn_eq_fourierCoeffOn P hS a.property k v C.B, ← labCircleFourierCoeff_lift]
  congr 1
  apply congrFun (fourierCoeff_congr_ae ?_)
  filter_upwards [labVectorPotential_apply_ae (labCirclePotentialMap C) (labCircleProfileLp P hS hv a),
    ContinuousMap.coeFn_toAEEqFun haarAddCircle (labCircleProfileMap P hS hv a)] with z hz hp
  change liftIoc (16 : ℝ) (-8) (fun q => C.B q (labCircleProfile P v a q)) z = _
  change labCircleProfileLp P hS hv a z = labCircleProfileMap P hS hv a z at hp
  rw [hz, hp]
  rfl

private theorem labCircleCompressedPotential_fourierLp (C : Circle D S ε y g t)
    {r : ℕ} (k : Frequency r) (Q : Op x.H) (f : Lp x.H.E 2 (@haarAddCircle 16 _)) :
    labCirclePotentialColumn C k
      (fun l => Q (fourierCoeff f (clockFrequencyIndex l))) =
      fourierCoeff (labVectorPotential (labCirclePotentialMap C)
        (Q.compLp (labVectorFourierCut (Finset.Icc (-(r : ℤ)) (r : ℤ)) f))) (clockFrequencyIndex k) := by
  let pf := labVectorFourierCut (Finset.Icc (-(r : ℤ)) (r : ℤ)) f
  let G (z : ℝ) := C.B z (∑ l : Frequency r, cis (ω l*z) • Q (fourierCoeff f (clockFrequencyIndex l)))
  have hPoint : labVectorPotential (labCirclePotentialMap C) (Q.compLp pf) =ᵐ[haarAddCircle]
      liftIoc (16 : ℝ) (-8) G := by
    filter_upwards [labCircleFourierCut_ae f r, Q.coeFn_compLp pf,
      labVectorPotential_apply_ae (labCirclePotentialMap C) (Q.compLp pf)] with z hz hQ hB
    rw [hB, hQ]
    change _ = G (equivIoc (16 : ℝ) (-8) z)
    change pf z = _ at hz
    rw [hz, map_sum]
    simp only [map_smul]
    change C.B (equivIoc (16 : ℝ) (-8) z) _ = _
    unfold G
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    congr 1
    rw [← labCircleFourier_coe, coe_equivIoc]
  rw [congrFun (fourierCoeff_congr_ae hPoint) _, labCircleFourierCoeff_lift,
    fourierCoeffOn_eq_integral]
  rw [show (8 : ℝ) - (-8) = 16 by norm_num]
  simp only [labCircleFourier_neg_coe, G, one_div, labCirclePotentialColumn]

private theorem labCirclePotentialColumn_smul (C : Circle D S ε y g t)
    {r : ℕ} (k : Frequency r) (a : ℝ) (v : Frequency r → x.H.E) :
    labCirclePotentialColumn C k (fun l => a • v l) = a • labCirclePotentialColumn C k v := by
  unfold labCirclePotentialColumn
  simp only [← Complex.coe_smul, smul_comm (cis _) (a : ℂ), ← Finset.smul_sum, map_smul]
  rw [intervalIntegral.integral_smul, smul_comm]

private theorem labCircleFourierCoeff_rows_le
    {r : ℕ} (B : DialBank x r) (hQ : ‖B.Q‖ ≤ 1) (s : Preset) (f : Lp x.H.E 2 (@haarAddCircle 16 _)) :
    ‖∑ k, B.V s k (fourierCoeff f (clockFrequencyIndex k))‖ ≤ ‖f‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), labDialColumns_norm_sq]
  let q := labVectorFourierModes_complete.linearIsometryEquiv f
  have hnorm := lp.hasSum_norm (p := 2) (by norm_num) q
  have hs : HasSum (fun n => ‖fourierCoeff f n‖ ^ 2) (‖f‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, q, labVectorFourierMode_coeff,
      LinearIsometryEquiv.norm_map] using hnorm
  calc
    _ ≤ ∑ k : Frequency r, ‖fourierCoeff f (clockFrequencyIndex k)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      exact ((B.Q).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hQ)
    _ ≤ _ := by
      rw [labCircleFrequency_sum (r := r) (fun n => ‖fourierCoeff f n‖ ^ 2), ← hs.tsum_eq]
      exact hs.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)

/-- The physical addressed residual costs only the two L² projections,
with the exact pulse normalization and the operator norm of the drive. -/
theorem labCircleColumnError_le {C : Circle D S ε y g t} (P : Trajectory C)
    (hS : 0 < S) {v : ℝ → x.H.E} (hv : Continuous v) (a : Icc (-S) (4*S))
    {r : ℕ} (B : DialBank x r) (hQ : ‖B.Q‖ ≤ 1) (s : Preset) (hWeight : 0 < C.weight r) :
    let f := labCircleProfileLp P hS hv a
    ‖∑ k, B.V s k (labCircleColumnError P B.Q a v k)‖ ≤
      (4 / C.weight r) * ‖labCirclePotentialMap C‖ *
        (‖f - B.Q.compLp f‖ + ‖f - labVectorFourierCut (Finset.Icc (-(r : ℤ)) (r : ℤ)) f‖) := by
  let f := labCircleProfileLp P hS hv a
  let m := labVectorPotential (labCirclePotentialMap C)
  let p := Finset.Icc (-(r : ℤ)) (r : ℤ)
  let R := m f - m (B.Q.compLp (labVectorFourierCut p f))
  let α := 4 / C.weight r
  have hα : 0 ≤ α := div_nonneg (by norm_num) hWeight.le
  have hRows (k : Frequency r) : labCircleColumnError P B.Q a v k =
      α • fourierCoeff R (clockFrequencyIndex k) := by
    unfold labCircleColumnError
    rw [labCircleActualPotential_fourierLp P hS hv a]
    have hQrow (l : Frequency r) : B.Q (labCircleLiftColumn C l a (fun θ => P.U θ a (v θ))) =
        α • B.Q (fourierCoeff f (clockFrequencyIndex l)) := by
      rw [labCircleLiftColumn_fourierLp P hS hv a, ← Complex.coe_smul, map_smul]
      rfl
    simp_rw [hQrow]
    rw [labCirclePotentialColumn_smul, labCircleCompressedPotential_fourierLp]
    change α • fourierCoeff (m f) (clockFrequencyIndex k) -
      α • fourierCoeff (m (B.Q.compLp (labVectorFourierCut p f))) (clockFrequencyIndex k) =
        α • fourierCoeff R (clockFrequencyIndex k)
    rw [← smul_sub]
    congr 1
    simp only [R, ← labVectorFourierMode_coeff, map_sub, lp.coeFn_sub, Pi.sub_apply]
  change ‖∑ k, B.V s k (labCircleColumnError P B.Q a v k)‖ ≤
    α * ‖labCirclePotentialMap C‖ *
      (‖f - B.Q.compLp f‖ + ‖f - labVectorFourierCut p f‖)
  simp_rw [hRows, ← Complex.coe_smul, map_smul]
  rw [← Finset.smul_sum, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hα
  exact (labCircleFourierCoeff_rows_le B hQ s R).trans
    (labVectorFourierPotential_error (labCirclePotentialMap C) B.Q hQ p f)

end QG.Scalar.Laboratory
