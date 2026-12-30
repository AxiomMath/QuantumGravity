import QG.Scalar.Measurements.Stations.Ward.StationWardSignals
import QG.Scalar.Measurements.Stations.Ward.StationWardLoad
import QG.Scalar.Measurements.Stations.Ward.StationWardMasterLoad
import QG.Scalar.Measurements.Stations.Waves.StationWaveProbePair
import QG.Scalar.Measurements.Stations.Waves.StationWavePolynomialPair
import QG.Scalar.Measurements.Stations.Waves.StationWaveSignal

/-! Signed finite-list Ward readings as the two loaded spacetime integrals. -/

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Classical ContDiff InnerProductSpace Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}
  {u v : QuotientPoint → ℝ}

theorem StationRankCone.WardSignals.list {C : StationRankCone D B θ u v H}
    {T : ℝ} {ψ : QuotientPoint → ℝ} {F : Tangent} {K : StationWardColumns}
    (sig : C.WardSignals T ψ F K) (ht : 0 < T) (hb : T < b)
    (cut : StationWaveWindow 0 T b ψ)
    (S : Finset (ModeIndex × ℤ)) (x : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ))
    (hx : ∀ i, StationWaveAnnular (x i))
    (w : ModeIndex → QuotientPoint → ℂ)
    (hw : ∀ j t, ⇑(stationWavePolynomial T (stationWaveFrequencies S j)
      (fun n => x (j,n)) t) =ᵐ[volume] fun r => w j (t,r))
    {f : Amp} (hf : Annular f) {Z : ModeIndex → QuotientPoint → ℝ} (hz : C.MasterRead f Z) :
    let X := ∑ i ∈ S, K i (x i)
    let Y := ∑ i ∈ S, K (i.1,-i.2) (stationWaveConj (x i))
    let z := ampLp (F.direct f)
    (⟪z,X+Y⟫_ℂ).im =
      (∑ j ∈ S.image Prod.fst, ∫ t in (0:ℝ)..T, ∫ r in (0:ℝ)..b,
        Z j (t,r) * stationWaveLoad ψ (Complex.re ∘ w j) (t,r)) ∧
    (⟪z,-Complex.I • (X-Y)⟫_ℂ).im =
      (∑ j ∈ S.image Prod.fst, ∫ t in (0:ℝ)..T, ∫ r in (0:ℝ)..b,
        Z j (t,r) * stationWaveLoad ψ (Complex.im ∘ w j) (t,r)) := by
  classical
  intro X Y z
  have path (j : ModeIndex) : ∃ P : ℝ → Lp ℝ 2 (volume : Measure ℝ),
      Continuous P ∧ ∀ t, ⇑(P t) =ᵐ[volume] fun r => stationWaveLoad ψ (Z j) (t,r) := by
    obtain ⟨W, hPositive, hAxis, hMatch⟩ := hz.regularRepresentative j
    have hRegular (q : QuotientPoint) (ht : 0 ≤ q.1) (hq : q.1+q.2 ≤ b) (hr : 0 ≤ q.2) :
        ContDiffAt ℝ 1 W q := by
      rcases q with ⟨s,r⟩
      rcases hr.eq_or_lt with hzero | hpos
      · change 0 = r at hzero
        subst r
        exact (hAxis s ⟨ht, by simpa only [add_zero] using hq⟩).1
      · exact hPositive (s,r) ht hq hpos
    obtain ⟨P, _, hP, _, _, _, _, hLoad, _, _⟩ :=
      stationWardLoad hb cut hRegular (fun t ht => (hAxis t ht).2) hMatch
    exact ⟨P, hP, hLoad⟩
  choose P hP hLoad using path
  let coeff (i : ModeIndex × ℤ) := ⟪stationWaveCoeff ht P i, x i⟫_ℂ
  have hCoeff (i : ModeIndex × ℤ) :
      (coeff i).re = (⟪z,K i (x i)⟫_ℂ).im +
        (⟪z,K (i.1,-i.2) (stationWaveConj (x i))⟫_ℂ).im ∧
      (coeff i).im = (⟪z,K (i.1,-i.2) (stationWaveConj (x i))⟫_ℂ).re -
        (⟪z,K i (x i)⟫_ℂ).re := by
    dsimp only [coeff]
    rw [stationWaveCoeff_signal ht ψ (Z i.1) P i (hP i.1) (hLoad i.1)
      (x := x i) EventuallyEq.rfl]
    exact sig f hf Z hz i (x i) (hx i)
  have hReadRe : (⟪z,X+Y⟫_ℂ).im = (∑ i ∈ S, coeff i).re := by
    simp only [X, Y, inner_add_right, inner_sum, Complex.add_im, Complex.im_sum, Complex.re_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hCoeff i).1.symm
  have hReadIm : (⟪z,-Complex.I • (X-Y)⟫_ℂ).im = (∑ i ∈ S, coeff i).im := by
    have hPhase (v : ℂ) : (-Complex.I * v).im = -v.re := by simp [Complex.mul_im]
    simp only [X, Y, inner_smul_right, inner_sub_right, hPhase, Complex.sub_re,
      inner_sum, Complex.re_sum, Complex.im_sum, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_sub]
    exact (hCoeff i).2.symm
  let G (j : ModeIndex) := stationWavePolynomial T (stationWaveFrequencies S j)
    (fun n => x (j,n))
  let A (j : ModeIndex) (t : ℝ) := ⟪stationWaveComplex (P j t), G j t⟫_ℂ
  have hSum : (∑ i ∈ S, coeff i) = ∑ j ∈ S.image Prod.fst, ∫ t in (0:ℝ)..T, A j t := by
    simpa only [coeff, A, G, sub_zero] using stationWavePolynomialPair ht P hP S x
  have hQuadratures (j : ModeIndex) :
      (∫ t in (0:ℝ)..T, A j t).re =
        (∫ t in (0:ℝ)..T, ∫ r in (0:ℝ)..b,
          Z j (t,r) * stationWaveLoad ψ (Complex.re ∘ w j) (t,r)) ∧
      (∫ t in (0:ℝ)..T, A j t).im =
        (∫ t in (0:ℝ)..T, ∫ r in (0:ℝ)..b,
          Z j (t,r) * stationWaveLoad ψ (Complex.im ∘ w j) (t,r)) := by
    have hG : Continuous (G j) := by
      unfold G stationWavePolynomial
      exact continuous_const.smul (continuous_finsetSum _ fun n _ =>
        ((map_continuous (fourier n)).comp (AddCircle.continuous_mk' _)).smul continuous_const)
    have hA : IntervalIntegrable (A j) volume 0 T :=
      ((stationWaveComplex.continuous.comp (hP j)).inner (𝕜 := ℂ) hG).intervalIntegrable 0 T
    have hPoint (t : ℝ) (ht' : t ∈ uIcc 0 T) :
        (A j t).re = (∫ r in (0:ℝ)..b, Z j (t,r) * stationWaveLoad ψ (Complex.re ∘ w j) (t,r)) ∧
        (A j t).im = (∫ r in (0:ℝ)..b, Z j (t,r) * stationWaveLoad ψ (Complex.im ∘ w j) (t,r)) := by
      have htIcc : t ∈ Icc 0 T := by simpa only [uIcc_of_le ht.le] using ht'
      simpa only [A, sub_zero] using
        stationWaveProbePair ht hb htIcc cut (Z j) (w j) (hLoad j t) (hw j t)
    constructor
    · rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hA]
      exact intervalIntegral.integral_congr fun t ht' => (hPoint t ht').1
    · rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hA]
      exact intervalIntegral.integral_congr fun t ht' => (hPoint t ht').2
  rw [hReadRe, hReadIm, hSum, Complex.re_sum, Complex.im_sum]
  exact ⟨Finset.sum_congr rfl fun j _ => (hQuadratures j).1,
    Finset.sum_congr rfl fun j _ => (hQuadratures j).2⟩

end QG.Scalar.Measurements.Stations
