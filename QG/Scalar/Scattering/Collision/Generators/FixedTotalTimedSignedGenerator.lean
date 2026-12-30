import QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedMarkOrdinary
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedQuarticWeight
import QG.Scalar.Scattering.PhaseSpace.CollisionRadii

/-! Exact signed finite Wick generators and occupation-weight prices on one low-mass chart. -/

noncomputable section
open Filter NormedSpace Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private restTrialPoint quarticRestWickCut fixedTotalLiftElement_add_of_integrable
  from QG.Scalar.Scattering.Collision.Generators.FixedTotalSignedTrialWickSecant
open private fixedTotalLiftElement_congr_active from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPrescription
open private trialQuarticBlock_integrable from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairCore
open private iteratedDeriv_eq_prescribed from QG.Scalar.Scattering.Collision.Mixed.ExactDressedPhysicalExitLogJetBounds

local notation "H₀" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "Op₀" => Op H₀

local instance timedGeneratorContinuousSMul : ContinuousSMul ℝ (RestSum →L[ℂ] RestSum) :=
  ⟨show Continuous (fun p : ℝ × (RestSum →L[ℂ] RestSum) => (p.1 : ℂ) • p.2) from
    (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩

/-- The physical finite compression on the common rest fibre, with its signed generator. -/
def fixedTotalTimedSignedGenerator (c : Constants)
    (T : ∀ x : ℝ, ℕ → Op (fixedTotalOccupationSumHilbert (restTrialPoint c x)
      (restTrialPoint c x).property)) (N : ℕ) (x : ℝ) : Op₀ :=
  Complex.I • fixedTotalWickCutToRest (restTrialPoint c x) (restTrialPoint c x).property (T x N)

private theorem timedSignedWeight_add {a b : ℝ} {ha : 0 ≤ a} {hb : 0 ≤ b}
    {T U : Op₀} {C D : ℝ} (hT : FixedTotalTimedJetWeightBound a b ha hb T C)
    (hU : FixedTotalTimedJetWeightBound a b ha hb U D) :
    FixedTotalTimedJetWeightBound a b ha hb (T + U) (C + D) := by
  obtain ⟨V,hV,hVn⟩ := hT
  obtain ⟨W,hW,hWn⟩ := hU
  refine ⟨V + W, ?_, (norm_add_le _ _).trans (add_le_add hVn hWn)⟩
  rw [mul_add, add_mul, hV, hW]

private theorem timedSignedWeight_I_smul {a b : ℝ} {ha : 0 ≤ a} {hb : 0 ≤ b}
    {T : Op₀} {C : ℝ} (hT : FixedTotalTimedJetWeightBound a b ha hb T C) :
    FixedTotalTimedJetWeightBound a b ha hb (Complex.I • T) C := by
  obtain ⟨V,hV,hVn⟩ := hT
  refine ⟨Complex.I • V, ?_, by simpa only [norm_smul,Complex.norm_I,one_mul] using hVn⟩
  apply ContinuousLinearMap.ext
  intro u
  change fixedTotalWeightDecode b hb (Complex.I • V u) =
    Complex.I • T (fixedTotalWeightDecode a ha u)
  rw [map_smul]
  exact congrArg (Complex.I • ·) (DFunLike.congr_fun hV u)

set_option maxHeartbeats 1500000 in
/-- The unweighted matrix pairing at order zero, before any timed weight is applied. -/
theorem fixedTotalTimedSignedGenerator_pairing
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A)
    (β : ℝ → ℝ) (hm : Measurable β) {B X x : ℝ} (hB : ∀ t > 0, |β t| ≤ B)
    (hRatio : A.ratio = ratio) (hRs : A.Rs ≤ 1/2) (hR : ∀ d, A.R d ≤ Real.exp (-2))
    (hβ : ContDiffOn ℝ 0 (fun y => β (Real.exp y)) (Iio X))
    (hx : Real.exp x ≤ fixedTotalTimedQuarticCap A) (hxX : x < X)
    (N : ℕ)
    (T : ∀ y : ℝ, ℕ → Op (fixedTotalOccupationSumHilbert (restTrialPoint c y)
      (restTrialPoint c y).property))
    (hT : ∀ u v, ⟪v,T x N u⟫_ℂ = fixedTotalLiftElement (trialPrescribedBlock A c β)
      (restTrialPoint c x) N (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v))
    (hOrd : ∀ M, FixedTotalCompressionIntegrable (higherOrdinaryBlock A c univ)
      (restTrialPoint c x) (restTrialPoint c x).property M)
    (u v : RestSum) :
    ⟪v,fixedTotalTimedSignedGenerator c T N x u⟫_ℂ =
      Complex.I * (fixedTotalTimedQuarticFiniteLogJet A c β N 0 X u v x +
        (fixedTotalOriginalMarkFiniteLogJet A c N 0 u v x +
          fixedTotalAddedMarkFiniteLogJet A c N 0 u v x) +
        fixedTotalRestOrdinaryFiniteLogJet A c univ N 0 u v x) := by
  let P := restTrialPoint c x
  obtain ⟨_,_,ho⟩ := exists_fixedTotalOriginalMark_bound A c hRatio
  obtain ⟨_,_,ha⟩ := exists_fixedTotalAddedMark_bound A c hRs
  have hO := fixedTotalMarked_compressionIntegrable (originalMarkBlock A c)
    (fixedTotalOriginalMark_support A c) (fun n u v => (ho P.property n u v).1)
    (fun n u v => (ho P.property n u v).2.1)
  have hA := fixedTotalMarked_compressionIntegrable (addedMarkBlock A c)
    (fixedTotalAddedMark_support A c) (fun n u v => (ha P.property n u v).1)
    (fun n u v => (ha P.property n u v).2.1)
  have hQ := trialQuarticBlock_integrable A c β hm hB (hP := P.property)
  have hBoth (n : ℕ) := fixedTotalCompressionIntegrable_add _ _ (hO n) (hA n)
  have hQM (n : ℕ) := fixedTotalCompressionIntegrable_add _ _ (hQ n) (hBoth n)
  change ⟪v,(Complex.I • fixedTotalWickCutToRest P P.property (T x N)) u⟫_ℂ = _
  rw [smul_apply,inner_smul_right,
    fixedTotalWickCutToRest_pairing (trialPrescribedBlock A c β) N _ hT]
  rw [fixedTotalLiftElement_congr_active _ _
    (fun a b => trialPrescribedBlock_eq_trialQuarticMarked_add_higherOrdinary A c β
      _ _ (by omega) (by omega))]
  unfold trialQuarticMarkedBlock
  rw [fixedTotalLiftElement_add_of_integrable _ _ hQM hOrd]
  rw [fixedTotalLiftElement_add_of_integrable _ _ hQ hBoth,
    fixedTotalLiftElement_add_of_integrable _ _ hO hA]
  rw [fixedTotalOriginalMarkFiniteLogJet_zero A c hRatio,
    fixedTotalAddedMarkFiniteLogJet_eq A c hRs, addedMarkRelativeLogBlock_zero,
    pow_zero, one_smul, fixedTotalRestOrdinaryFiniteLogJet_zero_eq A c univ _ _ _ _ hR,
    fixedTotalTimedQuarticFiniteLogJet_zero A c hCharge β hm hβ hx hxX]
  rfl

set_option maxHeartbeats 2500000 in
/-- The finite signed generator uses one degree budget and one positive physical
mass cap. Its order-`k` price uses only the bound through order `k`. -/
theorem exists_fixedTotalTimedSignedGenerator_prices_uniform
    (A₀ : CollisionData) (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (base : CollisionData), base.χ = A₀.χ → base.ratio = ratio →
        ∀ (c : Constants), OrderedChargeEquation c base →
          ∃ ε > (0 : ℝ), ∀ (widths : CollisionData), (∀ d, widths.R d ≤ R d) →
            widths.Rs ≤ 1/2 →
            let A := withExitRadii base widths
            ∃ C : ℕ → ℝ → ℝ → ℝ, (∀ k b η, 0 ≤ C k b η) ∧
              ∀ (β : ℝ → ℝ), Measurable β → ∀ {B X : ℝ}, (∀ t > 0, |β t| ≤ B) →
                (∀ k : ℕ, ContDiffOn ℝ k (fun y => β (Real.exp y)) (Iio X)) →
                ∀ M : ℕ → ℝ, (∀ k, 0 ≤ M k) →
                (∀ k j, j ≤ k → ∀ y < X, ‖iteratedDeriv j (fun z => β (Real.exp z)) y‖ ≤ M k) →
                ∀ {ε' : ℝ}, ε' ≤ ε → ∀ (T : ∀ x : ℝ, ℕ → Op (fixedTotalOccupationSumHilbert (restTrialPoint c x)
                  (restTrialPoint c x).property)),
                (∀ x, Real.exp (logMassOfLogCollision c x) < ε' → x < X → ∀ N u v,
                  ⟪v,T x N u⟫_ℂ = fixedTotalLiftElement (trialPrescribedBlock A c β)
                    (restTrialPoint c x) N (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)) →
                ∀ x, Real.exp (logMassOfLogCollision c x) < ε' → x < X →
                  ∀ N (k : ℕ), ContDiffAt ℝ k (fixedTotalTimedSignedGenerator c T N) x ∧
                    ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a), a ≤ 2 → ∀ η : ℝ, 0 < η → η ≤ a-b →
                      FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb
                        (iteratedDeriv k (fixedTotalTimedSignedGenerator c T N) x) (C k (M k) η) := by
  obtain ⟨Q,_,hQ,hQc,hI⟩ := exists_fixedTotalHigherOrdinary_bounded
    (fun d => min (cap d) (Real.exp (-2))) (fun d => lt_min (hcap d) (Real.exp_pos _))
  obtain ⟨R,hRA,hRp,hRc,hOrd⟩ := exists_fixedTotal_timedOrdinaryFiniteLogJets_fixedCap A₀ Q hQ
  refine ⟨R,hRA,hRp,fun d => ((hRc d).trans (hQc d)).trans (min_le_left _ _),?_⟩
  intro base hχ hRatio c hCharge
  let εO := (1/c.vertex)/2
  let εM := min 1 (min c.mass (1/c.vertex)) / 2
  let εQ := Real.exp (logMassOfLogCollision c (Real.log (fixedTotalTimedQuarticCap base)))
  let ε := min εQ (min εO εM)
  have hOpos : 0 < εO := half_pos (one_div_pos.mpr (vertex_pos c))
  have hMpos : 0 < εM :=
    half_pos (lt_min zero_lt_one (lt_min (planck_pos c) (one_div_pos.mpr (vertex_pos c))))
  refine ⟨ε,lt_min (Real.exp_pos _) (lt_min hOpos hMpos),?_⟩
  intro widths hR hRs A
  have hQuarticCap : fixedTotalTimedQuarticCap A = fixedTotalTimedQuarticCap base := rfl
  have hAQ (d : ℕ) : A.R d ≤ Q d := (hR d).trans (hRc d)
  have hSmall (d : ℕ) : A.R d ≤ Real.exp (-2) :=
    ((hAQ d).trans (hQc d)).trans (min_le_right _ _)
  obtain ⟨O,CO,hCO,hO⟩ := hOrd A hχ hR c univ
  obtain ⟨P₀,P₁,C₀,C₁,hCM,hMarked⟩ :=
    exists_fixedTotal_timedMarkedFiniteLogJets_fixedCap A c hRatio hRs
  obtain ⟨CQ,hCQ,hQuartic⟩ := exists_fixedTotal_timedQuarticFiniteLogJets A c hCharge
  let C (k : ℕ) (b η : ℝ) :=
    CQ k b * (∑' n, quarticWeightPrice η n) +
      (C₀ k * (2+|η|⁻¹) + C₁ k * (2+|η|⁻¹)) + CO k
  have hC (k : ℕ) (b η : ℝ) : 0 ≤ C k b η := by
    unfold C
    have hSum : 0 ≤ ∑' n, quarticWeightPrice η n := tsum_nonneg (quarticWeightPrice_nonneg η)
    positivity [(hCM k).1, (hCM k).2, hCQ k b, hCO k]
  refine ⟨C,hC,?_⟩
  intro β hβ B X hB hSmooth M hM hJets ε' hε' T hT
  obtain ⟨QJet,hQJet⟩ := hQuartic β hSmooth M hM hJets
  let S : Set ℝ := {x | Real.exp (logMassOfLogCollision c x) < ε'} ∩ Iio X
  have hMass : Continuous fun y => Real.exp (logMassOfLogCollision c y) := by
    unfold logMassOfLogCollision
    fun_prop
  have hS : IsOpen S := (isOpen_lt hMass continuous_const).inter isOpen_Iio
  have hq (x : ℝ) (hx : x ∈ S) : Real.exp x < fixedTotalTimedQuarticCap A := by
    rw [hQuarticCap]
    have he := Real.exp_lt_exp.mp (hx.1.trans_le (hε'.trans (min_le_left _ _)))
    change logMassOfLogCollision c x <
      logMassOfLogCollision c (Real.log (fixedTotalTimedQuarticCap base)) at he
    unfold logMassOfLogCollision at he
    rw [← Real.exp_log (fixedTotalTimedQuarticCap_pos base)]
    exact Real.exp_lt_exp.mpr (by linarith)
  have ho (x : ℝ) (hx : x ∈ S) : Real.exp (logMassOfLogCollision c x) ≤ εO :=
    (hx.1.le.trans hε').trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm (x : ℝ) (hx : x ∈ S) : Real.exp (logMassOfLogCollision c x) ≤ εM :=
    (hx.1.le.trans hε').trans ((min_le_right _ _).trans (min_le_right _ _))
  let J (N k : ℕ) (x : ℝ) := Complex.I • (QJet N k x + (P₀ N k x + P₁ N k x) + O N k x)
  have hD (N k : ℕ) (x : ℝ) (hx : x ∈ S) : HasDerivAt (J N k) (J N (k+1) x) x := by
    obtain ⟨_,hQD,_,_,_⟩ := hQJet N k x (hq x hx) hx.2
    obtain ⟨_,hD₀,hD₁,_,_,_,_⟩ := hMarked N k x (hm x hx)
    obtain ⟨_,hOD,_,_,_⟩ := hO N k x (ho x hx)
    exact ((hQD.add (hD₀.add hD₁)).add hOD).const_smul Complex.I
  have hJ₀ (N : ℕ) (x : ℝ) (hx : x ∈ S) : fixedTotalTimedSignedGenerator c T N x = J N 0 x := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_left ℂ
    intro v
    have hOrdI : ∀ n, FixedTotalCompressionIntegrable (higherOrdinaryBlock A c univ)
        (restTrialPoint c x) (restTrialPoint c x).property n :=
      (hI A hAQ c (Real.exp_nonneg _) (restTrialPoint c x).property le_rfl univ).1
    rw [fixedTotalTimedSignedGenerator_pairing A c hCharge β hβ hB hRatio hRs hSmall
      (hSmooth 0) (hq x hx).le hx.2 N T (hT x hx.1 hx.2 N) hOrdI u v]
    simp only [J,smul_apply,inner_smul_right,add_apply,
      inner_add_right,(hQJet N 0 x (hq x hx) hx.2).1 u v,
      ((hMarked N 0 x (hm x hx)).1 u v).1,((hMarked N 0 x (hm x hx)).1 u v).2,
      (hO N 0 x (ho x hx)).1 u v]
  intro x hx hxX N k
  have hxS : x ∈ S := ⟨hx,hxX⟩
  have hNear : fixedTotalTimedSignedGenerator c T N =ᶠ[𝓝 x] J N 0 :=
    (show ∀ᶠ y in 𝓝 x, y ∈ S from hS.mem_nhds hxS).mono fun y hy => hJ₀ N y hy
  have hSmoothJ := contDiffOn_of_prescribed_logJets hS (J N) k
    (fun j _ y hy => (hD N j y hy).continuousAt.continuousWithinAt) (fun j _ => hD N j)
  refine ⟨((hSmoothJ x hxS).contDiffAt (hS.mem_nhds hxS)).congr_of_eventuallyEq hNear,?_⟩
  intro a b hb hba ha η hη hgap
  rw [hNear.iteratedDeriv_eq k,iteratedDeriv_eq_prescribed hS (J N) k
    (fun j _ => hD N j) k le_rfl x hxS]
  have hQw := (hQJet N k x (hq x hxS) hxX).2.2.2.2 hb hba η hη hgap
  have hMw := (hMarked N k x (hm x hxS)).2.2.2.2.2.2 hb hba ha η hη hgap
  have hOw := (hO N k x (ho x hxS)).2.2.2.2 hb hba ha
  simpa only [J,C,abs_of_pos hη] using
    timedSignedWeight_I_smul (timedSignedWeight_add
      (timedSignedWeight_add hQw (timedSignedWeight_add hMw.1 hMw.2)) hOw)

theorem exists_fixedTotalTimedSignedGenerator_prices
    (A₀ : CollisionData) (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), A.χ = A₀.χ → (∀ d, A.R d ≤ R d) →
        A.ratio = ratio → A.Rs ≤ 1/2 →
        ∀ (c : Constants), OrderedChargeEquation c A →
          ∃ ε > (0 : ℝ), ∃ C : ℕ → ℝ → ℝ → ℝ, (∀ k b η, 0 ≤ C k b η) ∧
          ∀ (β : ℝ → ℝ), Measurable β → ∀ {B X : ℝ}, (∀ t > 0, |β t| ≤ B) →
            (∀ k : ℕ, ContDiffOn ℝ k (fun y => β (Real.exp y)) (Iio X)) →
            ∀ M : ℕ → ℝ, (∀ k, 0 ≤ M k) →
            (∀ k j, j ≤ k → ∀ y < X, ‖iteratedDeriv j (fun z => β (Real.exp z)) y‖ ≤ M k) →
            ∀ {ε' : ℝ}, ε' ≤ ε → ∀ (T : ∀ x : ℝ, ℕ → Op (fixedTotalOccupationSumHilbert (restTrialPoint c x)
              (restTrialPoint c x).property)),
            (∀ x, Real.exp (logMassOfLogCollision c x) < ε' → x < X → ∀ N u v,
              ⟪v,T x N u⟫_ℂ = fixedTotalLiftElement (trialPrescribedBlock A c β)
                (restTrialPoint c x) N (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)) →
            ∀ x, Real.exp (logMassOfLogCollision c x) < ε' → x < X →
              ∀ N (k : ℕ), ContDiffAt ℝ k (fixedTotalTimedSignedGenerator c T N) x ∧
                ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a), a ≤ 2 → ∀ η : ℝ, 0 < η → η ≤ a-b →
                  FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb
                    (iteratedDeriv k (fixedTotalTimedSignedGenerator c T N) x) (C k (M k) η) := by
  obtain ⟨R,hRA,hRp,hRc,hUniform⟩ := exists_fixedTotalTimedSignedGenerator_prices_uniform A₀ cap hcap
  refine ⟨R,hRA,hRp,hRc,?_⟩
  intro A hχ hR hRatio hRs c hCharge
  obtain ⟨ε,hε,hPrices⟩ := hUniform A hχ hRatio c hCharge
  exact ⟨ε,hε,hPrices A hR hRs⟩

end QG.Scalar.Scattering
