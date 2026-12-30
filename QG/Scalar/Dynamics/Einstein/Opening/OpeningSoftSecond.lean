import QG.Scalar.Integration.Experiments.RegisteredCommonChart
import QG.Scalar.Dynamics.Einstein.Opening.UnitWeights
import QG.Scalar.Fields.Newton.Profiles.NewtonFittedWeight

/-! Strength-dependent second energy graphs of the registered launch. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Witness Boson Fields Recognition QG.Approximation QG.Spectral
open QG.Scalar.Integration (JointOrders)
open QG.Geometry (freeEnergy)
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private scaleCost_pow_eventually_le from QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption
open private newtonOpening_scaling_power from QG.Scalar.Fields.Newton.Cubic.NewtonOpeningPower

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "X₀" => D.final F p o
local notation "W" => D.field F p o

/-- The second graph of the actual launch has the quadratic energy price
uniformly on the normalized plane and all opening strengths up to one. -/
theorem opening_soft_second (orders : QG.Scalar.Integration.RegisteredCutOrders X₀) {n : ℕ} (z : Fin n → Label) :
    ∀ᶠ L : ℝ in atTop, ∀ u ∈ Submodule.span ℝ (range z), freeEnergy u = 1 →
      ∀ b : ℝ, 0 < b → b ≤ 1 →
      (X₀).D.energy.graphBound 2 (launch W (b • u) L) (L^(1/10 : ℝ) * (1+L*b^2)^2) := by
  let A := lateShear c
  let S := completedSectors
  let B := whiteBasis
  have hθ : (X₀).θ.boundary = A.boundary S B := rfl
  have hFree : (X₀).F = S.fock c.hbar := rfl
  have hAssign : Assigned X₀ (D.factors F p o) :=
    (F.finalLaws.registeredAssignment p o (QG.Scalar.Integration.registeredFactors F p o) rfl rfl).1.2.2
  have ho : (X₀).o = S.vac := by
    change (X₀).C.D.S.vacuum = S.vac
    rw [(X₀).Q.vacuum, hθ]
    rfl
  have hJ : (X₀).J S.vac = (X₀).o := ho ▸ fieldMap_preserves_vacuum hAssign
  obtain ⟨N, hN, hWeight₈⟩ := opening_unit_weights c z 8
  obtain ⟨N₄, hN₄, hWeight₄⟩ := opening_unit_weights c z 4
  obtain ⟨N₆, hN₆, hWeight₆⟩ := opening_unit_weights c z 6
  obtain ⟨G, hG, hCentre⟩ := newtonFittedCenter_weighted A 4
  obtain ⟨Q, hQ, hQuadratic⟩ := QG.Scalar.Integration.RegisteredQuiet.quadratic_power A S B hN 2
  obtain ⟨C, hC, hOrdinary⟩ := QG.Scalar.Integration.ordinaryDisplacement_powerPolynomial c.quantum S 2
  obtain ⟨M, hM, hForward⟩ := orders.forward 2 (by norm_num)
  let H := N₄ + G*N₆^2
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let P₀ := 1 + C*H + c.hbar*H^2
  have hP : 0 < P₀ := by dsimp [P₀]; positivity [c.quantum]
  let K := (1+M) * 4 * (1+P₀^2*Q)
  have hK : 0 < K := by dsimp [K]; positivity
  have hLog : ∀ᶠ L : ℝ in atTop, QG.Scalar.Integration.RegisteredQuiet.scaleCost L^48 ≤ K⁻¹ * L^(1/10 : ℝ) := by
    simpa only [mul_one] using scaleCost_pow_eventually_le one_pos
      (by norm_num : 0 < (1/10 : ℝ)) (inv_pos.mpr hK) 48
  filter_upwards [eventually_ge_atTop (1 : ℝ), hLog] with L hL₁ hCost
  intro u hu hUnit b hb hb₁
  have hL := zero_lt_one.trans_le hL₁
  let f := amplitude c.hbar (b • u)
  let g := responseLargeKickCenterLabel A hL f
  let v := (responseLargeKickQuadratic A hL f).action S B (-1/c.hbar) S.vac
  let w := S.displacement (L • g) v
  let s := 1+L*b^2
  have hs : 1 ≤ s := le_add_of_nonneg_right (mul_nonneg hL.le (sq_nonneg b))
  have hf : Amplitude f := amplitude_valid c.quantum _
  have hw (j : ℕ) : Amplitude (weightAmp (labelWeight j) f) := weighted_amplitude_valid j c.quantum _
  have hIncident : normAmp (weightAmp (labelWeight 8) f) ≤ N :=
    (hWeight₈ u hu hUnit b hb).trans (mul_le_of_le_one_right hN hb₁)
  obtain ⟨hg, ζ, hζ, hFactor⟩ := response_large_first_kick_displaced_center W A S B hθ hL hf
  obtain ⟨hgW, hgPrice⟩ := hCentre hL hf (hw 4) (hw 6)
  have hCentrePrice : normAmp (weightAmp (labelWeight 4) g) ≤ H*b := by
    have hb₂ : b^2 ≤ b := by nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr hb₁)]
    calc
      _ ≤ N₄*b + G*(N₆*b)^2 := hgPrice.trans (add_le_add (hWeight₄ u hu hUnit b hb)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (hWeight₆ u hu hUnit b hb) 2) hG))
      _ = N₄*b + (G*N₆^2)*b^2 := by ring
      _ ≤ N₄*b + (G*N₆^2)*b := add_le_add le_rfl (mul_le_mul_of_nonneg_left hb₂ (by positivity))
      _ = H*b := by rw [show H = N₄ + G*N₆^2 from rfl, add_mul]
  obtain ⟨r, hr, hrNorm⟩ := hQuadratic hL hf hw hIncident
    (relativeEntry_vacuum_joint_graph S c.hbar 2)
  change Graph ((S.jointEnergy c.hbar 1).power 2) v r at hr
  have hrPrice : ‖r‖ ≤ Q * QG.Scalar.Integration.RegisteredQuiet.scaleCost L^48 := by
    simpa only [S.vac_norm, mul_one] using hrNorm
  obtain ⟨y, hy, hyNorm⟩ := (JointOrders.marginals c.quantum (by norm_num : (0 : ℝ) ≤ 2) hr).2
  have hLg : Amplitude (L • g) := line_valid hg L
  have hLgW : Amplitude (weightAmp (labelWeight 4) (L • g)) := by
    rw [weightAmp_real_smul]
    exact line_valid hgW L
  have hLgPrice : normAmp (weightAmp (labelWeight 4) (L • g)) ≤ L*(H*b) := by
    rw [weightAmp_real_smul, normAmp_real_smul _ hgW, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left hCentrePrice hL.le
  obtain ⟨t, ht, htNorm⟩ := hOrdinary hLg hLgW hy
  change Graph ((S.fock c.hbar).energy.power 2) w t at ht
  have hBase : 1 + C*(L*(H*b)) + c.hbar*(L*(H*b))^2 ≤ P₀ * (L*s) := by
    have hLs : L ≤ L*s := le_mul_of_one_le_right hL.le hs
    have hQuad : L*(L*b^2) ≤ L*s := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hL.le
    calc
      _ = 1 + (C*H)*(L*b) + (c.hbar*H^2)*(L*(L*b^2)) := by ring
      _ ≤ L + (C*H)*L + (c.hbar*H^2)*(L*(L*b^2)) :=
        add_le_add (add_le_add hL₁ (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right hL.le hb₁) (by positivity))) le_rfl
      _ ≤ L*s + (C*H)*(L*s) + (c.hbar*H^2)*(L*s) := add_le_add
        (add_le_add hLs (mul_le_mul_of_nonneg_left hLs (by positivity)))
        (mul_le_mul_of_nonneg_left hQuad (by positivity [c.quantum]))
      _ = _ := by dsimp [P₀]; ring
  have htPrice : ‖t‖ ≤ (P₀*(L*s))^2 * (Q * QG.Scalar.Integration.RegisteredQuiet.scaleCost L^48) := by
    calc
      _ ≤ (1 + C*(L*(H*b)) + c.hbar*(L*(H*b))^2)^2 * ‖y‖ := by
        have hNorm : 0 ≤ normAmp (weightAmp (labelWeight 4) (L • g)) := Real.sqrt_nonneg _
        have hbar := c.quantum.le
        apply htNorm.trans
        gcongr
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity [c.quantum]) hBase 2)
        (hyNorm.trans hrPrice) (norm_nonneg _) (by positivity)
  obtain ⟨a, ha, haNorm⟩ := newtonOpening_scaling_power c S hL 2 ht
  have hwNorm : ‖w‖ = 1 := by simp only [w, v, LinearIsometryEquiv.norm_map, S.vac_norm]
  have hScaled : L⁻¹ ^ 2 * (P₀*(L*s))^2 = P₀^2*s^2 := by
    calc
      _ = (L⁻¹ * L)^2 * (P₀*s)^2 := by ring
      _ = _ := by rw [inv_mul_cancel₀ hL.ne', one_pow, one_mul, mul_pow]
  let T := s^2 * QG.Scalar.Integration.RegisteredQuiet.scaleCost L^48
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs)
    (one_le_pow₀ (QG.Scalar.Integration.RegisteredQuiet.scaleCost_one hL))
  have haPrice : ‖a‖ ≤ 4 * ((1+P₀^2*Q)*T) := by
    rw [hwNorm, show (2 : ℝ)^2 = 4 by norm_num] at haNorm
    calc
      _ ≤ 4 * (1 + L⁻¹ ^ 2 * ((P₀*(L*s))^2 * (Q * QG.Scalar.Integration.RegisteredQuiet.scaleCost L^48))) :=
        haNorm.trans (by gcongr)
      _ = 4 * (1 + (P₀^2*Q)*T) := by rw [← mul_assoc, hScaled]; dsimp [T]; ring
      _ ≤ _ := by rw [add_mul, one_mul]; gcongr
  have hLaunch : launch W (b • u) L = (X₀).J (ζ • S.scaling L w) := by
    have hJScale : (X₀).J (S.scaling L S.vac) = (X₀).o :=
      (congrArg (X₀).J (S.scaling_vac hL)).trans hJ
    have he : (W).W (dilate L (L • f)) ((X₀).J (S.scaling L S.vac)) =
        (X₀).J (ζ • S.scaling L w) :=
      ((X₀).J.apply_symm_apply _).symm.trans (congrArg (X₀).J (hFactor S.vac))
    rw [launch]
    change (W).W (L • dilate L f) (X₀).o = _
    rw [show L • dilate L f = dilate L (L • f) from (dilate_smul_amp L L f).symm]
    exact (congrArg (fun ξ : (X₀).H.E => (W).W (dilate L (L • f)) ξ) hJScale.symm).trans he
  have hCut : Graph ((X₀).F.energy.power 2) (ζ • S.scaling L w) (ζ • a) := by
    rw [hFree]
    exact graphMem.mpr (((S.fock c.hbar).energy.power 2).graph.smul_mem ζ (graphMem.mp ha))
  obtain ⟨a', ha', haNorm'⟩ := hForward _ _ hCut
  refine ⟨a', hLaunch.symm ▸ ha', ?_⟩
  change ‖a'‖ ≤ M * ‖(ζ • a : completedHilbert.E)‖ at haNorm'
  rw [norm_smul, hζ, one_mul] at haNorm'
  calc
    _ ≤ M * (4 * ((1+P₀^2*Q)*T)) := haNorm'.trans (mul_le_mul_of_nonneg_left haPrice hM)
    _ ≤ K*T := by
      simp only [K, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ K * (s^2 * (K⁻¹ * L^(1/10 : ℝ))) := by dsimp [T]; gcongr
    _ = _ := by
      change _ = L^(1/10 : ℝ) * s^2
      calc
        _ = (K*K⁻¹) * (L^(1/10 : ℝ) * s^2) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hK.ne', one_mul]

end QG.Scalar.Dynamics.Einstein
