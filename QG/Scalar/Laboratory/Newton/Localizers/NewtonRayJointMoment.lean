import QG.Scalar.Fields.Transfers.MovingAdditiveCenter
import QG.Scalar.Integration.Propagation.RegisteredJointWeyl

/-! The exact centered joint energy on the displaced Newton ray has
uniform graph bounds at each integer order. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Removal QG.Spectral Fields
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private moving_additive_normalized_action from QG.Scalar.Fields.Transfers.MovingAdditiveCenter
open private reached_joint_step reached_joint_energy_one from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberDrift
open private jointWeight_mul_budget from QG.Scalar.Integration.Propagation.RegisteredJointWeyl
open private weightAmp_budget labelWeight_nonneg labelWeight_mono from
  QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- Subtract the coherent mean of the unshifted joint energy before
taking powers. Each centered insertion pays one joint graph order. -/
theorem newton_ray_joint_moment {c : Constants} {H : Hilbert} (S : Sectors H) (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      ∀ {v z : H.E}, Graph ((S.jointEnergy c.hbar 1).power m) v z →
        let a := (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re
        ∃ y, Graph ((S.jointEnergy c.hbar 1).mult
          (fun t => ((t/L - L*a : ℝ) : ℂ)^m)) (S.displacement (L • f) v) y ∧
          ‖y‖ ≤ (2 + C * normAmp (weightAmp (labelWeight (m+2)) f))^m * ‖z‖ := by
  let E := S.jointEnergy c.hbar 1
  let w (k : Space3) := c.hbar * ‖k‖ + 1
  have hw : Measurable w := by fun_prop
  have hE := S.joint_nonnegative c.quantum zero_le_one
  induction m with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro L _ f _ _ v z hz a
    have heq : v = z := (powerZero E v z).mp (by simpa only [Nat.cast_zero] using hz)
    refine ⟨S.displacement (L • f) v, ?_, ?_⟩
    · simpa only [pow_zero, one_smul] using graphConst E (S.displacement (L • f) v) (1:ℂ)
    · simp [heq]
  | succ m ih =>
    obtain ⟨C₀,hC₀,lower⟩ := ih
    obtain ⟨C₁,hC₁,linear⟩ := ordinary_linear_graph_on_scale S c.quantum
      (S.jointScale c.quantum zero_le_one) m
    let C := C₀ + C₁ * (1 + c.hbar)
    have hFactor : 0 ≤ 1 + c.hbar := add_nonneg zero_le_one c.quantum.le
    have hC : 0 ≤ C := add_nonneg hC₀ (mul_nonneg hC₁.le hFactor)
    refine ⟨C, hC, ?_⟩
    intro L hL f hf hfW v z hz a
    let ε := L⁻¹
    let D := S.displacement (L • f)
    let d (t : ℝ) := ((t / L - L * a : ℝ) : ℂ)
    let N := normAmp (weightAmp (labelWeight (m + 1 + 2)) f)
    let M := normAmp (weightAmp (labelWeight (m + 2)) f)
    have hN : 0 ≤ N := Real.sqrt_nonneg _
    have hM : 0 ≤ M := Real.sqrt_nonneg _
    have hL₀ := zero_lt_one.trans_le hL
    have hε : 0 < ε := inv_pos.mpr hL₀
    have hε₁ : ε ≤ 1 := inv_le_one_of_one_le₀ hL
    have hLε : L * ε = 1 := mul_inv_cancel₀ hL₀.ne'
    have hLε₂ : L * ε^2 = ε := by rw [pow_two, ← mul_assoc, hLε, one_mul]
    have hd : Measurable d := ((measurable_id.div_const L).sub_const _).complex_ofReal
    have hMN : M ≤ N := by
      have hBound := (weightAmp_budget hf (LabelBounds.measurable_labelWeight (m + 2))
        (hfW (m + 1 + 2)) zero_le_one fun k => by
          rw [abs_of_nonneg (labelWeight_nonneg _ _), abs_of_nonneg (labelWeight_nonneg _ _),
            one_mul]
          exact labelWeight_mono (by omega) k).2
      simpa only [one_mul] using hBound
    obtain ⟨h₁,hω,hω₁⟩ := QG.Scalar.Integration.RegisteredQuiet.jointWeights c.quantum hf (hfW 2)
    let f₁ := Complex.I • weightAmp w f
    have hf₁ : Amplitude f₁ := amplitude_smul _ hω
    have hLabel : Amplitude (weightAmp (labelWeight (m + 1)) f₁) ∧
        normAmp (weightAmp (labelWeight (m + 1)) f₁) ≤ (1+c.hbar) * N := by
      have heq : weightAmp (labelWeight (m + 1)) f₁ =
          Complex.I • weightAmp (fun k => w k * labelWeight (m + 1) k) f := by
        funext k i
        simp only [f₁, weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
        ring
      rw [heq]
      obtain ⟨hAmp,hNorm⟩ := jointWeight_mul_budget c.quantum hf
        (by omega : m + 1 + 1 ≤ m + 1 + 2) (hfW (m+1+2))
      have hI := amplitude_smul Complex.I hAmp
      refine ⟨hI,?_⟩
      rw [← ampLp_norm hI, ampLp_smul _ hAmp, norm_smul, Complex.norm_I, one_mul,
        ampLp_norm hAmp]
      exact hNorm
    obtain ⟨X,hX⟩ := ordinaryStone_exists S hf₁
    obtain ⟨T,U,_,_,hU,_,hT,hTU,_⟩ := linear hf₁ hLabel.1 hX
    have hz' : Graph (E.power ((m : ℝ) + 1)) v z := by
      simpa only [Nat.cast_succ] using hz
    obtain ⟨e,we,he,hwe,heN⟩ := reached_joint_step hE m hz'
    obtain ⟨g,hg,_⟩ := powerMono hE
      (by linarith only [Nat.cast_nonneg (α := ℝ) m] : (1:ℝ) ≤ (m:ℝ) + 1) hz'
    obtain ⟨zFree,hzFree⟩ := reached_joint_energy_one c.quantum hg
    have hInput : v = graphInverse E 1 (graphInverse E m z) := by
      rw [← graphInverse_add hE]
      apply (graphInverse_iff hE (1 + m) _ _).mp
      simpa only [Nat.cast_add, Nat.cast_one, add_comm (1:ℝ)] using hz'
    let l := T (graphInverse E m z)
    have hl : Graph X.operator v l := by rw [hInput]; exact hT _
    have hwl : Graph (E.power m) l (U z) :=
      (graphInverse_iff hE m _ _).mpr (hTU z)
    have hLinear : ‖U z‖ ≤ (C₁ * (1+c.hbar)) * N * ‖z‖ := by
      refine (U.le_opNorm z).trans (mul_le_mul_of_nonneg_right (hU.trans ?_) (norm_nonneg _))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hLabel.2 hC₁.le
    let p := ε • e + l
    let q := ε • we + U z
    have hq : Graph (E.power m) p q := by
      apply graphMem.mpr
      simpa only [p,q,Complex.coe_smul,Prod.mk_add_mk,Prod.smul_mk] using
        (E.power m).graph.add_mem ((E.power m).graph.smul_mem (ε : ℂ) (graphMem.mp hwe))
          (graphMem.mp hwl)
    let K := 2 + C * N
    have hK : 0 ≤ K := add_nonneg (by norm_num) (mul_nonneg hC hN)
    have hK₀ : C₀ ≤ C := le_add_of_nonneg_right (mul_nonneg hC₁.le hFactor)
    have hK₁ : C₁ * (1+c.hbar) ≤ C := le_add_of_nonneg_left hC₀
    have hqNorm : ‖q‖ ≤ K * ‖z‖ := by
      calc
        ‖q‖ ≤ ε * ‖we‖ + ‖U z‖ := (norm_add_le _ _).trans_eq
          (by rw [norm_smul, Real.norm_of_nonneg hε.le])
        _ ≤ 2 * ‖z‖ + (C * N) * ‖z‖ := by
          refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hε₁).trans heN)
            (hLinear.trans ?_)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₁ hN) (norm_nonneg _)
        _ = _ := by dsimp only [K]; ring
    have hFirst : Graph (E.mult d) (D v) (D p) := by
      have h := moving_additive_normalized_action S c.quantum hw hf h₁ hω hω₁
        (β := L) hX hε hzFree he hl
      change Graph (E.mult (fun t => ((L*(ε^2*t) - L*a : ℝ) : ℂ)))
        (S.displacement (ε⁻¹ • f) v) (S.displacement (ε⁻¹ • f) (L • (ε^2 • e + ε • l))) at h
      have hSymbol : (fun t : ℝ => ((L*(ε^2*t) - L*a : ℝ) : ℂ)) = d := by
        funext t
        dsimp only [d]
        rw [← mul_assoc, hLε₂, div_eq_inv_mul]
      have hValue : L • (ε^2 • e + ε • l) = p := by
        dsimp only [p]
        rw [smul_add, smul_smul, smul_smul, hLε₂, hLε, one_smul]
      rw [hSymbol, hValue, show ε⁻¹ = L from inv_inv L] at h
      exact h
    obtain ⟨y,hy,hyN⟩ := lower hL hf hfW hq
    refine ⟨y,?_,?_⟩
    · have hFull := (graphProduct hd (hd.pow_const m) hFirst).mp hy
      simpa only [Pi.mul_def, pow_succ] using hFull
    · have hBase : 2 + C₀ * M ≤ K := by
        exact add_le_add le_rfl (mul_le_mul hK₀ hMN hM hC)
      calc
        ‖y‖ ≤ (2 + C₀ * M)^m * ‖q‖ := hyN
        _ ≤ K^m * (K * ‖z‖) :=
          mul_le_mul (pow_le_pow_left₀ (add_nonneg (by norm_num) (mul_nonneg hC₀ hM)) hBase m)
            hqNorm (norm_nonneg _) (pow_nonneg hK _)
        _ = K^(m+1) * ‖z‖ := by rw [pow_succ, mul_assoc]

end QG.Scalar.Laboratory
