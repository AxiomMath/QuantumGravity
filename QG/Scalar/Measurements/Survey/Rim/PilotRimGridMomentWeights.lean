import QG.Scalar.Measurements.Survey.Rim.PilotRimGridMomentExterior
import QG.Scalar.Measurements.Survey.Rim.PilotRimSpectralFrequency

/-! Scaled Lebesgue moments of the gain-weighted ordinary quadratures. -/

noncomputable section
open Filter Set Metric MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission
open private fourierSlice_pair from QG.Boson.Labels
open private infraredBallWeight infraredBallWeight_integrable infraredBallWeight_scale
  sq_momentumWeight from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredSplit
open private sq_positionWeight from QG.Scalar.Measurements.Survey.Rim.PilotRimSpectralWeights
open private rim_axis_position rim_axis_momentum rim_axis_smul
  from QG.Scalar.Measurements.Survey.Rim.PilotRimSpectralFrequency

set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem rim_fourier_mass (s : Slice) :
    Integrable (ScalarModel.sq (fourierSlice s)) ∧ (∫ k, ScalarModel.sq (fourierSlice s) k) = flat s s := by
  constructor
  · unfold ScalarModel.sq
    apply integrable_finsetSum
    intro i _
    have h := (transformSchwartz (sliceComponent i s)).memLp 2 volume
    simp_rw [fourierSlice_component]
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  · apply Complex.ofReal_injective
    rw [← fourierSlice_pair, ← integral_complex_ofReal]
    apply integral_congr_ae
    refine .of_forall fun k => ?_
    simp only [ScalarModel.sq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

private theorem rim_sq_smul (z : ℂ) (f : Amp) (k : Space3) :
    ScalarModel.sq (z • f) k = ‖z‖^2 * ScalarModel.sq f k := by
  unfold ScalarModel.sq
  simp only [Finset.mul_sum, Pi.smul_apply, norm_smul, mul_pow]

private theorem rim_axis_density (c : Constants) (i : Fin 6) {K : ℝ} (hK : 0 < K)
    (g : TT) (k : Space3) :
    ScalarModel.sq (pilotChosenRimAxis c i K g) k =
      (‖fieldScale c.hbar‖^2*c.hbar) *
        ((if i = 0 then ‖k‖/K else K*‖k‖⁻¹) * ScalarModel.sq (fourierSlice (g,0)) k) := by
  by_cases hi : i = 0
  · subst i
    rw [rim_axis_position,rim_sq_smul,sq_positionWeight,ite_eq_left rfl,norm_mul,mul_pow,
      Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg c.quantum.le hK.le)]
    ring
  · rw [rim_axis_momentum c K g i hi,rim_sq_smul,sq_momentumWeight,ite_eq_right hi,
      norm_mul,norm_mul,Complex.norm_I,mul_one,mul_pow,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (mul_nonneg c.quantum.le hK.le)]
    ring

/-- The exact gain-weighted quadrature, with an arbitrary scalar
normalization, has every scaled polynomial moment. The last term is
the full Lebesgue integral of the inverse radial weight near zero. -/
theorem pilotRim_gridAxis_moment (c : Constants) (i : Fin 6) (j : ℕ) (g : TT) (p : Space3)
    {K L B t : ℝ} (hK : 0 < K) (hp : ‖p‖ = K)
    (hExt : let U := (pairedCarriers p (K/4))ᶜ
      let F := fun k : Space3 => (1+‖k‖/K)^(2*(j+1)) * ScalarModel.sq (fourierSlice (g,0)) k
      IntegrableOn F U ∧ (∫ k in U, F k) ≤ L)
    (hLow : ∀ k : Space3, ‖k‖ < K/4 → ∀ a : Component, ‖fourierSlice (g,0) k a‖ ≤ B) :
    let F := fun k : Space3 => (1+‖k‖/K)^(2*j) * ScalarModel.sq (pilotChosenRimAxis c i K (t • g)) k
    Integrable F ∧ (∫ k, F k) ≤
      (t^2 * (‖fieldScale c.hbar‖^2*c.hbar)) *
        (4*((9/4:ℝ)^(2*(j+1))*flat (g,0) (g,0) + L) +
          (5/4:ℝ)^(2*j)*K*((Fintype.card Component : ℝ)*B^2)*((K/4)^2*grazingInfraredBallMass)) := by
  intro F
  let f := ScalarModel.sq (fourierSlice (g,0))
  let u (k : Space3) := 1 + ‖k‖ / K
  let U := (pairedCarriers p (K/4))ᶜ
  let J (k : Space3) := (u k)^(2*(j+1))*f k
  let E := U.indicator J
  let Q := (9/4:ℝ)^(2*(j+1))
  let R := (5/4:ℝ)^(2*j)*K*((Fintype.card Component : ℝ)*B^2)
  let W := infraredBallWeight (K/4)
  let M (k : Space3) := 4*(Q*f k + E k) + R*W k
  let A := t^2*(‖fieldScale c.hbar‖^2*c.hbar)
  let a (k : Space3) := if i = 0 then ‖k‖/K else K*‖k‖⁻¹
  let G (k : Space3) := (u k)^(2*j) * (a k * f k)
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) c.quantum.le)
  have hf := rim_fourier_mass (g,0)
  have hf₀ (k : Space3) : 0 ≤ f k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu (k : Space3) : 1 ≤ u k := le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hK.le)
  have hJ (k : Space3) : J k ≤ Q*f k + E k := by
    by_cases hk : k ∈ U
    · rw [show E k = J k from indicator_of_mem hk _]
      exact le_add_of_nonneg_left (mul_nonneg (by positivity) (hf₀ k))
    · have hp' : k ∈ pairedCarriers p (K/4) := by simpa [U] using hk
      have hClose : ‖k‖ ≤ K/4 + K := by
        rcases hp' with hp₁ | hp₂
        · have h := norm_add_le (k-p) p
          rw [sub_add_cancel,hp,← dist_eq_norm] at h
          linarith only [h,mem_ball.mp hp₁]
        · have h := norm_add_le (k-(-p)) (-p)
          rw [sub_add_cancel,norm_neg,hp,← dist_eq_norm] at h
          linarith only [h,mem_ball.mp hp₂]
      have hGood : u k ≤ 9/4 := by
        have h := (div_le_iff₀ hK).mpr (show ‖k‖ ≤ (5/4)*K by linarith only [hClose])
        dsimp only [u]
        linarith only [h]
      rw [show E k = 0 from indicator_of_notMem hk _,add_zero]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans (hu k)) hGood _) (hf₀ k)
  have hW (k : Space3) : 0 ≤ R*W k := by
    have hw : 0 ≤ W k := indicator_nonneg (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) k
    exact mul_nonneg (by dsimp [R]; positivity) hw
  have hPoint (k : Space3) : G k ≤ M k := by
    have hGrow : (u k)^(2*j) * (u k)^2 = (u k)^(2*(j+1)) := by
      rw [Nat.mul_add, Nat.mul_one, pow_add]
    have hPoly (h : a k ≤ 4*(u k)^2) : G k ≤ M k := by
      calc
        G k ≤ (u k)^(2*j) * ((4*(u k)^2)*f k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (hf₀ k)) (by positivity)
        _ = 4 * J k := by dsimp only [J]; rw [← hGrow]; ring
        _ ≤ M k := (mul_le_mul_of_nonneg_left (hJ k) (by norm_num)).trans (le_add_of_nonneg_right (hW k))
    by_cases hi : i = 0
    · apply hPoly
      have hu' := hu k
      have hSq := sq_nonneg (u k - 1)
      simp only [a,hi,ite_true]
      nlinarith only [hSq,hu',show u k = 1 + ‖k‖/K from rfl]
    · by_cases hk : ‖k‖ < K/4
      · have hSmall : f k ≤ (Fintype.card Component : ℝ)*B^2 := by
          calc
            _ ≤ ∑ _ : Component, B^2 := Finset.sum_le_sum (fun i _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hLow k hk i) 2)
            _ = _ := by simp [nsmul_eq_mul]
        have hCap : u k ≤ 5/4 := by
          have hh := (div_lt_iff₀ hK).mpr (show ‖k‖ < (1/4)*K by linarith only [hk])
          dsimp only [u]
          linarith only [hh]
        calc
          G k ≤ (5/4:ℝ)^(2*j) * ((K*‖k‖⁻¹) * ((Fintype.card Component : ℝ)*B^2)) := by
            simp only [G,a,hi,ite_false]
            exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (hu k)) hCap _)
              (mul_le_mul_of_nonneg_left hSmall (by positivity))
              (mul_nonneg (by positivity) (hf₀ k)) (by positivity)
          _ = R*W k := by
            rw [show W k = ‖k‖⁻¹ from indicator_of_mem (mem_ball_zero_iff.mpr hk) _]
            dsimp only [R]
            ring
          _ ≤ M k := le_add_of_nonneg_left (by
            have hE : 0 ≤ E k := indicator_nonneg (fun q _ =>
              mul_nonneg (pow_nonneg (zero_le_one.trans (hu q)) _) (hf₀ q)) k
            exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by dsimp [Q]; positivity) (hf₀ k)) hE))
      · apply hPoly
        have hh := inv_anti₀ (show 0 < K/4 by positivity) (le_of_not_gt hk)
        have h : K*‖k‖⁻¹ ≤ 4 := by
          have := mul_le_mul_of_nonneg_left hh hK.le
          rwa [show K*(K/4)⁻¹ = 4 by field_simp] at this
        exact (show a k ≤ 4 by simpa only [a,hi,ite_false] using h).trans
          (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (hu k)))
  have hMeas : MeasurableSet U := (measurableSet_ball.union measurableSet_ball).compl
  have hE : Integrable E := (integrable_indicator_iff hMeas).mpr hExt.1
  have hWInt := infraredBallWeight_integrable (K/4)
  have hCore : Integrable (fun k => Q*f k + E k) := (hf.1.const_mul Q).add hE
  have hM : Integrable M := (hCore.const_mul 4).add (hWInt.const_mul R)
  have hG₀ (k : Space3) : 0 ≤ G k := by
    have ha : 0 ≤ a k := by unfold a; split <;> positivity
    exact mul_nonneg (by positivity) (mul_nonneg ha (hf₀ k))
  have hGMeas : AEStronglyMeasurable G := by
    have hU : Measurable (fun k => (u k)^(2*j)) := by unfold u; fun_prop
    have hAM : Measurable a := by unfold a; split <;> fun_prop
    exact hU.aestronglyMeasurable.mul (hAM.aestronglyMeasurable.mul hf.1.aestronglyMeasurable)
  have hG : Integrable G := hM.mono' hGMeas (.of_forall fun k => by
    rw [Real.norm_of_nonneg (hG₀ k)]
    exact hPoint k)
  have hF : F = fun k => A*G k := by
    funext k
    dsimp only [F,G,A,a,u,f]
    rw [rim_axis_smul,rim_sq_smul,rim_axis_density c i hK,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    ring
  rw [hF,integral_const_mul]
  refine ⟨hG.const_mul _,mul_le_mul_of_nonneg_left ((integral_mono hG hM hPoint).trans ?_) hA⟩
  unfold M
  rw [integral_add (hCore.const_mul 4) (hWInt.const_mul R),integral_const_mul,integral_const_mul,
    integral_add (hf.1.const_mul Q) hE,integral_const_mul,hf.2,integral_indicator hMeas,
    infraredBallWeight_scale (show 0 < K/4 by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hExt.2)
    (by norm_num : (0:ℝ) ≤ 4)) (le_refl _)

end QG.Scalar.Measurements.Stations
