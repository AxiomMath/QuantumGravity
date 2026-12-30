import QG.Scalar.Measurements.Area.Resolvent.Kernel
import QG.Scalar.Measurements.Area.Resolvent.AreaExteriorWeylBudget

/-! Physical Weyl error budgets for arbitrary continuous finite-energy orbits. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null QG.Scalar.Laboratory
open scoped Topology

namespace QG.Scalar.Measurements.Area.Resolvent

open private primalKernel from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPrimalTrial
open private primalTailConstant primalTailConstant_pos from QG.Scalar.Measurements.Area.Resolvent.Kernel
open private ordinaryExterior_continuous normAmp_nonneg normAmp_sub_le toEnergy_sub dilate_sub
  from QG.Scalar.Measurements.Area.Resolvent.AreaExteriorWeylBudget

/-- Bare amplitudes and half-energy amplitudes of an undilated orbit.
Only the latter may grow exponentially in modular time. -/
structure OrbitBounds (c : Constants) (f : ℝ → Amp) : Prop where
  valid : ∀ r, Amplitude (f r)
  energy : ∀ r, Amplitude (toEnergy c (f r))
  continuous : Continuous fun r => ampLp (f r)
  bounded : ∃ M : ℝ, 0 < M ∧ ∀ r, normAmp (f r) ≤ M ∧
    normAmp (toEnergy c (f r)) ≤ M * Real.exp (M * |r|)

theorem OrbitBounds.const {c : Constants} {g : Amp}
    (hg : Amplitude g) (he : Amplitude (toEnergy c g)) : OrbitBounds c (fun _ => g) := by
  let M := 1 + normAmp g + normAmp (toEnergy c g)
  have hM : 0 < M := by
    dsimp only [M]
    linarith [normAmp_nonneg g, normAmp_nonneg (toEnergy c g)]
  refine ⟨fun _ => hg, fun _ => he, continuous_const, M, hM, fun r => ⟨?_, ?_⟩⟩
  · dsimp only [M]
    linarith [normAmp_nonneg (toEnergy c g)]
  · have he' : normAmp (toEnergy c g) ≤ M := by
      dsimp only [M]
      linarith [normAmp_nonneg g]
    exact he'.trans (le_mul_of_one_le_right hM.le (Real.one_le_exp (by positivity)))

theorem OrbitBounds.const_sub {c : Constants} {g : Amp} {f : ℝ → Amp}
    (hf : OrbitBounds c f) (hg : Amplitude g) (he : Amplitude (toEnergy c g)) :
    OrbitBounds c (fun r => g - f r) := by
  obtain ⟨M, hM, hbd⟩ := hf.bounded
  let N := M + normAmp g + normAmp (toEnergy c g)
  have hN : 0 < N := by
    dsimp only [N]
    linarith [normAmp_nonneg g, normAmp_nonneg (toEnergy c g)]
  have hMN : M ≤ N := by
    dsimp only [N]
    linarith [normAmp_nonneg g, normAmp_nonneg (toEnergy c g)]
  refine ⟨fun r => amplitude_sub hg (hf.valid r), fun r => ?_, ?_, N, hN, fun r => ⟨?_, ?_⟩⟩
  · rw [toEnergy_sub]
    exact amplitude_sub he (hf.energy r)
  · simpa only [ampLp_sub hg (hf.valid _)] using
      (show Continuous (fun r => ampLp g - ampLp (f r)) from continuous_const.sub hf.continuous)
  · exact (normAmp_sub_le hg (hf.valid r)).trans (by
      dsimp only [N]
      linarith only [(hbd r).1, normAmp_nonneg (toEnergy c g)])
  · rw [toEnergy_sub]
    have hexp : Real.exp (M * |r|) ≤ Real.exp (N * |r|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hMN (abs_nonneg _))
    have hone : 1 ≤ Real.exp (N * |r|) := Real.one_le_exp (by positivity)
    calc
      _ ≤ normAmp (toEnergy c g) + normAmp (toEnergy c (f r)) :=
        normAmp_sub_le he (hf.energy r)
      _ ≤ normAmp (toEnergy c g) * Real.exp (N * |r|) + M * Real.exp (N * |r|) :=
        add_le_add (le_mul_of_one_le_right (normAmp_nonneg _) hone)
          ((hbd r).2.trans (mul_le_mul_of_nonneg_left hexp hM.le))
      _ ≤ _ := by
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        dsimp only [N]
        linarith [normAmp_nonneg g]

theorem dilated_amp_continuous {L : ℝ} (hL : 0 < L) {f : ℝ → Amp}
    (hf : ∀ r, Amplitude (f r)) (hc : Continuous fun r => ampLp (f r)) :
    Continuous fun r => ampLp (dilate L (f r)) := by
  refine continuous_iff_seqContinuous.mpr fun a t ha => ?_
  have hv (r : ℝ) := dilate_valid hL (hf r)
  apply (ampLp_tendsto (fun n => hv (a n)) (hv t)).mpr
  have hs := (ampLp_tendsto (fun n => hf (a n)) (hf t)).mp ((hc.tendsto t).comp ha)
  simpa only [← dilate_sub, normAmp, dilate_pair hL] using hs

private theorem dilated_const_sub (L : ℝ) (g f : Amp) :
    dilate L (g - f) = -dilate L f + dilate L g := by
  rw [dilate_sub, sub_eq_add_neg, add_comm]

variable {c : Constants} {x : Realized c}

/-- The distance between the actual and the ordinary vacuum columns for a label. -/
def physicalWeylError (w : Field x) (g : Amp) : ℝ :=
  ‖w.W g x.o - areaOrdinaryWeyl (x := x) x.J g x.o‖

theorem physicalWeylError_continuous (A : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S b) (w : Field x) {L : ℝ} (hL : 0 < L)
    {f : ℝ → Amp} (hf : OrbitBounds c f) :
    Continuous fun r => physicalWeylError w (dilate L (f r)) :=
  ((areaExteriorWeyl_strong_continuous w hL f hf.valid hf.continuous x.o).sub
    (ordinaryExterior_continuous A S b hx hL f hf.valid hf.continuous x.o)).norm

private theorem physicalWeylError_unit (w : Field x) (a : Amp) :
    0 ≤ physicalWeylError w a ∧ physicalWeylError w a ≤ 2 := by
  refine ⟨norm_nonneg _, (norm_sub_le _ _).trans_eq ?_⟩
  rw [(w.W a).norm_map, (areaOrdinaryWeyl (x := x) x.J a).norm_map, Cutoffs.vacuumNorm x.D]
  norm_num

private theorem log_le_rpow_one_thirtysecond {L : ℝ} (hL : 0 < L) :
    Real.log L ≤ 32 * L ^ (1/32 : ℝ) := by
  rw [Real.rpow_def_of_pos hL]
  have h := Real.add_one_le_exp (Real.log L * (1/32 : ℝ))
  linarith only [h]

/-- One orbit has polynomially small pointwise error at time zero and
whole-time primal and dual budgets on the original physical vacuum.
The primal bound is uniform in the resolvent phase. -/
theorem physicalWeyl_orbit_budget (A : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S b) (hJ : x.J S.vac = S.vac)
    (w : Field x) {f : ℝ → Amp} (hf : OrbitBounds c f) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧
      ∀ᶠ L in atTop, 1 ≤ L ∧
        physicalWeylError w (dilate L (f 0)) ≤ C * L ^ (-γ) ∧
        (∀ s : ℝ, (∫ r, ‖primalKernel s L⁻¹ r‖ *
          physicalWeylError w (dilate L (f r))) ≤ C * L ^ (-γ)) ∧
        (∫ r, ‖areaScalarDualKernel 1 r‖ *
          physicalWeylError w (dilate L (f r))) ≤ C * L ^ (-γ) := by
  obtain ⟨D, hD, hWick⟩ := areaPhysicalWeyl_vacuum_error A S b hx hJ w
  obtain ⟨M, hM, hCost⟩ := hf.bounded
  let k := (Real.sqrt c.hbar)⁻¹
  let P := D * (1+M)^2 * ((1+k)*M)
  let D₀ := primalTailConstant
  let η := Real.pi / (16*M)
  let γ := min (1/32 : ℝ) η
  let C := P + (2*P*(32 + D₀) + 4*D₀) + (P/2 + 4/Real.pi)
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hD₀ : 0 ≤ D₀ := primalTailConstant_pos.le
  have hη : 0 < η := div_pos Real.pi_pos (by positivity)
  have hγ : 0 < γ := lt_min (by norm_num) hη
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨γ, C, hγ, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp (16*M))] with L hLbig
  have hL : 1 ≤ L := (Real.one_le_exp (by positivity : 0 ≤ 16*M)).trans hLbig
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let T := Real.log L / (16*M)
  let ε := P * L ^ (-1/16 : ℝ)
  let d (r : ℝ) := physicalWeylError w (dilate L (f r))
  have hT : 1 ≤ T := by
    apply (le_div_iff₀ (by positivity : 0 < 16*M)).mpr
    simpa only [one_mul] using (Real.le_log_iff_exp_le hL₀).mpr hLbig
  have hscaled : L ^ (-1/8 : ℝ) * Real.exp (M*T) = L ^ (-1/16 : ℝ) := by
    rw [Real.rpow_def_of_pos hL₀, Real.rpow_def_of_pos hL₀, ← Real.exp_add]
    congr 1
    dsimp only [T]
    field_simp [hM.ne']
    ring
  have hTail : Real.exp (-(Real.pi*T)) = L ^ (-η) := by
    rw [Real.rpow_def_of_pos hL₀]
    congr 1
    dsimp only [T, η]
    ring
  have hlocal (r : ℝ) (hr : |r| ≤ T) : d r ≤ ε := by
    have hE := (hCost r).2.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr hM.le)) hM.le)
    have hu : 1 ≤ Real.exp (M*T) :=
      Real.one_le_exp (mul_nonneg hM.le (zero_le_one.trans hT))
    have htot : normAmp (f r) + k * normAmp (toEnergy c (f r)) ≤
        ((1+k)*M) * Real.exp (M*T) := by
      calc
        _ ≤ M * Real.exp (M*T) + k * (M * Real.exp (M*T)) :=
          add_le_add ((hCost r).1.trans (le_mul_of_one_le_right hM.le hu))
            (mul_le_mul_of_nonneg_left hE hk)
        _ = _ := by ring
    calc
      _ ≤ D * L ^ (-1/8 : ℝ) * (1 + normAmp (f r))^2 *
          (normAmp (f r) + k * normAmp (toEnergy c (f r))) :=
        hWick hL₀ (hf.valid r) (hf.energy r)
      _ ≤ D * L ^ (-1/8 : ℝ) * (1+M)^2 * (((1+k)*M) * Real.exp (M*T)) := by
        gcongr
        · exact add_nonneg (normAmp_nonneg _) (mul_nonneg hk (normAmp_nonneg _))
        · exact add_nonneg zero_le_one (normAmp_nonneg _)
        · exact (hCost r).1
      _ = ε := by dsimp only [P, ε]; rw [← hscaled]; ring
  have hPow₁ : L ^ (-1/16 : ℝ) ≤ L ^ (-γ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by have := min_le_left (1/32 : ℝ) η; linarith)
  have hPow₂ : L ^ (-η) ≤ L ^ (-γ) :=
    Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_right _ _))
  have hPow₃ : L ^ (-1/32 : ℝ) ≤ L ^ (-γ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by have := min_le_left (1/32 : ℝ) η; linarith)
  have hd : AEStronglyMeasurable d volume := (physicalWeylError_continuous A S b hx w hL₀ hf).aestronglyMeasurable
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hLog : Real.log L + D₀ ≤ (32+D₀) * L ^ (1/32 : ℝ) := by
    rw [add_mul]
    exact add_le_add (log_le_rpow_one_thirtysecond hL₀)
      (le_mul_of_one_le_right hD₀ (Real.one_le_rpow hL (by norm_num)))
  refine ⟨hL, ?_, fun s => ?_, ?_⟩
  · refine (hlocal 0 (by simpa using zero_le_one.trans hT)).trans ?_
    have hPC : P ≤ C := by
      dsimp only [C]
      exact le_add_of_nonneg_right (by positivity) |>.trans (le_add_of_nonneg_right (by positivity))
    exact mul_le_mul hPC hPow₁ (by positivity) hC
  · have hp := primalKernel_error_le hL hT hε s d hd
      (fun r => physicalWeylError_unit w (dilate L (f r))) hlocal
    rw [hTail] at hp
    refine hp.trans ?_
    have he : 2 * ε * (Real.log L + D₀) ≤ 2*P*(32+D₀) * L ^ (-γ) := by
      refine (mul_le_mul_of_nonneg_left hLog (by positivity : 0 ≤ 2*ε)).trans ?_
      calc
        _ = 2*P*(32+D₀) * L ^ (-1/32 : ℝ) := by
          dsimp only [ε]
          rw [show (-1/32 : ℝ) = -1/16 + 1/32 by norm_num, Real.rpow_add hL₀]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hPow₃ (by positivity)
    refine (add_le_add he (mul_le_mul_of_nonneg_left hPow₂ (by positivity : 0 ≤ 4*D₀))).trans ?_
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp only [C]
    linarith [show 0 ≤ P/2 + 4/Real.pi by positivity]
  · have hp := areaScalarDualKernel_error_le d T hd hε
      (fun r => physicalWeylError_unit w (dilate L (f r)))
      (fun r hr => hlocal r (abs_le.mpr ⟨hr.1.le, hr.2⟩))
    rw [hTail] at hp
    refine hp.trans ?_
    have ha : ε / 2 ≤ P/2 * L ^ (-γ) := by
      dsimp only [ε]
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hPow₁ (by positivity)
    have hb : 4 * L ^ (-η) / Real.pi ≤ (4/Real.pi) * L ^ (-γ) := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hPow₂ (by positivity)
    refine (add_le_add ha hb).trans ?_
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp only [C]
    linarith [show 0 ≤ 2*P*(32+D₀) + 4*D₀ by positivity]

end QG.Scalar.Measurements.Area.Resolvent
