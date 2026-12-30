import QG.Scalar.Measurements.Survey.Rim.PilotRimNormPlateau
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Integration on a ball inside the two phase-shifted plateau balls. -/

noncomputable section
open Set Metric MeasureTheory Filter QG.ScalarModel
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option maxHeartbeats 1900000

private theorem rim_volume_ball (x : Space3) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure Space3).real (ball x r) = r^3 * (4*Real.pi/3) := by
  rw [Measure.real,EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal (by positivity)]
  ring

private theorem rim_volume_closedBall (x : Space3) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure Space3).real (closedBall x r) = r^3 * (4*Real.pi/3) := by
  rw [Measure.real,EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Cartesian square density after removing the support-volume normalization. -/
def pilotRimSquare (r : ℝ) (f : TT) (q : Space3) : ℝ :=
  ∑ i : Axis, ∑ j : Axis, (((r*Real.sqrt r) * f.val i j q) ^ 2 : ℝ)

theorem pilotRimSquare_nonneg (r : ℝ) (f : TT) (q : Space3) : 0 ≤ pilotRimSquare r f q :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem pilotRimSquare_integrable (r : ℝ) (f : TT) : Integrable (pilotRimSquare r f) := by
  apply integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ?_))
  have h := ((f.val i j).memLp 2 (volume : Measure Space3)).integrable_mul
    ((f.val i j).memLp 2 (volume : Measure Space3))
  have hEq : (fun q => ((r*Real.sqrt r)*f.val i j q)^2) =
      fun q => (r*Real.sqrt r)^2 * (f.val i j q * f.val i j q) := by ext q; ring
  rw [hEq]
  exact h.const_mul _

theorem integral_pilotRimSquare {r : ℝ} (hr : 0 ≤ r) (f : TT) :
    ∫ q, pilotRimSquare r f q = r^3 * flat (f,0) (f,0) := by
  unfold flat
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  simp only [pilotRimSquare,zero_apply,zero_mul,zero_add,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have hScale : (r * Real.sqrt r) ^ 2 = r^3 := by
    rw [mul_pow, Real.sq_sqrt hr]
    ring
  rw [mul_pow, hScale]
  ring

/-- Two samples a quarter wavelength apart cover the sine and cosine
squares on the fixed plateau, with no lattice condition on the carrier. -/
theorem pilotRimSquare_lower_of_plateau (f : TT) {r K : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hLarge : 2*Real.pi ≤ K*r)
    {y p : Space3} (hp : ‖p‖ = K)
    {A E : ℝ}
    (hBound : ∀ q ∈ ball y (r/2), A * (Real.cos ⟪p,q⟫_ℝ)^2 ≤ 2*pilotRimSquare r f q + E) :
    (4*Real.pi/3)/4^3 * (A-2*E) ≤ 4 * flat (f,0) (f,0) := by
  let v : Space3 := (Real.pi/(2*K^2)) • p
  have hv : ‖v‖ ≤ r/4 := by
    dsimp [v]
    rw [norm_smul,Real.norm_of_nonneg (by positivity),hp,
      show Real.pi/(2*K^2)*K = Real.pi/(2*K) by field_simp]
    exact (div_le_iff₀ (mul_pos (by norm_num) hK)).mpr (by nlinarith only [hLarge])
  have hShift : ⟪p,v⟫_ℝ = Real.pi/2 := by
    dsimp [v]
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hp]
    field_simp
  let S := ball y (r/4)
  have hPair (q : Space3) (hq : q ∈ S) : A - 2*E ≤
      2*pilotRimSquare r f q + 2*pilotRimSquare r f (q+v) := by
    have hq' : q ∈ ball y (r/2) :=
      ball_subset_ball (by linarith only [hr]) hq
    have hq'' : q+v ∈ ball y (r/2) := by
      have h := norm_add_le (q-y) v
      have hqr : ‖q - y‖ < r/4 := by
        simpa only [S, mem_ball, dist_eq_norm] using hq
      rw [mem_ball, dist_eq_norm]
      rw [show q+v-y = q-y+v by abel]
      linarith only [h,hqr,hv]
    have h₀ := hBound q hq'
    have h₁ := hBound (q+v) hq''
    rw [inner_add_right,hShift,Real.cos_add_pi_div_two,neg_sq] at h₁
    have hTrig := congrArg (A * ·) (Real.sin_sq_add_cos_sq ⟪p,q⟫_ℝ)
    linarith only [h₀,h₁,show A * Real.sin ⟪p,q⟫_ℝ ^ 2 + A * Real.cos ⟪p,q⟫_ℝ ^ 2 = A by
      simpa only [mul_add, mul_one] using hTrig]
  have hI := pilotRimSquare_integrable r f
  have hJ := hI.comp_add_right v
  have hSum := (hI.const_mul 2).add (hJ.const_mul 2)
  have hConst : IntegrableOn (fun _ : Space3 => A-2*E) S :=
    integrableOn_const measure_ball_lt_top.ne
  have hInequality := integral_mono_ae hConst hSum.restrict
    (ae_restrict_of_forall_mem (μ := volume) (show MeasurableSet S from measurableSet_ball) hPair)
  simp only [Pi.add_apply] at hInequality
  rw [setIntegral_const,smul_eq_mul,rim_volume_ball y (by positivity : 0 ≤ r/4)] at hInequality
  have hS₀ := integral_mono_measure (Measure.restrict_le_self (s := S))
    (ae_of_all _ fun q => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (pilotRimSquare_nonneg r f q))
    (hI.const_mul 2)
  have hS₁ := integral_mono_measure (Measure.restrict_le_self (s := S))
    (ae_of_all _ fun q => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (pilotRimSquare_nonneg r f (q+v)))
    (hJ.const_mul 2)
  rw [integral_add (hI.const_mul 2).restrict (hJ.const_mul 2).restrict,
    integral_const_mul, integral_const_mul] at hInequality
  simp only [integral_const_mul, integral_pilotRimSquare hr.le] at hS₀
  simp only [integral_const_mul, integral_add_right_eq_self (pilotRimSquare r f),
    integral_pilotRimSquare hr.le] at hS₁
  apply (mul_le_mul_iff_right₀ (pow_pos hr 3)).mp
  linarith only [hInequality,hS₀,hS₁,
    show r^3 * ((4*Real.pi/3)/4^3 * (A-2*E)) = (r/4)^3 * (4*Real.pi/3) * (A-2*E) by ring,
    show r^3 * (4*flat (f,0) (f,0)) = 2*(r^3*flat (f,0) (f,0))+2*(r^3*flat (f,0) (f,0)) by ring]

/-- The envelope upper bound integrates over the same physical support ball. -/
theorem pilotRimSquare_upper_of_support (f : TT) (y : Space3) {r C : ℝ} (hr : 0 < r)
    (hSupport : Canonical.StationSources.tensorSite f ⊆ closedBall y r)
    (hBound : ∀ i j q, ‖(r*Real.sqrt r)*f.val i j q‖ ≤ C) :
    flat (f,0) (f,0) ≤ 9*C^2*(4*Real.pi/3) := by
  have hZero (q : Space3) (hq : q ∉ closedBall y r) : pilotRimSquare r f q = 0 := by
    have hz (i j : Axis) : f.val i j q = 0 := by
      by_contra hh
      exact hq (hSupport (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,
        subset_closure (s := Function.support (f.val i j)) hh⟩⟩))
    simp [pilotRimSquare,hz]
  have hSq (q : Space3) : pilotRimSquare r f q ≤ 9*C^2 := by
    unfold pilotRimSquare
    calc
      _ ≤ ∑ _ : Axis, ∑ _ : Axis, C^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        have h := pow_le_pow_left₀ (norm_nonneg _) (hBound i j q) 2
        simpa only [Real.norm_eq_abs,sq_abs] using h
      _ = _ := by norm_num [Fintype.card_fin]; ring
  have hEq : (closedBall y r).indicator (pilotRimSquare r f) = pilotRimSquare r f :=
    indicator_eq_self.mpr fun q hq => by
      by_contra hOut
      exact hq (hZero q hOut)
  have hConst : IntegrableOn (fun _ : Space3 => 9*C^2) (closedBall y r) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hIntegral := integral_mono (pilotRimSquare_integrable r f).restrict hConst hSq
  rw [setIntegral_const,smul_eq_mul,rim_volume_closedBall y hr.le,
    ← integral_indicator measurableSet_closedBall,hEq,integral_pilotRimSquare hr.le] at hIntegral
  apply (mul_le_mul_iff_right₀ (pow_pos hr 3)).mp
  exact hIntegral.trans_eq (by ring)

end QG.Scalar.Measurements.Stations
