import QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
import QG.Scalar.Scattering.Collision.Generators.CountAnalytic
import QG.Scalar.Scattering.RadialRegistration
import QG.Spectral.SparseDisplacement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Cast

/-! Short Stone flights preserve a doubled count cutoff up to an exponential error. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false

/-- A generator that raises the count by at most one and has linear count
price gives an exponentially small tail beyond twice the input count. -/
theorem newton_ray_short_count (c : Constants) {G : Spectrum completedHilbert}
    {U : ℝ → Unitary completedHilbert completedHilbert} (hU : Stone G U)
    {C : ℝ} (hC : 0 ≤ C) (N : ℕ)
    (hstep : ∀ n ≥ N, ∀ v : completedHilbert.E, finiteCount (base c) n v →
      ∃ w, Graph G.operator v w ∧ finiteCount (base c) (n+1) w ∧
        ‖w‖ ≤ C * ((n : ℝ) + 1) * ‖v‖)
    {t : ℝ} (ht : |t| * C ≤ 1/8) {u : completedHilbert.E} (hu : finiteCount (base c) N u) :
    let A : Spectrum completedHilbert := (base c).F.number
    ‖U t u - A.P (Iic ((2*N : ℕ) : ℝ)) (U t u)‖ ≤
      (1/2 : ℝ)^N * ‖u‖ := by
  intro A
  let grade (n : ℕ) (v : completedHilbert.E) := N ≤ n ∧ finiteCount (base c) n v
  obtain ⟨v, hv, hCount, hGraph, hNorm, _⟩ := exists_count_analytic_orbit G.operator grade N
    (u := u) ⟨le_rfl, hu⟩ hC (by
      rintro n w ⟨hn, hw⟩
      obtain ⟨z, hz, hzCount, hzNorm⟩ := hstep n hn w hw
      exact ⟨z, hz, ⟨hn.trans (Nat.le_succ n), hzCount⟩, hzNorm⟩)
  let B := Iic ((2*N : ℕ) : ℝ)
  have hB : MeasurableSet B := measurableSet_Iic
  let Q := A.P Bᶜ
  have hTail (w : completedHilbert.E) : w - A.P B w = Q w := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (outer_projection_compl A hB w).symm
  let F (k : ℕ) (s : ℝ) := ((t : ℂ) * Complex.I)^k • Q (U (t*s) (v k))
  have hDeriv (k : ℕ) (s : ℝ) : HasDerivAt (F k) (F (k+1) s) s := by
    have hLinear : HasDerivAt (fun r : ℝ => t*r) t s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul t
    have hCurve := ((stoneAlong hU (hGraph k) (t*s)).2.scomp s hLinear)
    have hMapped : HasDerivAt (fun r : ℝ => Q (U (t*r) (v k)))
        (Q (t • (Complex.I • U (t*s) (v (k+1))))) s :=
      (Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hCurve
    have hScaled := hMapped.const_smul (((t : ℂ) * Complex.I)^k)
    change HasDerivAt (F k) _ s at hScaled
    convert hScaled using 1
    simp only [F, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal,
      map_smul, pow_succ, mul_smul]
  have hAtZero (w : completedHilbert.E) : U 0 w = w := by
    rw [hU.1]
    change G.bounded (wave 0) w = w
    rw [waveZero, boundedOne]
  have hZero (k : ℕ) (hk : k < N) : F k 0 = 0 := by
    have hvk := finiteCount_mono (by omega : N+k ≤ 2*N) (hCount k).2
    change A.P B (v k) = v k at hvk
    simp only [F, mul_zero, hAtZero, ← hTail, hvk, sub_self, smul_zero]
  let M := |t|^N * ‖v N‖
  have hBound (s : ℝ) : ‖F N s‖ ≤ M := by
    simp only [F, M, norm_smul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact ((fromSpectral A).toEvents.contract hB.compl _).trans_eq ((U (t*s)).norm_map (v N))
  have hTaylor (r k : ℕ) (hk : k+r = N) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖F k s‖ ≤ M * s^r / (r.factorial : ℝ) := by
    induction r generalizing k s with
    | zero =>
      have hkN : k = N := by omega
      simpa only [hkN, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] using hBound s
    | succ r ih =>
      have hCompare (x : ℝ) : HasDerivAt (fun q : ℝ => M * q^(r+1) / ((r+1).factorial : ℝ))
          (M * x^r / (r.factorial : ℝ)) x := by
        convert ((((hasDerivAt_id' x).pow (r+1)).const_mul M).div_const
          ((r+1).factorial : ℝ)) using 1
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        field_simp
      have hInit : ‖F k 0‖ ≤ M * (0 : ℝ)^(r+1) / ((r+1).factorial : ℝ) := by
        simp only [hZero k (by omega), norm_zero, zero_pow (Nat.succ_ne_zero r), mul_zero, zero_div, le_refl]
      exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (fun x _ => (hDeriv k x).continuousAt.continuousWithinAt)
        (fun x _ => (hDeriv k x).hasDerivWithinAt) hInit hCompare
        (fun x hx => ih (k+1) (by omega) ⟨hx.1, hx.2.le⟩) hs
  have hEstimate := hTaylor N 0 (zero_add N) (right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
  have hStart : F 0 1 = Q (U t u) := by simp only [F, pow_zero, mul_one, hv, one_smul]
  rw [hStart, one_pow, mul_one] at hEstimate
  have hChoose : ((N+N).choose N : ℝ) ≤ (4 : ℝ)^N := calc
    _ ≤ (2 : ℝ)^(N+N) := by exact_mod_cast Nat.choose_le_two_pow (N+N) N
    _ = _ := by rw [pow_add, ← mul_pow]; norm_num
  change ‖U t u - A.P B (U t u)‖ ≤ _
  rw [hTail]
  calc
    _ ≤ M / (N.factorial : ℝ) := hEstimate
    _ ≤ |t|^N * (C^N * ((N+N).factorial / (N.factorial : ℝ)) * ‖u‖) / (N.factorial : ℝ) := by
      dsimp only [M]
      gcongr
      exact hNorm N
    _ = (|t| * C)^N * ((N+N).choose N : ℝ) * ‖u‖ := by
      simp only [Nat.cast_add_choose, mul_pow, div_eq_mul_inv, mul_inv]
      ring
    _ ≤ (1/8 : ℝ)^N * (4 : ℝ)^N * ‖u‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (by positivity) ht _) hChoose (by positivity) (by positivity))
      (norm_nonneg _)
    _ = _ := by rw [← mul_pow]; norm_num

end QG.Scalar.Laboratory
