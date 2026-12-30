import QG.Scalar.Geometry.Flow.EnergyCoercive
import QG.Scalar.Geometry.Dirichlet.WeakJets
import QG.Scalar.Geometry.Dirichlet.SolvedCurve

/-! The differentiated Hessian energy of a linearized variation. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

variable {c : Constants} {B : StationaryEnergy c}

/-- The physical quadratic form of the reduced Hessian. -/
def StationaryEnergy.variationEnergy (B : StationaryEnergy c) (y v : Amp) : ℝ :=
  fderiv ℝ (fderiv ℝ B.e) (coordinates 2 y) (coordinates 2 v) (coordinates 2 v)

private theorem hessian_derivative_jet (G : PhaseGradient B) {y v w : Amp}
    (hy : inBall G.radius y) (hv : X 2 v) (hw : X 2 w) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ B.e)) (coordinates 2 y)
        (coordinates 2 v) (coordinates 2 w) (coordinates 2 w) =
      2 * (pairAmp (G.jet y (Fin.snoc (fun _ : Fin 1 => v) w)) w).re := by
  let u : Fin 2 → Amp := Fin.snoc (fun _ : Fin 1 => v) w
  have hu (i : Fin 2) : X 2 (u i) :=
    Fin.lastCases (by simpa only [u, Fin.snoc_last] using hw)
      (fun j => by simpa only [u, Fin.snoc_castSucc] using hv) i
  have h := G.jet_pair hy hu hw
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last] at h
  rw [show coordinates 2 ∘ u = Fin.snoc (fun _ : Fin 1 => coordinates 2 v) (coordinates 2 w) by
    simp only [u, Fin.comp_snoc]
    rfl,
    iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last, iteratedFDeriv_one_apply] at h
  exact h

private theorem hessian_derivative_bound (G : PhaseGradient B) {y v w : Amp}
    (hy : inBall G.radius y) (hv : X 2 v) (hw : X 2 w) :
    |fderiv ℝ (fderiv ℝ (fderiv ℝ B.e)) (coordinates 2 y)
      (coordinates 2 v) (coordinates 2 w) (coordinates 2 w)| ≤
      2 * ‖iteratedFDeriv ℝ 2 (physicalRiesz ∘ G.load) (coordinates 2 y)‖ *
        ‖coordinates 2 v‖ * normAmp w ^ 2 := by
  rw [hessian_derivative_jet G hy hv hw, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  let u : Fin 1 → Amp := fun _ => v
  have hwp := amplitude_norm_of_X hw
  have hj := G.jet_weak_last hy (u := u) (fun _ => hv) hw
  simp only [Fin.prod_univ_one, u] at hj
  have hjp := (amplitude_norm_of_X (G.jet_X y (Fin.snoc u w))).1
  have hpair := (Complex.abs_re_le_norm _).trans (pair_bound hjp hwp.1)
  calc
    _ ≤ 2 * ((‖iteratedFDeriv ℝ 2 (physicalRiesz ∘ G.load) (coordinates 2 y)‖ *
        ‖coordinates 2 v‖ * normAmp w) * normAmp w) :=
      mul_le_mul_of_nonneg_left (hpair.trans (mul_le_mul_of_nonneg_right hj (Real.sqrt_nonneg _))) zero_le_two
    _ = _ := by ring

namespace PhaseGradient
variable (G : PhaseGradient B)

/-- Along a differentiable variation, the two velocity terms of the
Hessian energy reduce to the given forcing pairing. -/
theorem variation_energy_hasDerivAt {y v : ℝ → Amp} {t : ℝ} {a b h : Amp}
    (hy : inBall G.radius (y t)) (hv : X 2 (v t)) (hb : X 2 b)
    (hY : HasDerivAt (coordinates 2 ∘ y) (coordinates 2 a) t)
    (hV : HasDerivAt (coordinates 2 ∘ v) (coordinates 2 b) t)
    (hpair : (pairAmp (G.linearization (y t) (v t)) b).re =
      (pairAmp (G.linearization (y t) (v t)) h).re) :
    HasDerivAt (fun τ => B.variationEnergy (y τ) (v τ))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ B.e)) (coordinates 2 (y t))
        (coordinates 2 a) (coordinates 2 (v t)) (coordinates 2 (v t)) +
          4 * (pairAmp (G.linearization (y t) (v t)) h).re) t := by
  let H := fderiv ℝ (fderiv ℝ B.e)
  have hH : HasDerivAt (H ∘ coordinates 2 ∘ y)
      (fderiv ℝ H (coordinates 2 (y t)) (coordinates 2 a)) t :=
    (G.energy_analytic hy).fderiv.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt t hY
  have hsum : H (coordinates 2 (y t)) (coordinates 2 b) (coordinates 2 (v t)) +
      H (coordinates 2 (y t)) (coordinates 2 (v t)) (coordinates 2 b) =
        4 * (pairAmp (G.linearization (y t) (v t)) h).re := by
    rw [show H = fderiv ℝ (fderiv ℝ B.e) from rfl,
      G.hessian_eq hy hb hv, G.hessian_eq hy hv hb, G.symmetric hy hb hv, hpair]
    ring
  refine ((hH.clm_apply hV).clm_apply hV).congr_deriv ?_
  change ((fderiv ℝ H (coordinates 2 (y t)) (coordinates 2 a) (coordinates 2 (v t)) +
        H (coordinates 2 (y t)) (coordinates 2 b)) (coordinates 2 (v t))) +
      H (coordinates 2 (y t)) (coordinates 2 (v t)) (coordinates 2 b) =
    fderiv ℝ H (coordinates 2 (y t)) (coordinates 2 a) (coordinates 2 (v t)) (coordinates 2 (v t)) +
      4 * (pairAmp (G.linearization (y t) (v t)) h).re
  rw [add_apply, add_assoc, hsum]

private theorem variation_norm_add_le {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) :
    normAmp (u + v) ≤ normAmp u + normAmp v := by
  rw [← ampLp_norm (amplitude_add hu hv), ampLp_add hu hv, ← ampLp_norm hu, ← ampLp_norm hv]
  exact norm_add_le _ _

/-- A uniform local growth inequality for the physical variation energy. -/
theorem variation_energy_growth :
    ∃ r > 0, r ≤ G.radius ∧ ∃ K > 0,
      ∀ {y v : ℝ → Amp} {t : ℝ} {a b h : Amp},
        inBall r (y t) → X 2 (v t) → X 2 a → X 2 b → X 2 h →
        HasDerivAt (coordinates 2 ∘ y) (coordinates 2 a) t →
        HasDerivAt (coordinates 2 ∘ v) (coordinates 2 b) t →
        (pairAmp (G.linearization (y t) (v t)) b).re =
          (pairAmp (G.linearization (y t) (v t)) h).re →
        ∃ d, HasDerivAt (fun τ => B.variationEnergy (y τ) (v τ)) d t ∧
          |d| ≤ K * ‖coordinates 2 a‖ * normAmp (v t) ^ 2 + 8 * normAmp h * normAmp (v t) := by
  obtain ⟨rJ, hrJ, hrJG, C, hC, hjet⟩ := G.jet_bounds 2
  obtain ⟨rW, hrW, _, L, hL, hweak⟩ := G.weak_bound
  let r := min rJ (min rW (1 / L))
  have hrJ' : r ≤ rJ := min_le_left _ _
  have hrW' : r ≤ rW := (min_le_right ..).trans (min_le_left ..)
  have hrL : r ≤ 1 / L := (min_le_right ..).trans (min_le_right ..)
  have hrG : r ≤ G.radius := hrJ'.trans hrJG
  refine ⟨r, lt_min hrJ (lt_min hrW (one_div_pos.mpr hL)), hrG, 2 * C, mul_pos zero_lt_two hC, ?_⟩
  intro y v t a b h hy hv ha hb hh hY hV hpair
  let S := G.linearization (y t) (v t)
  have hS : X 2 S := G.linearization_X _ _
  have hball {q : ℝ} (hq : r ≤ q) : inBall q (y t) := ⟨hy.1, hy.2.trans_le hq⟩
  have hN : 0 ≤ normAmp (v t) := Real.sqrt_nonneg _
  have hLx : L * xNorm 2 (y t) ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp (hy.2.le.trans hrL)
  have hSV : normAmp S ≤ 2 * normAmp (v t) := by
    calc
      _ = normAmp ((S - v t) + v t) := by rw [sub_add_cancel]
      _ ≤ normAmp (S - v t) + normAmp (v t) := variation_norm_add_le
        (amplitude_norm_of_X (x_sub hS hv)).1 (amplitude_norm_of_X hv).1
      _ ≤ L * xNorm 2 (y t) * normAmp (v t) + normAmp (v t) :=
        add_le_add (hweak (y t) (hball hrW') (v t) hv) le_rfl
      _ ≤ _ := by
        rw [two_mul]
        exact add_le_add (mul_le_of_le_one_left hN hLx) le_rfl
  have hthird := hessian_derivative_bound G (hball hrG) ha hv
  have hthird' :
      |fderiv ℝ (fderiv ℝ (fderiv ℝ B.e)) (coordinates 2 (y t))
        (coordinates 2 a) (coordinates 2 (v t)) (coordinates 2 (v t))| ≤
          (2 * C) * ‖coordinates 2 a‖ * normAmp (v t) ^ 2 := by
    refine hthird.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hjet _ (hball hrJ') 2 le_rfl) zero_le_two) (norm_nonneg _)) (sq_nonneg _)
  have hforce :
      |4 * (pairAmp S h).re| ≤ 8 * normAmp h * normAmp (v t) := by
    have hbnd := (Complex.abs_re_le_norm _).trans
      (pair_bound (amplitude_norm_of_X hS).1 (amplitude_norm_of_X hh).1)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    calc
      _ ≤ 4 * ((2 * normAmp (v t)) * normAmp h) :=
        mul_le_mul_of_nonneg_left (hbnd.trans (mul_le_mul_of_nonneg_right hSV (Real.sqrt_nonneg _))) (by norm_num)
      _ = _ := by ring
  exact ⟨_, G.variation_energy_hasDerivAt (hball hrG) hv hb hY hV hpair,
    (abs_add_le _ _).trans (add_le_add hthird' hforce)⟩

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
