import QG.Scalar.Geometry.Dirichlet.RelativeSlope
import QG.Scalar.Geometry.Dirichlet.SolvedCurve
import QG.Scalar.Geometry.Flow.Composition
import Mathlib.Analysis.ODE.Gronwall

/-! Differential control of the relative energy along two solved trajectories. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- Skewness leaves only the common-translation derivative of relative
energy, evaluated at the speed of the reference curve. -/
theorem relative_hasDerivAt {s T : ℝ} {y z : Amp} {u v : ℝ → Amp}
    (hs : s ≤ G.radius) (hu : solves s G.grad y u T) (hv : solves s G.grad z v T)
    {t : ℝ} (ht : t ∈ Icc (-T) T) :
    let p := coordinates 2 (u t)
    let q := coordinates 2 (v t)
    let b := coordinates 2 (vectorField (G.grad (v t)))
    HasDerivAt (fun t => B.relative (coordinates 2 (u t)) (coordinates 2 (v t)))
      (fderiv ℝ B.e p b - fderiv ℝ B.e q b - fderiv ℝ (fderiv ℝ B.e) q b (p - q)) t := by
  let P (τ : ℝ) := coordinates 2 (u τ)
  let Q (τ : ℝ) := coordinates 2 (v τ)
  let a := coordinates 2 (vectorField (G.grad (u t)))
  let b := coordinates 2 (vectorField (G.grad (v t)))
  have huG : inBall G.radius (u t) := ⟨(hu.2 t ht).1.1, (hu.2 t ht).1.2.trans_le hs⟩
  have hvG : inBall G.radius (v t) := ⟨(hv.2 t ht).1.1, (hv.2 t ht).1.2.trans_le hs⟩
  have hp := G.energy_analytic huG
  have hq := G.energy_analytic hvG
  have hP : HasDerivAt P a t := solves_coordinates_hasDerivAt hu 2 t ht
  have hQ : HasDerivAt Q b t := solves_coordinates_hasDerivAt hv 2 t ht
  have hEP := hp.differentiableAt.hasFDerivAt.comp_hasDerivAt t hP
  have hEQ := hq.differentiableAt.hasFDerivAt.comp_hasDerivAt t hQ
  have hDQ := hq.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt t hQ
  have hD : HasDerivAt (fun τ => B.relative (P τ) (Q τ))
      (fderiv ℝ B.e (P t) a - fderiv ℝ B.e (Q t) b -
        (fderiv ℝ (fderiv ℝ B.e) (Q t) b (P t - Q t) + fderiv ℝ B.e (Q t) (a - b))) t := by
    simpa only [StationaryEnergy.relative, Function.comp_apply, Pi.sub_apply] using!
      (hEP.sub hEQ).sub (hDQ.clm_apply (hP.sub hQ))
  have haX : X 2 (vectorField (G.grad (u t))) := ((hu.2 t ht).2.2 2).1
  have hbX : X 2 (vectorField (G.grad (v t))) := ((hv.2 t ht).2.2 2).1
  have hskew : fderiv ℝ B.e (P t) a - fderiv ℝ B.e (Q t) a =
      fderiv ℝ B.e (P t) b - fderiv ℝ B.e (Q t) b := by
    change fderiv ℝ B.e (coordinates 2 (u t)) (coordinates 2 (vectorField (G.grad (u t)))) -
      fderiv ℝ B.e (coordinates 2 (v t)) (coordinates 2 (vectorField (G.grad (u t)))) =
      fderiv ℝ B.e (coordinates 2 (u t)) (coordinates 2 (vectorField (G.grad (v t)))) -
      fderiv ℝ B.e (coordinates 2 (v t)) (coordinates 2 (vectorField (G.grad (v t))))
    rw [G.slope_eq huG haX, G.slope_eq hvG haX, G.slope_eq huG hbX, G.slope_eq hvG hbX]
    linarith only [vectorField_pair_skew (G.grad (u t)) (G.grad (u t)),
      vectorField_pair_skew (G.grad (v t)) (G.grad (v t)),
      vectorField_pair_skew (G.grad (u t)) (G.grad (v t))]
  have heq : fderiv ℝ B.e (P t) a - fderiv ℝ B.e (Q t) b -
        (fderiv ℝ (fderiv ℝ B.e) (Q t) b (P t - Q t) + fderiv ℝ B.e (Q t) (a - b)) =
      fderiv ℝ B.e (P t) b - fderiv ℝ B.e (Q t) b -
        fderiv ℝ (fderiv ℝ B.e) (Q t) b (P t - Q t) := by
    rw [map_sub (fderiv ℝ B.e (Q t)) a b]
    linarith only [hskew]
  rw [heq] at hD
  exact hD


/-- Coercivity and the relative-energy differential inequality hold on
one ball for every solution paired with a bounded-speed reference. -/
theorem relative_flow_bound :
    ∃ r > 0, r ≤ G.radius ∧ ∃ K > 0,
      ∀ {s T M : ℝ} {y z : Amp} {u v : ℝ → Amp},
        s ≤ r → solves s G.grad y u T → solves s G.grad z v T →
        (∀ t, |t| ≤ T → ‖coordinates 2 (vectorField (G.grad (v t)))‖ ≤ M) →
        ∀ t, |t| ≤ T →
          let f (τ : ℝ) := B.relative (coordinates 2 (u τ)) (coordinates 2 (v τ))
          normAmp (u t - v t) ^ 2 / 2 ≤ f t ∧ f t ≤ 2 * normAmp (u t - v t) ^ 2 ∧
            HasDerivAt f (deriv f t) t ∧ |deriv f t| ≤ 2 * K * max 0 M * f t := by
  obtain ⟨r, hr, hrG, K, hK, hrel⟩ := G.relative_bounds
  refine ⟨r, hr, hrG, K, hK, ?_⟩
  intro s T M y z u v hs hu hv hM t ht
  have ht' := abs_le.mp ht
  have hub : inBall r (u t) := ⟨(hu.2 t ht').1.1, (hu.2 t ht').1.2.trans_le hs⟩
  have hvb : inBall r (v t) := ⟨(hv.2 t ht').1.1, (hv.2 t ht').1.2.trans_le hs⟩
  have hspan := hrel (u t) (v t) hub hvb
  have h := G.relative_hasDerivAt (hs.trans hrG) hu hv ht'
  let f (τ : ℝ) := B.relative (coordinates 2 (u τ)) (coordinates 2 (v τ))
  let a := vectorField (G.grad (v t))
  have ha : X 2 a := ((hv.2 t ht').2.2 2).1
  have hrem := hspan.2.2 a ha
  have hd := h.deriv
  refine ⟨hspan.1, hspan.2.1, hd.symm ▸ h, ?_⟩
  change |deriv f t| ≤ _
  rw [hd]
  have hMa : ‖coordinates 2 a‖ ≤ max 0 M := (hM t ht).trans (le_max_right _ _)
  have hstep : normAmp (u t - v t) ^ 2 ≤ 2 * f t := by
    have hlow : normAmp (u t - v t) ^ 2 / 2 ≤ f t := hspan.1
    linarith only [hlow]
  calc
    _ ≤ K * ‖coordinates 2 a‖ * normAmp (u t - v t) ^ 2 := hrem
    _ ≤ K * max 0 M * normAmp (u t - v t) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMa hK.le) (sq_nonneg _)
    _ ≤ K * max 0 M * (2 * f t) := mul_le_mul_of_nonneg_left hstep
      (mul_nonneg hK.le (le_max_left _ _))
    _ = _ := by ring

private theorem gronwall_two_sided {f f' : ℝ → ℝ} {C T : ℝ}
    (hD : ∀ t ∈ Icc (-T) T, HasDerivAt f (f' t) t)
    (hB : ∀ t ∈ Icc (-T) T, ‖f' t‖ ≤ C * ‖f t‖)
    {t : ℝ} (ht : |t| ≤ T) : ‖f t‖ ≤ ‖f 0‖ * Real.exp (C * |t|) := by
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have hforward {g g' : ℝ → ℝ}
      (hg : ∀ x ∈ Icc (0 : ℝ) T, HasDerivAt g (g' x) x)
      (hgb : ∀ x ∈ Icc (0 : ℝ) T, ‖g' x‖ ≤ C * ‖g x‖)
      (x : ℝ) (hx : x ∈ Icc (0 : ℝ) T) : ‖g x‖ ≤ ‖g 0‖ * Real.exp (C * x) := by
    simpa only [gronwallBound_ε0, sub_zero] using
      norm_le_gronwallBound_of_norm_deriv_right_le (ε := 0)
        (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hg x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
        (le_refl ‖g 0‖) (fun x hx => by simpa only [add_zero] using hgb x (Ico_subset_Icc_self hx)) x hx
  by_cases hpos : 0 ≤ t
  · rw [abs_of_nonneg hpos] at ht ⊢
    have hmem (x : ℝ) (hx : x ∈ Icc (0 : ℝ) T) : x ∈ Icc (-T) T :=
      ⟨(neg_nonpos.mpr hT).trans hx.1, hx.2⟩
    exact hforward (fun x hx => hD x (hmem x hx)) (fun x hx => hB x (hmem x hx)) t ⟨hpos, ht⟩
  · have hneg := le_of_not_ge hpos
    rw [abs_of_nonpos hneg] at ht ⊢
    have hmem (x : ℝ) (hx : x ∈ Icc (0 : ℝ) T) : -x ∈ Icc (-T) T :=
      ⟨neg_le_neg hx.2, (neg_nonpos.mpr hx.1).trans hT⟩
    have hd (x : ℝ) (hx : x ∈ Icc (0 : ℝ) T) :
        HasDerivAt (fun x => f (-x)) (-f' (-x)) x := by
      simpa only [Function.comp_apply, Pi.neg_apply, mul_neg, mul_one] using!
        (hD (-x) (hmem x hx)).comp x (hasDerivAt_id' x).neg
    have hb (x : ℝ) (hx : x ∈ Icc (0 : ℝ) T) : ‖-f' (-x)‖ ≤ C * ‖f (-x)‖ := by
      rw [norm_neg]
      exact hB (-x) (hmem x hx)
    simpa only [neg_neg, neg_zero] using hforward hd hb (-t) ⟨neg_nonneg.mpr hneg, ht⟩


/-- A bounded-speed reference controls the physical L² distance to any
other solved trajectory with initial data in the same local ball. -/
theorem stability_bound :
    ∃ r > 0, r ≤ G.radius ∧ ∃ K > 0,
      ∀ {s T M : ℝ} {y z : Amp} {u v : ℝ → Amp},
        s ≤ r → solves s G.grad y u T → solves s G.grad z v T →
        (∀ t, |t| ≤ T → ‖coordinates 2 (vectorField (G.grad (v t)))‖ ≤ M) →
        ∀ t, |t| ≤ T →
          normAmp (u t - v t) ≤ 2 * normAmp (y - z) * Real.exp (K * max 0 M * |t|) := by
  obtain ⟨r, hr, hrG, K, hK, hflow⟩ := G.relative_flow_bound
  refine ⟨r, hr, hrG, K, hK, ?_⟩
  intro s T M y z u v hs hu hv hM t ht
  let f (τ : ℝ) := B.relative (coordinates 2 (u τ)) (coordinates 2 (v τ))
  have hF (τ : ℝ) (hτ : |τ| ≤ T) :=
    hflow hs hu hv hM τ hτ
  have hpos (τ : ℝ) (hτ : |τ| ≤ T) : 0 ≤ f τ :=
    (div_nonneg (sq_nonneg _) zero_le_two).trans (hF τ hτ).1
  have hD (τ : ℝ) (hτ : τ ∈ Icc (-T) T) : HasDerivAt f (deriv f τ) τ :=
    (hF τ (abs_le.mpr hτ)).2.2.1
  have hB (τ : ℝ) (hτ : τ ∈ Icc (-T) T) :
      ‖deriv f τ‖ ≤ (2 * K * max 0 M) * ‖f τ‖ := by
    have h := abs_le.mpr hτ
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos τ h)] using (hF τ h).2.2.2
  let C := 2 * K * max 0 M
  have h0 : |(0 : ℝ)| ≤ T := by simpa only [abs_zero] using (abs_nonneg t).trans ht
  have hGr : f t ≤ f 0 * Real.exp (C * |t|) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos t ht), abs_of_nonneg (hpos 0 h0)] using
      gronwall_two_sided hD hB ht
  have hinit : normAmp (u 0 - v 0) = normAmp (y - z) := by
    have h := hu.1.sub hv.1
    simp only [normAmp, realFrame_pair_congr h h]
  have hlow : normAmp (u t - v t) ^ 2 / 2 ≤ f t := (hF t ht).1
  have hhigh : f 0 ≤ 2 * normAmp (y - z) ^ 2 := by
    simpa only [hinit] using (hF 0 h0).2.1
  have hsquare : normAmp (u t - v t) ^ 2 ≤ 4 * normAmp (y - z) ^ 2 * Real.exp (C * |t|) := by
    calc
      _ ≤ 2 * f t := by linarith only [hlow]
      _ ≤ 2 * (f 0 * Real.exp (C * |t|)) := mul_le_mul_of_nonneg_left hGr zero_le_two
      _ ≤ 2 * (2 * normAmp (y - z) ^ 2 * Real.exp (C * |t|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhigh (Real.exp_pos _).le) zero_le_two
      _ = _ := by ring
  have hexp : Real.exp (K * max 0 M * |t|) ^ 2 = Real.exp (C * |t|) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    change K * max 0 M * |t| + K * max 0 M * |t| = 2 * K * max 0 M * |t|
    ring
  refine le_of_pow_le_pow_left₀ (n := 2) (by decide)
    (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.exp_pos _).le)
    (hsquare.trans_eq ?_)
  rw [mul_pow, mul_pow, hexp]
  ring

/-- A solved trajectory with bounded coordinate speed is unique among
all solutions with the same initial amplitude and staying in the local ball. -/
theorem uniqueness_bound :
    ∃ r : ℝ, 0 < r ∧ r ≤ G.radius ∧
      ∀ {s T M : ℝ} {y : Amp} {u v : ℝ → Amp},
        s ≤ r → solves s G.grad y u T → solves s G.grad y v T →
        (∀ t, |t| ≤ T → ‖coordinates 2 (vectorField (G.grad (v t)))‖ ≤ M) →
        ∀ t, |t| ≤ T → u t =ᵐ[volume] v t := by
  obtain ⟨r, hr, hrG, K, _, hstable⟩ := G.stability_bound
  refine ⟨r, hr, hrG, ?_⟩
  intro s T M y u v hs hu hv hM t ht
  have h := hstable hs hu hv hM t ht
  rw [sub_self, normAmp_zero, mul_zero, zero_mul] at h
  have hn : normAmp (u t - v t) = 0 := h.antisymm (Real.sqrt_nonneg _)
  have ht' := abs_le.mp ht
  have hX := x_sub (hu.2 t ht').1.1 (hv.2 t ht').1.1
  exact (norm_eq_zero_ae (amplitude_norm_of_X hX).1 hn).mono fun k hk => sub_eq_zero.mp hk

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
