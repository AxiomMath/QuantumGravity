import QG.Scalar.Measurements.Area.Resolvent.AreaExteriorOrbitCost
import QG.Scalar.Measurements.Area.Resolvent.AreaPhysicalWeylError
import QG.Scalar.Measurements.Area.Resolvent.AreaScalarDualWindow

/-! The two upper resolvent trial columns on a growing physical comparison window. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Recognition QG.Boson
open scoped Topology

namespace QG.Scalar.Laboratory

open private amplitude_limit from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

variable {c : Constants} {x : Realized c}

private theorem normAmp_nonneg (f : Amp) : 0 ≤ normAmp f := Real.sqrt_nonneg _

private theorem normAmp_sub_le {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    normAmp (f - g) ≤ normAmp f + normAmp g := by
  rw [← ampLp_norm (amplitude_sub hf hg), ampLp_sub hf hg, ← ampLp_norm hf, ← ampLp_norm hg]
  exact norm_sub_le _ _

private theorem toEnergy_sub (f g : Amp) : toEnergy c (f - g) = toEnergy c f - toEnergy c g := by
  funext k
  exact smul_sub _ _ _

private theorem dilate_sub (L : ℝ) (f g : Amp) :
    dilate L (f - g) = dilate L f - dilate L g := by
  funext k i
  simp [dilate, mul_sub]

private theorem ordinaryExterior_continuous (A : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S b) {L : ℝ} (hL : 0 < L) (f : ℝ → Amp)
    (hf : ∀ t, Amplitude (f t)) (hc : Continuous fun t => ampLp (f t)) (u : x.H.E) :
    Continuous fun t => areaOrdinaryWeyl (x := x) x.J (dilate L (f t)) u := by
  have hD : x.F.D = S.displacement := by unfold Realized.F; rw [hx]; rfl
  have hvalid (t : ℝ) := dilate_valid hL (hf t)
  refine continuous_iff_seqContinuous.mpr fun a t ha => ?_
  have hlimit : L2Limit atTop (fun n => dilate L (f (a n))) (dilate L (f t)) := by
    refine ⟨hvalid t, .of_forall fun n => hvalid (a n), ?_⟩
    have h := (ampLp_tendsto (fun n => hf (a n)) (hf t)).mp ((hc.tendsto t).comp ha)
    simp only [← dilate_sub, normAmp, dilate_pair hL]
    exact h
  simp only [areaOrdinaryWeyl, hD]
  exact (x.J.continuous.tendsto _).comp (QG.Scalar.Fields.ordinary_strong S hlimit (x.J.symm u))

/-- On one logarithmically growing time window the literal vacuum and
difference-label errors are polynomially small in the physical dilation.
Both full time integrals use the same absolute kernel at parameter one. -/
theorem areaExteriorMonopoleOrbit_weyl_budget (A : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S b) (hJ : x.J S.vac = S.vac)
    (w : Field x) (H : Harmonics) (I : Band) {q : ℝ → ℝ} {R : ℝ}
    (hq : ContDiff ℝ 1 q) (hR : ∀ u, R < |u| → q u = 0)
    (g : Amp) (hg : Amplitude g) (hgE : Amplitude (toEnergy c g)) :
    ∃ C > 0, ∀ L ≥ 1,
      let f := areaExteriorMonopoleOrbit c H I q
      let E := fun a => ‖w.W a x.o - areaOrdinaryWeyl (x := x) x.J a x.o‖
      E (dilate L g) ≤ C * L ^ (-1/48 : ℝ) ∧
        (∫ t, ‖areaScalarDualKernel 1 t‖ * E (dilate L (f t))) ≤ C * L ^ (-1/48 : ℝ) ∧
        (∫ t, ‖areaScalarDualKernel 1 t‖ * E (-dilate L (f t) + dilate L g)) ≤
          C * L ^ (-1/48 : ℝ) := by
  obtain ⟨B, hB, hCost⟩ := areaExteriorMonopoleOrbit_cost c H I hq hR
  obtain ⟨D, hD, hWick⟩ := areaPhysicalWeyl_vacuum_error A S b hx hJ w
  let G := B + normAmp g + normAmp (toEnergy c g) + 1
  let k := (Real.sqrt c.hbar)⁻¹
  let C₀ := D * (1 + G)^2 * ((1 + k) * G)
  have hG : 0 < G := by
    dsimp only [G]
    positivity [normAmp_nonneg g, normAmp_nonneg (toEnergy c g)]
  have hk : 0 ≤ k := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀ + 4 / Real.pi, by positivity, fun L hL => ?_⟩
  let f := areaExteriorMonopoleOrbit c H I q
  let E := fun a => ‖w.W a x.o - areaOrdinaryWeyl (x := x) x.J a x.o‖
  let T := Real.log L / (48 * Real.pi)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hT : 0 ≤ T := div_nonneg (Real.log_nonneg hL) (by positivity)
  have hxL : L ^ (-1/16 : ℝ) ≤ L ^ (-1/48 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hTail : Real.exp (-(Real.pi * T)) = L ^ (-1/48 : ℝ) := by
    rw [Real.rpow_def_of_pos hL₀]
    congr 1
    dsimp only [T]
    field_simp [Real.pi_ne_zero]
  have hScaled : L ^ (-1/8 : ℝ) * Real.exp (Real.pi * T)^3 = L ^ (-1/16 : ℝ) := by
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hL₀, Real.rpow_def_of_pos hL₀, ← Real.exp_add]
    congr 1
    dsimp only [T]
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  have hsingle (a : Amp) (ha : Amplitude a) (he : Amplitude (toEnergy c a)) (t : ℝ)
      (hab : normAmp a ≤ G * Real.exp (Real.pi * |t|))
      (hE : normAmp (toEnergy c a) ≤ G * Real.exp (Real.pi * |t|))
      (ht : |t| ≤ T) : E (dilate L a) ≤ C₀ * L ^ (-1/16 : ℝ) := by
    let u := Real.exp (Real.pi * T)
    have hu : 1 ≤ u := Real.one_le_exp (mul_nonneg Real.pi_pos.le hT)
    have hr : Real.exp (Real.pi * |t|) ≤ u :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht Real.pi_pos.le)
    have ha' := hab.trans (mul_le_mul_of_nonneg_left hr hG.le)
    have he' := hE.trans (mul_le_mul_of_nonneg_left hr hG.le)
    have h1 : 1 + normAmp a ≤ (1 + G) * u := by nlinarith only [ha', hu]
    have h2 : normAmp a + k * normAmp (toEnergy c a) ≤ ((1 + k) * G) * u := by
      calc
        _ ≤ G * u + k * (G * u) := add_le_add ha' (mul_le_mul_of_nonneg_left he' hk)
        _ = _ := by ring
    calc
      E (dilate L a) ≤ D * L ^ (-1/8 : ℝ) * (1 + normAmp a)^2 *
          (normAmp a + k * normAmp (toEnergy c a)) := hWick hL₀ ha he
      _ ≤ D * L ^ (-1/8 : ℝ) * ((1 + G) * u)^2 * (((1 + k) * G) * u) := by
        gcongr <;> positivity [normAmp_nonneg a, normAmp_nonneg (toEnergy c a)]
      _ = C₀ * (L ^ (-1/8 : ℝ) * u^3) := by dsimp only [C₀]; ring
      _ = _ := by rw [hScaled]
  have hDomain (t : ℝ) := areaExteriorMonopoleOrbit_domain c H I hq hR t
  have hf (t : ℝ) : Amplitude (f t) := (hDomain t).1
  have he (t : ℝ) : Amplitude (toEnergy c (f t)) := (hDomain t).2.1
  have hG₁ : B + normAmp g ≤ G := by
    dsimp only [G]
    linarith only [normAmp_nonneg (toEnergy c g)]
  have hG₂ : B + normAmp (toEnergy c g) ≤ G := by
    dsimp only [G]
    linarith only [normAmp_nonneg g]
  have hB' : B ≤ G := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hG₁
  have hum (t : ℝ) : 1 ≤ Real.exp (Real.pi * |t|) :=
    Real.one_le_exp (mul_nonneg Real.pi_pos.le (abs_nonneg _))
  have mono (t : ℝ) {a v : ℝ} (ha : 0 ≤ a) (hb : B + a ≤ G)
      (hv : v ≤ B * Real.exp (Real.pi * |t|)) : v + a ≤ G * Real.exp (Real.pi * |t|) :=
    (add_le_add hv (le_mul_of_one_le_right ha (hum t))).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hb (Real.exp_nonneg _))
  have unit (a : Amp) : 0 ≤ E a ∧ E a ≤ 2 := by
    refine ⟨norm_nonneg _, (norm_sub_le _ _).trans_eq ?_⟩
    rw [(w.W a).norm_map, (areaOrdinaryWeyl (x := x) x.J a).norm_map, Cutoffs.vacuumNorm x.D]
    norm_num
  have control : E (dilate L g) ≤ C₀ * L ^ (-1/16 : ℝ) := by
    apply hsingle g hg hgE 0
    · simpa using (le_add_of_nonneg_left hB.le).trans hG₁
    · simpa using (le_add_of_nonneg_left hB.le).trans hG₂
    · simpa using hT
  have weighted (a : ℝ → Amp) (ha : ∀ t, Amplitude (a t))
      (hc : Continuous fun t => ampLp (a t))
      (hLocal : ∀ t ∈ Ioc (-T) T, E (dilate L (a t)) ≤ C₀ * L ^ (-1/16 : ℝ)) :
      (∫ t, ‖areaScalarDualKernel 1 t‖ * E (dilate L (a t))) ≤
        (C₀ + 4 / Real.pi) * L ^ (-1/48 : ℝ) := by
    have hm : AEStronglyMeasurable (fun t => E (dilate L (a t))) volume :=
      ((areaExteriorWeyl_strong_continuous w hL₀ a ha hc x.o).sub
      (ordinaryExterior_continuous A S b hx hL₀ a ha hc x.o)).norm.aestronglyMeasurable
    refine (areaScalarDualKernel_error_le _ T hm (by positivity) (fun t => unit _) hLocal).trans ?_
    rw [hTail]
    calc
      C₀ * L ^ (-1/16 : ℝ) / 2 + 4 * L ^ (-1/48 : ℝ) / Real.pi
          ≤ C₀ * L ^ (-1/48 : ℝ) + 4 * L ^ (-1/48 : ℝ) / Real.pi := by
        exact add_le_add
          ((half_le_self (by positivity)).trans (mul_le_mul_of_nonneg_left hxL hC₀.le)) le_rfl
      _ = _ := by ring
  have hcont := areaExteriorMonopoleOrbit_continuous c H I hq hR
  have hC : C₀ ≤ C₀ + 4 / Real.pi := le_add_of_nonneg_right (by positivity)
  refine ⟨control.trans (mul_le_mul hC hxL (by positivity) (by positivity)),
    weighted f hf hcont (fun t ht => ?_), ?_⟩
  · exact hsingle _ (hf t) (he t) t
      ((hCost t).1.trans (mul_le_mul_of_nonneg_right hB' (Real.exp_nonneg _)))
      ((hCost t).2.trans (mul_le_mul_of_nonneg_right hB' (Real.exp_nonneg _)))
      (abs_le.mpr ⟨ht.1.le, ht.2⟩)
  have hsub (t : ℝ) : Amplitude (g - f t) := amplitude_sub hg (hf t)
  have hcont' : Continuous fun t => ampLp (g - f t) := by
    have h : Continuous (fun t => ampLp g - ampLp (f t)) := continuous_const.sub hcont
    convert h using 1
    exact funext fun t => ampLp_sub hg (hf t)
  have hsecond := weighted (fun t => g - f t) hsub hcont' (fun t ht => ?_)
  · change (∫ t, ‖areaScalarDualKernel 1 t‖ * E (-dilate L (f t) + dilate L g)) ≤ _
    have hEq (t : ℝ) : dilate L (g - f t) = -dilate L (f t) + dilate L g := by
      rw [dilate_sub, sub_eq_add_neg, add_comm]
    simpa only [hEq] using hsecond
  · have heSub : Amplitude (toEnergy c (g - f t)) := by
      rw [toEnergy_sub]
      exact amplitude_sub hgE (he t)
    apply hsingle _ (hsub t) heSub t _ _ (abs_le.mpr ⟨ht.1.le, ht.2⟩)
    · exact (normAmp_sub_le hg (hf t)).trans
        (add_comm (normAmp g) _ ▸ mono t (Real.sqrt_nonneg _) hG₁ (hCost t).1)
    · rw [toEnergy_sub]
      exact (normAmp_sub_le hgE (he t)).trans
        (add_comm (normAmp (toEnergy c g)) _ ▸ mono t (Real.sqrt_nonneg _) hG₂ (hCost t).2)

end QG.Scalar.Laboratory
