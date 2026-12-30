import QG.Scalar.Fields.Newton.Cubic.NewtonCubicDrift
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicGain
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicVelocitySub

/-! The drift of one active cubic shell is Lipschitz on each bounded
weighted label ball at a fixed meeting. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering QG.Scalar.Dynamics.Radiation
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges)
open private weightAmp_budget labelWeight_mono labelWeight_nonneg
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private newtonChargeWeight_abs_le_cap from QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private theorem arc_mul_sub {a b x y M N A B d : ℝ}
    (ha : |a| ≤ M) (hy : |y| ≤ N) (hab : |a-b| ≤ A*d) (hxy : |x-y| ≤ B*d) :
    |a*x-b*y| ≤ (M*B+A*N)*d := by
  calc
    _ = |a*(x-y)+(a-b)*y| := by congr 1; ring
    _ ≤ |a| * |x-y| + |a-b| * |y| := by
      simpa only [abs_mul] using abs_add_le (a*(x-y)) ((a-b)*y)
    _ ≤ M*(B*d)+(A*d)*N := add_le_add
      (mul_le_mul ha hxy (abs_nonneg _) ((abs_nonneg _).trans ha))
      (mul_le_mul hab hy (abs_nonneg _) ((abs_nonneg _).trans hab))
    _ = _ := by ring

private theorem arc_weighted_smul_sub (n : ℕ) {x y : Amp}
    (hx : Amplitude (weightAmp (labelWeight n) x)) (hy : Amplitude (weightAmp (labelWeight n) y))
    {a b M N A B d : ℝ} (ha : |a| ≤ M) (hY : normAmp (weightAmp (labelWeight n) y) ≤ N)
    (hab : |a-b| ≤ A*d) (hxy : normAmp (weightAmp (labelWeight n) (x-y)) ≤ B*d) :
    normAmp (weightAmp (labelWeight n) (a • x-b • y)) ≤ (M*B+A*N)*d := by
  have hDiff : Amplitude (weightAmp (labelWeight n) (x-y)) := by
    rw [weightAmp_sub]
    exact amplitude_sub hx hy
  rw [show a • x-b • y = a • (x-y)+(a-b) • y by module,
    weighted_amp_add, weightAmp_real_smul, weightAmp_real_smul]
  apply (normAmp_add_bound (line_valid hDiff a) (line_valid hy (a-b))).trans
  rw [normAmp_real_smul _ hDiff, normAmp_real_smul _ hy]
  calc
    _ ≤ M*(B*d)+(A*d)*N := add_le_add
      (mul_le_mul ha hxy (Real.sqrt_nonneg _) ((abs_nonneg _).trans ha))
      (mul_le_mul hab hY (Real.sqrt_nonneg _) ((abs_nonneg _).trans hab))
    _ = _ := by ring

private theorem arc_order_zero_le (n : ℕ) {a : Amp} (ha : Amplitude a)
    (hw : Amplitude (weightAmp (labelWeight n) a)) :
    normAmp (weightAmp (labelWeight 0) a) ≤ normAmp (weightAmp (labelWeight n) a) := by
  have h := weightAmp_budget ha (LabelBounds.measurable_labelWeight 0) hw zero_le_one fun k => by
    rw [abs_of_nonneg (labelWeight_nonneg 0 k), abs_of_nonneg (labelWeight_nonneg n k), one_mul]
    exact labelWeight_mono (Nat.zero_le n) k
  simpa only [one_mul] using h.2

private theorem arc_centre_sub {c : Constants} {L B t : ℝ} (ht : |L*t| ≤ 1)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    |newtonProfileCentre c L B t f - newtonProfileCentre c L B t g| ≤
      (normAmp f+normAmp g)*normAmp (f-g) := by
  let b := newtonChargeWeight c L B t
  let F (a : Amp) := weightAmp b a
  have hWeight {a : Amp} (ha : Amplitude a) : Amplitude (F a) ∧ normAmp (F a) ≤ normAmp a := by
    have hOne : weightAmp (fun _ => 1) a = a := by funext k l; simp [weightAmp]
    have hValid : Amplitude (weightAmp (fun _ => 1) a) := hOne.symm ▸ ha
    have ht₂ : (L*t)^2 ≤ 1 := by
      rw [← sq_abs (L*t)]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) ht 2
    simpa only [hOne, one_mul] using
      weightAmp_budget ha (newtonChargeWeight_measurable c L B t) hValid zero_le_one
        (fun k => by simpa only [abs_one, one_mul] using
          (newtonChargeWeight_abs_le_cap c L B t k).trans ht₂)
  have hfg := amplitude_sub hf hg
  obtain ⟨hFf,hFfN⟩ := hWeight hf
  obtain ⟨hFg,_⟩ := hWeight hg
  obtain ⟨hFfg,hFfgN⟩ := hWeight hfg
  have hDiff : F (f-g) = F f-F g := weightAmp_sub b f g
  have hPair : pairAmp f (F f) - pairAmp g (F g) =
      pairAmp (f-g) (F f) + pairAmp g (F (f-g)) := by
    rw [← ampLp_inner hf hFf, ← ampLp_inner hg hFg, ← ampLp_inner hfg hFf,
      ← ampLp_inner hg hFfg, hDiff, ampLp_sub hf hg, ampLp_sub hFf hFg,
      inner_sub_left, inner_sub_right]
    abel
  change |(pairAmp f (F f)).re-(pairAmp g (F g)).re| ≤ _
  rw [← Complex.sub_re, hPair]
  calc
    _ ≤ ‖pairAmp (f-g) (F f) + pairAmp g (F (f-g))‖ := Complex.abs_re_le_norm _
    _ ≤ ‖pairAmp (f-g) (F f)‖ + ‖pairAmp g (F (f-g))‖ := norm_add_le _ _
    _ ≤ normAmp (f-g)*normAmp f + normAmp g*normAmp (f-g) := add_le_add
      ((pair_bound hfg hFf).trans (mul_le_mul_of_nonneg_left hFfN (Real.sqrt_nonneg _)))
      ((pair_bound hg hFfg).trans (mul_le_mul_of_nonneg_left hFfgN (Real.sqrt_nonneg _)))
    _ = _ := by ring

private theorem arc_affine_bounds {δ j : ℝ} (hδ : 0 < δ) (hj : 2 ≤ j) :
    ∃ M ≥ (0:ℝ),
      let ψ := newtonColourAffineFactor δ j
      (∀ x, |ψ x| ≤ M ∧ |deriv ψ x| ≤ M) ∧
      ∀ x y, |ψ x-ψ y| ≤ M*|x-y| ∧ |deriv ψ x-deriv ψ y| ≤ M*|x-y| := by
  obtain ⟨D,hD,hJet⟩ := newtonColourFactor_jet_bound hδ (a := 1) one_pos 2
  let ψ := newtonColourAffineFactor δ j
  let M := D*j^2
  have hψ : ContDiff ℝ ∞ ψ := (newtonColourFactor_smooth hδ (a := 1) one_pos hj).2
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have hDer : ContDiff ℝ 1 (deriv ψ) := hψ₂.deriv'
  have hVal (x : ℝ) : |ψ x| ≤ M := by
    simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using (hJet j hj 0 (by decide) x).2
  have hSlope (x : ℝ) : ‖deriv ψ x‖ ≤ M := by
    simpa only [iteratedDeriv_one] using (hJet j hj 1 (by decide) x).2
  have hSecond (x : ℝ) : ‖deriv (deriv ψ) x‖ ≤ M := by
    have hIter : iteratedDeriv 2 ψ = deriv (deriv ψ) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have h := (hJet j hj 2 le_rfl x).2
    change ‖iteratedDeriv 2 ψ x‖ ≤ M at h
    simpa only [hIter] using h
  refine ⟨M, mul_nonneg hD (sq_nonneg _), fun x => ⟨hVal x, by simpa [Real.norm_eq_abs] using hSlope x⟩, ?_⟩
  intro x y
  constructor
  · simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun a _ => hψ.differentiable (by simp) a) (fun a _ => hSlope a) (mem_univ y) (mem_univ x)
  · simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun a _ => hDer.differentiable_one a) (fun a _ => hSecond a) (mem_univ y) (mem_univ x)

/-- On the order-n weighted ball one active shell has a Lipschitz price
in that same norm. The constant may depend on the shell and meeting. -/
theorem newton_arc_drift_sub {N : ℕ} {c : Constants} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) {δ D : ℝ} (hδ : 0 < δ) (hD : 0 < D) (n j : ℕ)
    {L : ℝ} (hL : 1 ≤ L) {z : Bool} {i : ℕ} (hi : newtonProfileRegion w z L i) :
    ∃ K ≥ (0:ℝ), ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
      (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
      (∀ k, Amplitude (weightAmp (labelWeight k) g)) →
      let price (a : Amp) := normAmp (weightAmp (labelWeight n) a)
      price f ≤ D → price g ≤ D →
      price (newtonCubicDrift C w δ j i hL hf - newtonCubicDrift C w δ j i hL hg) ≤ K*price (f-g) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hj : 2 ≤ w.J i := (by norm_num : (2:ℝ) ≤ 3).trans (w.stage i).1
  let R := idealColourCutRadius w i
  let t := (w.J i)^32/R
  let b := L/R
  have hR := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hb := div_nonneg hL₀.le hR.le
  have ht : |L*t| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hL₀.le (div_nonneg (pow_nonneg (by linarith) _) hR.le))]
    change L * ((w.J i)^32/R) ≤ 1
    rw [← mul_div_assoc]
    exact (div_le_one hR).mpr hi.2.1
  obtain ⟨M,hM,hAffine,hAffineSub⟩ := arc_affine_bounds hδ hj
  obtain ⟨K₀,hK₀,hScalar⟩ := newton_cubic_scalar C w
  obtain ⟨K₁,hK₁,hScalarSub⟩ := newton_cubic_scalar_sub C w
  obtain ⟨K₂,hK₂,hVelocity⟩ := newton_cubic_velocity C (ramp c) (profile c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 w completedSectors n
  obtain ⟨K₃,hK₃,hVelocitySub⟩ := newton_cubic_velocity_sub C w n
  let S := K₀*b*D^3
  let S' := K₁*b*(2*D)^2
  let V := K₂*b*L*D*D
  let V' := K₃*b*L*(2*D)
  let F' := M*(2*D)
  let scale := 2*L/c.hbar
  let A := scale*(M*S*M)
  let A' := scale*((M*S)*F' + (M*S'+F'*S)*M)
  let B' := M*F'+F'*M
  have hscale : 0 ≤ scale := by unfold scale; positivity [c.quantum]
  have hS : 0 ≤ S := by unfold S; positivity
  have hS' : 0 ≤ S' := by unfold S'; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hV' : 0 ≤ V' := by unfold V'; positivity
  refine ⟨(A+A'*D)+(M^2*V'+B'*V), by unfold A A' B' F'; positivity, ?_⟩
  intro f g hf hg hfW hgW price hfD hgD
  let price₀ (a : Amp) := normAmp (weightAmp (labelWeight 0) a)
  let e := price (f-g)
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hfg := amplitude_sub hf hg
  have hfgW (k : ℕ) : Amplitude (weightAmp (labelWeight k) (f-g)) := by
    rw [weightAmp_sub]
    exact amplitude_sub (hfW k) (hgW k)
  have hf₀ : price₀ f ≤ D := (arc_order_zero_le n hf (hfW n)).trans hfD
  have hg₀ : price₀ g ≤ D := (arc_order_zero_le n hg (hgW n)).trans hgD
  have hfg₀ : price₀ (f-g) ≤ e := arc_order_zero_le n hfg (hfgW n)
  have hSum₀ : price₀ f+price₀ g ≤ 2*D := by linarith
  let x (a : Amp) := newtonProfileCentre c L (r j) t a
  let ψ := newtonColourAffineFactor δ (w.J i)
  let φ (a : Amp) := ψ (x a)
  let β (a : Amp) := deriv ψ (x a)
  let α (a : Amp) := newtonCubicScalar C w i L a/L^2
  let charge (a : Amp) := Complex.I • weightAmp (newtonChargeWeight c L (r j) t) a
  let vel {a : Amp} (ha : Amplitude a) := newtonCubicVelocity C w i hL ha
  have hx : |x f-x g| ≤ (2*D)*e := by
    apply (arc_centre_sub ht hf hg).trans
    apply mul_le_mul _ (bare_norm_le_weighted hfg n (hfgW n)) (Real.sqrt_nonneg _) (by positivity)
    calc
      _ ≤ price f+price g := add_le_add (bare_norm_le_weighted hf n (hfW n))
        (bare_norm_le_weighted hg n (hgW n))
      _ ≤ _ := by linarith
  have hφ (a : Amp) : |φ a| ≤ M := (hAffine (x a)).1
  have hβ (a : Amp) : |β a| ≤ M := (hAffine (x a)).2
  have hφSub : |φ f-φ g| ≤ F'*e :=
    ((hAffineSub (x f) (x g)).1.trans (mul_le_mul_of_nonneg_left hx hM)).trans_eq (by unfold F'; ring)
  have hβSub : |β f-β g| ≤ F'*e :=
    ((hAffineSub (x f) (x g)).2.trans (mul_le_mul_of_nonneg_left hx hM)).trans_eq (by unfold F'; ring)
  have hα {a : Amp} (ha : Amplitude a) (haW : Amplitude (weightAmp (labelWeight 0) a))
      (haD : price₀ a ≤ D) : |α a| ≤ S := by
    have h := hScalar hL hi ha haW
    unfold α S
    rw [abs_div, abs_of_pos (sq_pos_of_pos hL₀), div_le_iff₀ (sq_pos_of_pos hL₀)]
    calc
      _ ≤ K₀*b*L^2*(price₀ a)^3 := h
      _ ≤ K₀*b*L^2*D^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) haD _) (by positivity)
      _ = _ := by ring
  have hαSub : |α f-α g| ≤ S'*e := by
    have h := hScalarSub hL hi hf hg (hfW 0) (hgW 0)
    unfold α S'
    rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hL₀), div_le_iff₀ (sq_pos_of_pos hL₀)]
    calc
      _ ≤ K₁*b*L^2*(price₀ f+price₀ g)^2*price₀ (f-g) := h
      _ ≤ K₁*b*L^2*(2*D)^2*e := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hSum₀ 2)
          (by positivity)) hfg₀ (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have hVel {a : Amp} (ha : Amplitude a) (haW : Amplitude (weightAmp (labelWeight 0) a))
      (haD : price₀ a ≤ D) : Amplitude (weightAmp (labelWeight n) (vel ha)) ∧ price (vel ha) ≤ V := by
    obtain ⟨hValid,hNorm⟩ := hVelocity (newton_cubic_contacts C w) hL hi ha haW
    refine ⟨hValid,hNorm.trans ?_⟩
    change K₂*b*L*price₀ a*price₀ a ≤ V
    unfold V
    gcongr
    exact Real.sqrt_nonneg _
  have hVelSub : price (vel hf-vel hg) ≤ V'*e := by
    have h := hVelocitySub hL hi hf hg (hfW 0) (hgW 0)
    refine h.trans ?_
    change K₃*b*L*(price₀ f+price₀ g)*price₀ (f-g) ≤ V'*e
    unfold V'
    exact mul_le_mul (mul_le_mul_of_nonneg_left hSum₀ (by positivity)) hfg₀
      (Real.sqrt_nonneg _) (by positivity)
  have hCharge {a : Amp} (ha : Amplitude a) (haW : ∀ k, Amplitude (weightAmp (labelWeight k) a)) :
      Amplitude (weightAmp (labelWeight n) (charge a)) ∧ price (charge a) ≤ price a :=
    (newton_cubic_charge_label (c := c) (B := r j) ht ha haW).2 n
  have hChargeSub : price (charge f-charge g) ≤ e := by
    have hEq : charge f-charge g = charge (f-g) := by unfold charge; rw [weightAmp_sub, smul_sub]
    rw [hEq]
    exact (hCharge hfg hfgW).2
  let radialCoeff (a : Amp) := -scale*(φ a*α a*β a)
  have hRadial : |radialCoeff f| ≤ A := by
    unfold radialCoeff A
    rw [abs_mul, abs_neg, abs_of_nonneg hscale, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul (hφ f) (hα hf (hfW 0) hf₀) (abs_nonneg _) hM)
        (hβ f) (abs_nonneg _) (by positivity)) hscale
  have hRadialSub : |radialCoeff f-radialCoeff g| ≤ A'*e := by
    have hProduct : |φ f*α f| ≤ M*S := by
      rw [abs_mul]
      exact mul_le_mul (hφ f) (hα hf (hfW 0) hf₀) (abs_nonneg _) hM
    have hProductSub := arc_mul_sub (hφ f) (hα hg (hgW 0) hg₀) hφSub hαSub
    have hTriple := arc_mul_sub hProduct (hβ g) hProductSub hβSub
    unfold radialCoeff A'
    rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg hscale]
    exact (mul_le_mul_of_nonneg_left hTriple hscale).trans_eq (by ring)
  have hSquare : |φ f^2| ≤ M^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hφ f) 2
  have hSquareSub : |φ f^2-φ g^2| ≤ B'*e := by
    simpa only [pow_two, B'] using arc_mul_sub (hφ f) (hφ g) hφSub hφSub
  have hDrift {a : Amp} (ha : Amplitude a) :
      newtonCubicDrift C w δ j i hL ha = radialCoeff a • charge a + φ a^2 • vel ha := by
    unfold newtonCubicDrift newtonCubicDirection
    change (-(L*(2*φ a*α a*β a))/c.hbar) • charge a + φ a^2 • vel ha = _
    rw [show -(L*(2*φ a*α a*β a))/c.hbar = radialCoeff a by unfold radialCoeff scale; ring]
  obtain ⟨hAf,_⟩ := hCharge hf hfW
  obtain ⟨hAg,hAgN⟩ := hCharge hg hgW
  obtain ⟨hVf,_⟩ := hVel hf (hfW 0) hf₀
  obtain ⟨hVg,hVgN⟩ := hVel hg (hgW 0) hg₀
  have hAterm := arc_weighted_smul_sub n hAf hAg (B := 1) hRadial (hAgN.trans hgD) hRadialSub
    (by simpa only [one_mul] using hChargeSub)
  have hVterm := arc_weighted_smul_sub n hVf hVg hSquare hVgN hSquareSub hVelSub
  have hAw : Amplitude (weightAmp (labelWeight n)
      (radialCoeff f • charge f-radialCoeff g • charge g)) := by
    rw [weightAmp_sub, weightAmp_real_smul, weightAmp_real_smul]
    exact amplitude_sub (line_valid hAf _) (line_valid hAg _)
  have hVw : Amplitude (weightAmp (labelWeight n) (φ f^2 • vel hf-φ g^2 • vel hg)) := by
    rw [weightAmp_sub, weightAmp_real_smul, weightAmp_real_smul]
    exact amplitude_sub (line_valid hVf _) (line_valid hVg _)
  rw [hDrift hf, hDrift hg, add_sub_add_comm]
  unfold price
  rw [weighted_amp_add]
  exact (normAmp_add_bound hAw hVw).trans
    ((add_le_add hAterm hVterm).trans_eq (by ring))

end QG.Scalar.Fields
