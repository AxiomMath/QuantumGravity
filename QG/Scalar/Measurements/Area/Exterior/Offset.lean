import QG.Scalar.Measurements.Area.Exterior.Moments
import QG.Scalar.Measurements.Area.Traces.ScalarDuality

/-! The actual one-dimensional coordinate of the marked outgoing wave. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace QG.Scalar.Measurements.Area.Exterior
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Barriers
open QG.Scalar.Measurements.Area.Cone
open private dipoleRadial from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction
open private mul_cis from QG.Scalar.Measurements.Area.Multipoles.DipolePairing
open private modeAmp_cartesian_otherBand from QG.Scalar.Measurements.Area.Traces.ScalarDuality
open private smoothList_mode_data smoothList_band_order
  from QG.Scalar.Measurements.Area.Focusing.FlatConePairing

/-- The pushforward of the radial line density by the physical offset
`x = 2*r-T`. -/
def offsetProfile (T : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := (1/2) * u ((x+T)/2)

private theorem offset_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (T : ℝ) :
    (∫ x : ℝ, (1/2 : ℝ) • f ((x+T)/2)) = ∫ r : ℝ, f r := by
  rw [integral_smul]
  have h (x : ℝ) : f ((x+T)/2) = (fun r => f ((1/2 : ℝ) * r)) (x+T) := by
    congr 1
    ring
  simp_rw [h]
  rw [integral_add_right_eq_self (fun r : ℝ => f ((1/2 : ℝ)*r)) T,
    Measure.integral_comp_mul_left]
  norm_num [smul_smul]

theorem offsetProfile_continuous (T : ℝ) {u : ℝ → ℝ} (hu : Continuous u) :
    Continuous (offsetProfile T u) := by
  unfold offsetProfile
  fun_prop

theorem offsetProfile_zero_outside (T : ℝ) {u : ℝ → ℝ} {b : ℝ}
    (h₀ : ∀ r ≤ 0, u r = 0) (hB : ∀ r > b, u r = 0)
    {x : ℝ} (hx : x ∉ Icc (-(2*b+|T|)) (2*b+|T|)) :
    offsetProfile T u x = 0 := by
  have h : u ((x+T)/2) = 0 := by
    by_cases h' : (x+T)/2 ≤ 0
    · exact h₀ _ h'
    by_cases h'' : (x+T)/2 > b
    · exact hB _ h''
    · have hb : 0 ≤ b := (le_of_not_ge h').trans (le_of_not_gt h'')
      exact False.elim (hx ⟨by linarith [le_abs_self T], by linarith [neg_abs_le T]⟩)
  simp [offsetProfile, h]

private theorem offsetProfile_compact (T : ℝ) {u : ℝ → ℝ} {b : ℝ}
    (h₀ : ∀ r ≤ 0, u r = 0) (hB : ∀ r > b, u r = 0) :
    HasCompactSupport (offsetProfile T u) :=
  HasCompactSupport.intro (isCompact_Icc (a := -(2*b+|T|)) (b := 2*b+|T|))
    (fun _ hx => offsetProfile_zero_outside T h₀ hB hx)

private theorem offsetProfile_cis_integral (T p : ℝ) {u : ℝ → ℝ} (hu : Integrable u) :
    (∫ x : ℝ, cis (-p*x) * (offsetProfile T u x : ℂ)) =
      (Real.sqrt (2*Real.pi) : ℂ) * cis (p*T) * transform1 u (2*p) := by
  let f (r : ℝ) := cis (-p*(2*r-T)) * (u r : ℂ)
  have h (x : ℝ) : cis (-p*x) * (offsetProfile T u x : ℂ) =
      (1/2 : ℝ) • f ((x+T)/2) := by
    simp only [f, offsetProfile, Complex.ofReal_mul, Complex.real_smul]
    rw [show 2*((x+T)/2)-T = x by ring]
    ring
  simp_rw [h]
  rw [offset_integral]
  have hPhase (r : ℝ) : f r = cis (p*T) * (cis (-(2*p)*r) * (u r : ℂ)) := by
    unfold f
    rw [← mul_assoc, mul_cis]
    congr 2
    ring
  simp_rw [hPhase]
  rw [integral_const_mul, transform1_of_integrable hu]
  field_simp [Complex.ofReal_ne_zero.mpr (by positivity : Real.sqrt (2*Real.pi) ≠ 0)]

/-- Every measured radial coefficient is the transform of a fixed compact
offset interval, including the coefficients synthesized from tensor shapes. -/
theorem markedMode_offset_cartesian (c : Constants) (I : Band) {J : Band}
    {Y : Profile} (hY : smoothList Y J.range) (j : ModeIndex) :
    let u := lowerAll j.degree (transformShape Y j)
    let v := offsetProfile (2*I.center) u
    HasCompactSupport v ∧
      (∀ x ∉ Icc (-(2*J.B+|2*I.center|)) (2*J.B+|2*I.center|), v x = 0) ∧
      (∀ᵐ k ∂(volume : Measure Space3), ∀ i : Component,
        (‖k‖ : ℂ) * modeAmp c I j (transformShape Y j) k i =
          Complex.I * ((4*Real.sqrt ‖k‖ /
            (Real.sqrt (2*c.hbar) * Real.sqrt (2*Real.pi)) : ℝ) : ℂ) *
          (∫ x : ℝ, cis (-‖k‖*x) * (v x : ℂ)) *
          (angularFiber modes j (‖k‖⁻¹ • k) i : ℂ)) := by
  dsimp only
  let u := lowerAll j.degree (transformShape Y j)
  let v := offsetProfile (2*I.center) u
  obtain ⟨hu, h₀, hB⟩ := transformed_lowerAll_data hY j
  refine ⟨offsetProfile_compact _ h₀ hB, fun _ hx => offsetProfile_zero_outside _ h₀ hB hx, ?_⟩
  filter_upwards [modeAmp_cartesian_otherBand c I hY j] with k hk i
  have hCoeff := congrFun hk i
  change modeAmp c I j (transformShape Y j) k i =
    dipoleRadial c I (transform1 u) ‖k‖ * (angularFiber modes j (‖k‖⁻¹ • k) i : ℂ) at hCoeff
  rw [hCoeff, offsetProfile_cis_integral (hu := hu.integrable)]
  by_cases hk₀ : k = 0
  · subst k
    simp [dipoleRadial]
  · have hp := norm_pos_iff.mpr hk₀
    unfold dipoleRadial
    have hq := Real.sqrt_mul (show 0 ≤ 2*c.hbar by positivity [c.quantum]) ‖k‖
    have hsq := Real.mul_self_sqrt hp.le
    have hScale : (‖k‖ : ℂ) / (Real.sqrt (2*c.hbar*‖k‖) : ℂ) =
        (Real.sqrt ‖k‖ : ℂ) / (Real.sqrt (2*c.hbar) : ℂ) := by
      rw [hq, Complex.ofReal_mul]
      have he : (Real.sqrt ‖k‖ : ℂ) * (Real.sqrt ‖k‖ : ℂ) = (‖k‖ : ℂ) := by exact_mod_cast hsq
      rw [← he]
      field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hp).ne',
        Complex.ofReal_ne_zero.mpr
          (Real.sqrt_pos.2 (show 0 < 2*c.hbar by positivity [c.quantum])).ne']
    calc
      _ = (‖k‖ : ℂ) / (Real.sqrt (2*c.hbar*‖k‖) : ℂ) * (4 : ℂ) * Complex.I *
          cis (‖k‖*(2*I.center)) * transform1 u (2*‖k‖) *
          (angularFiber modes j (‖k‖⁻¹ • k) i : ℂ) := by ring
      _ = _ := by
        rw [hScale]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr (show Real.sqrt (2*Real.pi) ≠ 0 by positivity)]
        simp only [u]
        ring

private theorem offsetProfile_polynomial_integral (T : ℝ) (u : ℝ → ℝ) (m : ℕ) :
    (∫ x : ℝ, x^m * offsetProfile T u x) = ∫ r : ℝ, (2*r-T)^m * u r := by
  have h (x : ℝ) : x^m * offsetProfile T u x =
      (1/2 : ℝ) • ((2*((x+T)/2)-T)^m*u ((x+T)/2)) := by
    simp only [offsetProfile, smul_eq_mul]
    rw [show 2*((x+T)/2)-T = x by ring]
    ring
  simp_rw [h]
  exact offset_integral (fun r => (2*r-T)^m * u r) T

/-- The physical offset translation preserves the vanishing scalar moments. -/
theorem markedMode_scalar_offset_moment_zero (I : Band) {J : Band} {Y : Profile}
    (hY : smoothList Y J.range) {j : ModeIndex} (hj : j.type = .scalar)
    {m : ℕ} (hm : m < j.degree) :
    (∫ x : ℝ, x^m * offsetProfile (2*I.center) (lowerAll j.degree (transformShape Y j)) x) = 0 := by
  let T := 2*I.center
  let u := lowerAll j.degree (transformShape Y j)
  obtain ⟨hY₁,hYA,hYB⟩ := smoothList_mode_data hY j
  obtain ⟨ha,hab⟩ := smoothList_band_order J
  obtain ⟨hu,h₀,hB⟩ := transformed_lowerAll_data hY j
  have hU (r : ℝ) :
      (2*r-T)^m*u r = ∑ n ∈ Finset.range (m+1),
        (2^n*(-T)^(m-n)*(m.choose n : ℝ)) * (r^n * u r) := by
    rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    rw [mul_pow]
    ring
  have hUCompact : HasCompactSupport u := HasCompactSupport.intro
    (isCompact_Icc (a := 0) (b := J.B)) fun r hr => by
      by_cases h0 : r ≤ 0
      · exact h₀ r h0
      · exact hB r (lt_of_not_ge (fun h => hr ⟨le_of_not_ge h0,h⟩))
  have hInt (n : ℕ) : Integrable (fun r : ℝ => r^n * u r) :=
    ((continuous_id.pow n).mul hu.continuous).integrable_of_hasCompactSupport hUCompact.mul_left
  have hZero (n : ℕ) (hn : n ∈ Finset.range (m+1)) : (∫ r : ℝ, r^n * u r) = 0 := by
    simp only [u, transformShape, hj, ite_true]
    exact lowerAll_polynomial_integral_zero ((Nat.le_of_lt_succ (Finset.mem_range.mp hn)).trans_lt hm)
      hY₁.continuous (ha.trans hab).le (fun r hr => hYA r (hr.trans ha.le)) (fun r hr => hYB r hr.le)
  rw [offsetProfile_polynomial_integral]
  change (∫ r : ℝ, (2*r-T)^m*u r) = _
  simp_rw [hU]
  rw [integral_finsetSum _ (fun n _ => (hInt n).const_mul _)]
  exact Finset.sum_eq_zero fun n hn => by rw [integral_const_mul, hZero n hn, mul_zero]

end QG.Scalar.Measurements.Area.Exterior
