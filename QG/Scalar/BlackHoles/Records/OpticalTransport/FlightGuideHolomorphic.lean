import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightGuideFreshChart
import QG.Boson.PowerCore.Coefficients

/-! A holomorphic physical displacement identifies the original active vacuum. -/

noncomputable section

open Set MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition
open QG.Canonical.BH.Driven QG.Canonical.RelayBank QG.Canonical.OldExchange QG.Boson

private theorem complex_ray_coeff_agree {a b : ℕ → ℂ} {f : ℂ → ℂ}
    (ha : ∀ z, HasSum (fun n => a n * z ^ n) (f z))
    (hb : ∀ z, HasSum (fun n => b n * conj z ^ n) (f z)) (ζ : ℂ) (n : ℕ) :
    a n * ζ ^ n = b n * conj ζ ^ n := by
  apply sub_eq_zero.mp
  refine power_coeff_zero_real (a := fun j => a j * ζ ^ j - b j * conj ζ ^ j) ?_ n
  intro r
  have hs := (ha (ζ * (r : ℂ))).sub (hb (ζ * (r : ℂ)))
  rw [sub_self] at hs
  apply hs.congr_fun
  intro j
  simp only [map_mul, Complex.conj_ofReal, mul_pow]
  ring

private theorem complex_holomorphic_antiholomorphic_coeff {a b : ℕ → ℂ} {f : ℂ → ℂ}
    (ha : ∀ z, HasSum (fun n => a n * z ^ n) (f z))
    (hb : ∀ z, HasSum (fun n => b n * conj z ^ n) (f z)) (n : ℕ) (hn : n ≠ 0) :
    b n = 0 := by
  let θ : ℂ := (Real.pi : ℂ) / (2 * n) * Complex.I
  let ζ := Complex.exp θ
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hp : ζ ^ n = Complex.I := by
    rw [← Complex.exp_nat_mul]
    have he : (n : ℂ) * θ = (Real.pi : ℂ) / 2 * Complex.I := by
      dsimp only [θ]
      field_simp
    rw [he, Complex.exp_pi_div_two_mul_I]
  have h0 : a n = b n := by simpa using complex_ray_coeff_agree ha hb 1 n
  have h1 := complex_ray_coeff_agree ha hb ζ n
  rw [h0, hp, ← map_pow, hp, Complex.conj_I, mul_neg] at h1
  have hz : b n * Complex.I = 0 := by linear_combination (1 / 2 : ℂ) * h1
  exact (mul_eq_zero.mp hz).resolve_right Complex.I_ne_zero

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
variable {E : Base x d R} {P : Tape} {D₀ : Receiver t L P}
variable {Y : Engine E} {U : Lines Y D₀}
variable {u : t.Port} {q : ℝ} {g : ℕ → U.guides.E}

theorem guideModes_adjoint_neg (u : t.Port) (f : Wave) (hf : MemLp f 2 volume) :
    (unitaryOp (U.modes u f)).adjoint = unitaryOp (U.modes u (-f)) := by
  let W := fun g : Wave => unitaryOp (U.modes u g)
  have hzero : W 0 = 1 := by
    have h := (U.factors 0 u).1 0 0 MemLp.zero' MemLp.zero'
    have hh : W 0 * W 0 = W 0 := by simpa [W, cis] using h
    ext v
    apply (U.modes u 0).injective
    exact congrArg (fun A : Op U.guides => A v) hh
  have hIm : (∫ k, conj (f k) * (-f) k).im = 0 := by
    have h : (fun k => conj (f k) * (-f) k) = fun k => ((-‖f k‖ ^ 2 : ℝ) : ℂ) := by
      funext k
      rw [Pi.neg_apply, mul_neg, Complex.conj_mul', Complex.ofReal_neg, Complex.ofReal_pow]
    rw [h, integral_complex_ofReal, Complex.ofReal_im]
  have h := (U.factors 0 u).1 f (-f) hf hf.neg
  have hp : W f * W (-f) = 1 := by
    change W f * W (-f) = cis (-(∫ k, conj (f k) * (-f) k).im) • W (f + -f) at h
    rw [hIm, neg_zero, add_neg_cancel, hzero] at h
    simpa [cis] using h
  rw [show (unitaryOp (U.modes u f)).adjoint = unitaryOp (U.modes u f).symm from
    (U.modes u f).adjoint_eq_symm]
  ext v
  apply (U.modes u f).injective
  change (U.modes u f) ((U.modes u f).symm v) = (U.modes u f) (U.modes u (-f) v)
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (congrArg (fun A : Op U.guides => A v) hp).symm

private theorem guide_column_total (B : Guide U u q g) :
    Total (fun z : ℕ × B.rem.E => B.V z.1 z.2) := by
  apply (totalSpan _).2
  have he : range (fun z : ℕ × B.rem.E => B.V z.1 z.2) = ⋃ k, range (B.V k) := by
    ext y
    simp only [mem_range, mem_iUnion]
    exact ⟨fun ⟨⟨k,w⟩, hw⟩ => ⟨k,w,hw⟩, fun ⟨k,w,hw⟩ => ⟨(k,w),hw⟩⟩
  rw [he]
  exact B.total

/-- A normalized Weyl orbit with a holomorphic expansion has vanishing
overlaps against every other active column of the original chart. -/
theorem guideZeroActiveRemainder_of_weyl_series (B : Guide U u q g)
    (v : U.guides.E) (col : ℕ → U.guides.E)
    (hadj : ∀ z : ℂ, (unitaryOp (U.modes u (z • detuned L u q 0))).adjoint =
      unitaryOp (U.modes u ((-z) • detuned L u q 0)))
    (hseries : ∀ z : ℂ, HasSum (fun n : ℕ => (z ^ n / Real.sqrt n.factorial) • col n)
      (Real.exp (‖z‖ ^ 2 / 2) • U.modes u (z • detuned L u q 0) v)) :
    B.V 0 (guideZeroActiveRemainder B v) = v := by
  apply eqByTotal (guide_column_total B)
  rintro ⟨k,w⟩
  change ⟪B.V k w, B.V 0 (guideZeroActiveRemainder B v)⟫_ℂ = ⟪B.V k w,v⟫_ℂ
  by_cases hk : k = 0
  · subst k
    rw [(B.V 0).inner_map_map, guideZeroActiveRemainder]
    exact (B.V 0).toContinuousLinearMap.adjoint_inner_right w v
  · rw [B.orthogonal _ _ hk]
    symm
    let a := fun n => ⟪B.V 0 w,col n⟫_ℂ / (Real.sqrt n.factorial : ℂ)
    let b := fun n => ((-1 : ℂ) ^ n / Real.sqrt n.factorial) * ⟪B.V n w,v⟫_ℂ
    let f := fun z : ℂ => ⟪B.V 0 w,
      Real.exp (‖z‖ ^ 2 / 2) • U.modes u (z • detuned L u q 0) v⟫_ℂ
    have ha (z : ℂ) : HasSum (fun n => a n * z ^ n) (f z) := by
      apply ((innerSL ℂ (B.V 0 w)).hasSum (hseries z)).congr_fun
      intro n
      simp only [a, innerSL_apply_apply, inner_smul_right, div_eq_mul_inv]
      ring
    have hb (z : ℂ) : HasSum (fun n => b n * conj z ^ n) (f z) := by
      have hs := Complex.hasSum_conj'.mpr ((innerSL ℂ v).hasSum (B.phase w (-z)))
      have htarget : conj (⟪v,
          Real.exp (‖-z‖ ^ 2 / 2) • U.modes u ((-z) • detuned L u q 0) (B.V 0 w)⟫_ℂ) = f z := by
        dsimp only [f]
        rw [norm_neg, inner_conj_symm]
        simp only [← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        congr 1
        have h := (unitaryOp (U.modes u (z • detuned L u q 0))).adjoint_inner_left v (B.V 0 w)
        rw [hadj z] at h
        exact h
      change HasSum _ (f z)
      rw [← htarget]
      apply hs.congr_fun
      intro n
      simp only [b, innerSL_apply_apply, inner_smul_right, div_eq_mul_inv, map_mul, map_inv₀, map_pow, map_neg,
        Complex.conj_ofReal, inner_conj_symm, neg_eq_neg_one_mul (conj z), mul_pow]
      ring
    have hbz := complex_holomorphic_antiholomorphic_coeff ha hb k hk
    have hnz : ((Real.sqrt k.factorial : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    exact (mul_eq_zero.mp hbz).resolve_left (div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hnz)

/-- The same series then identifies all active coefficients, independently
of the total number of tail or off-port particles in the seed. -/
theorem guideColumn_eq_of_weyl_series (B : Guide U u q g)
    (v : U.guides.E) (col : ℕ → U.guides.E)
    (hadj : ∀ z : ℂ, (unitaryOp (U.modes u (z • detuned L u q 0))).adjoint =
      unitaryOp (U.modes u ((-z) • detuned L u q 0)))
    (hseries : ∀ z : ℂ, HasSum (fun n : ℕ => (z ^ n / Real.sqrt n.factorial) • col n)
      (Real.exp (‖z‖ ^ 2 / 2) • U.modes u (z • detuned L u q 0) v))
    (n : ℕ) : B.V n (guideZeroActiveRemainder B v) = col n := by
  let r := guideZeroActiveRemainder B v
  have hv : B.V 0 r = v := guideZeroActiveRemainder_of_weyl_series B v col hadj hseries
  apply ext_inner_left ℂ
  intro y
  let a := fun k => (⟪y,B.V k r⟫_ℂ - ⟪y,col k⟫_ℂ) / (Real.sqrt k.factorial : ℂ)
  have hz (z : ℂ) : HasSum (fun k => a k * z ^ k) 0 := by
    have hs := ((innerSL ℂ y).hasSum (B.phase r z)).sub ((innerSL ℂ y).hasSum (hseries z))
    rw [hv, sub_self] at hs
    apply hs.congr_fun
    intro k
    simp only [a, innerSL_apply_apply, inner_smul_right, div_eq_mul_inv]
    ring
  have hnz : ((Real.sqrt n.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp (power_coeff_zero hz n)).resolve_right hnz)

/-- A single Weyl-series identity for the native packet family supplies both
the arbitrary-tail zero column and every native active coefficient. -/
def flightFreshGuideFactor_of_weyl_series
    {oldModes : Amp → Unitary U.guides U.guides} {oldCount : Spectrum U.guides}
    {A : Guides U oldModes oldCount} (old : A.old.E)
    (rows : (w : FlightGuideWord t) → FlightFreshGuideWave A w)
    (B : Guide U u q g) (hf : MemLp (detuned L u q 0) 2 volume)
    (hseries : ∀ l (off : FlightOffGuideWord u) (z : ℂ),
      HasSum (fun n : ℕ => (z ^ n / Real.sqrt n.factorial) • (rows (off.fill (n, l))).physical old)
        (Real.exp (‖z‖ ^ 2 / 2) • U.modes u (z • detuned L u q 0)
          ((rows (off.fill (0, l))).physical old))) :
    FlightGuideFactor (fun w => (rows w).physical old) B := by
  let r := fun l (off : FlightOffGuideWord u) =>
    guideZeroActiveRemainder B ((rows (off.fill (0, l))).physical old)
  have hadj (z : ℂ) : (unitaryOp (U.modes u (z • detuned L u q 0))).adjoint =
      unitaryOp (U.modes u ((-z) • detuned L u q 0)) := by
    rw [guideModes_adjoint_neg u _ (hf.const_smul z), neg_smul]
  have hcol (l : ℕ) (off : FlightOffGuideWord u) (k : ℕ) :
      B.V k (r l off) = (rows (off.fill (k, l))).physical old :=
    guideColumn_eq_of_weyl_series B ((rows (off.fill (0, l))).physical old)
      (fun k => (rows (off.fill (k, l))).physical old) hadj (hseries l off) k
  refine ⟨r, ?_, ?_⟩
  · intro l off
    apply (B.V 0).injective
    rw [← B.whole l 0, hcol]
    rw [(rows (off.fill (0, l))).physical_population old u _ (measurableSet_singleton _)]
    simp [FlightGuideWord.degree]
  · intro w
    rw [hcol]
    change (rows ((w.off u).fill (w u))).physical old = _
    rw [FlightGuideWord.off_fill]


end QG.Scalar.Records
