import QG.Scalar.BlackHoles.Records.Histories.OccupationShift

/-! Count-sensitive differences of the centered occupation columns. -/

noncomputable section

open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.RecordTape
open QG.Canonical.BodyLaunch QG.Canonical.GuideOffset
open MeasureTheory Set

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape}

private lemma centered_integral_im (D : Receiver t L P) (hR : 0 < R)
    (hgap : 1 < guideWidth d R * gap d R) (u : t.Port) (ρ : ℝ) :
    (coefficient D u ρ 0).im = 0 := by
  let p := price t u
  let w := guideWidth d R
  let q := L.recv u
  let f := D.G u 0 q
  let b (x : ℝ) := ((w * L.g (w * x) ^ 2 : ℝ) : ℂ) * cis (-x * ρ)
  have hw : 0 < w := Real.rpow_pos_of_pos hR _
  have hf : f = detuned L u q 0 := (D.basis u q).2.2
  have hpoint (k : ℝ) : conj (f k) * tilted D u q ρ k = b (k - p) := by
    change conj (f k) * (cis (-(k - p) * ρ) * f k) = _
    rw [show conj (f k) * (cis (-(k - p) * ρ) * f k) =
      (conj (f k) * f k) * cis (-(k - p) * ρ) by ring, Complex.conj_mul']
    have hn : ‖f k‖ ^ 2 = w * L.g (w * (k - p)) ^ 2 := by
      rw [hf]
      simp only [detuned, pow_zero, one_mul, norm_mul, cis, Complex.norm_exp_I_mul_ofReal,
        mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [mul_pow, sq_abs, sq_abs, Real.sq_sqrt hw.le]
    rw [← Complex.ofReal_pow, hn]
  have hzero (k : ℝ) (hk : k ∉ Ioi (0 : ℝ)) :
      conj (f k) * tilted D u q ρ k = 0 := by
    have hz : f k = 0 := image_eq_zero_of_notMem_tsupport fun hs =>
      hk ((detuned_positiveBand L hR hgap u q 0).2.2 (hf ▸ hs))
    simp [hz]
  have hc : coefficient D u ρ 0 = ∫ x : ℝ, b x := by
    change (∫ k in Ioi (0 : ℝ), conj (f k) * tilted D u q ρ k) = _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    simp_rw [hpoint]
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self b (-p)
  have hbcont : Continuous b := by
    change Continuous (fun x : ℝ =>
      ((w * L.g (w * x) ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (↑(-x * ρ) : ℂ)))
    have hg := (L.guide.1 0).continuous
    fun_prop
  have hbcomp : HasCompactSupport b := by
    apply guide_support (L := L) (q := 0) hw
    intro x hx
    rw [sub_zero] at hx
    simp [b, hx]
  have hbneg (x : ℝ) : (b (-x)).im = -(b x).im := by
    have hg : L.g (w * -x) = L.g (w * x) := by rw [mul_neg, L.guide.2.1]
    have hcis (a : ℝ) : (cis a).im = Real.sin a := by
      simp [cis, Complex.exp_im, Complex.mul_re, Complex.mul_im]
    change (((w * L.g (w * -x) ^ 2 : ℝ) : ℂ) * cis (-(-x) * ρ)).im =
      -(((w * L.g (w * x) ^ 2 : ℝ) : ℂ) * cis (-x * ρ)).im
    rw [hg, show -(-x) * ρ = -(-x * ρ) by ring]
    simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero,
      hcis, Real.sin_neg, mul_neg]
  rw [hc]
  change RCLike.im (∫ x : ℝ, b x) = 0
  rw [← integral_im (hbcont.integrable_of_hasCompactSupport hbcomp)]
  change (∫ x : ℝ, (b x).im) = 0
  have hreflect : (∫ x : ℝ, (b (-x)).im) = ∫ x : ℝ, (b x).im :=
    integral_neg_eq_self (fun x => (b x).im) volume
  simp_rw [hbneg, integral_neg] at hreflect
  linarith

private lemma centered_product_errors {ι : Type*} (z : ι → ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hd : ∀ i, ‖z i - 1‖ ≤ a) (S : Finset ι) :
    ‖(∏ i ∈ S, z i) - 1‖ ≤ (S.card : ℝ) * a ∧
      ‖(∏ i ∈ S, z i) - 1 - ∑ i ∈ S, (z i - 1)‖ ≤ ((S.card : ℝ) * a) ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one]
    let p := ∏ j ∈ S, z j
    let e := ∑ j ∈ S, (z j - 1)
    let n : ℝ := S.card
    change ‖z i * p - 1‖ ≤ (n + 1) * a ∧
      ‖z i * p - 1 - (z i - 1 + e)‖ ≤ ((n + 1) * a) ^ 2
    have hfirst : z i * p - 1 = z i * (p - 1) + (z i - 1) := by ring
    have hsecond : z i * p - 1 - (z i - 1 + e) = (p - 1 - e) + (z i - 1) * (p - 1) := by ring
    have hn : 0 ≤ n := by positivity
    constructor
    · rw [hfirst]
      calc
        _ ≤ ‖z i * (p - 1)‖ + ‖z i - 1‖ := norm_add_le _ _
        _ ≤ n * a + a := by
          rw [norm_mul]
          exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hz i)).trans ih.1) (hd i)
        _ = _ := by ring
    · rw [hsecond]
      calc
        _ ≤ ‖p - 1 - e‖ + ‖(z i - 1) * (p - 1)‖ := norm_add_le _ _
        _ ≤ (n * a) ^ 2 + a * (n * a) := by
          rw [norm_mul]
          exact add_le_add ih.2 (mul_le_mul (hd i) ih.1 (norm_nonneg _) ha)
        _ ≤ _ := by nlinarith [mul_nonneg hn (sq_nonneg a)]

section Hilbert

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [NormedAddCommGroup G] [InnerProductSpace ℂ G]

private lemma centered_symmetric_sq (x y z : E) :
    ‖x + y - 2 • z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 4 * ‖z‖ ^ 2 +
      2 * (⟪x, y⟫_ℂ).re - 4 * (⟪x, z⟫_ℂ).re - 4 * (⟪y, z⟫_ℂ).re := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), two_nsmul, norm_add_sq (𝕜 := ℂ)]
  simp only [inner_add_left, inner_add_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, RCLike.re_to_complex, Complex.add_re]
  norm_num [Complex.mul_re, ← Complex.ofReal_pow]
  ring

private lemma centered_inner_sub_one_norm (x z : E) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (hreal : (⟪x, z⟫_ℂ).im = 0) : ‖⟪x, z⟫_ℂ - 1‖ = ‖x - z‖ ^ 2 / 2 := by
  have hr : ((⟪x, z⟫_ℂ).re : ℂ) = ⟪x, z⟫_ℂ :=
    Complex.ext rfl (by simp only [Complex.ofReal_im, hreal])
  have hs := norm_sub_sq (𝕜 := ℂ) x z
  rw [hx, hz] at hs
  change ‖x - z‖ ^ 2 = 1 ^ (2 : ℕ) - 2 * (⟪x, z⟫_ℂ).re + 1 ^ (2 : ℕ) at hs
  have hq : (⟪x, z⟫_ℂ).re ≤ 1 := by
    linarith [sq_nonneg ‖x - z‖]
  rw [← hr, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hq)]
  linarith

private lemma centered_inner_pair (x y z : E) (hz : ‖z‖ = 1) :
    ⟪x, y⟫_ℂ - 1 = (⟪x,z⟫_ℂ - 1) + (⟪z,y⟫_ℂ - 1) + ⟪x-z,y-z⟫_ℂ := by
  simp only [inner_sub_left, inner_sub_right, inner_self_eq_norm_sq_to_K, hz, one_pow,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_one]
  ring

private lemma centered_product_shift {ι : Type*} [Fintype ι] (x y z : ι → E)
    (X Y Z : G) (c s : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hx : ∀ i, ‖x i‖ = 1) (hy : ∀ i, ‖y i‖ = 1) (hz : ∀ i, ‖z i‖ = 1)
    (hX : ‖X‖ = c) (hY : ‖Y‖ = c) (hZ : ‖Z‖ = c)
    (hxz : ⟪X,Z⟫_ℂ = (↑(c ^ 2) : ℂ) * ∏ i, ⟪x i,z i⟫_ℂ)
    (hyz : ⟪Y,Z⟫_ℂ = (↑(c ^ 2) : ℂ) * ∏ i, ⟪y i,z i⟫_ℂ)
    (hxy : ⟪X,Y⟫_ℂ = (↑(c ^ 2) : ℂ) * ∏ i, ⟪x i,y i⟫_ℂ)
    (ha : ∀ i, (⟪x i,z i⟫_ℂ).im = 0) (hb : ∀ i, (⟪y i,z i⟫_ℂ).im = 0)
    (hdx : ∀ i, ‖x i - z i‖ ≤ 2 * s) (hdy : ∀ i, ‖y i - z i‖ ≤ 2 * s)
    (hds : ∀ i, ‖x i + y i - 2 • z i‖ ≤ 3 * s ^ 2) :
    let n : ℝ := Fintype.card ι
    ‖X - Z‖ ≤ 2 * Real.sqrt n * s * c ∧
      ‖Y - Z‖ ≤ 2 * Real.sqrt n * s * c ∧
      ‖X + Y - 2 • Z‖ ≤ 13 * n * s ^ 2 * c := by
  let n : ℝ := Fintype.card ι
  let a (i : ι) := ⟪x i,z i⟫_ℂ
  let b (i : ι) := ⟪y i,z i⟫_ℂ
  let e (i : ι) := ⟪x i,y i⟫_ℂ
  have hn : 0 ≤ n := by positivity
  have hd (U V : E) (hU : ‖U‖ = 1) (hV : ‖V‖ = 1)
      (hm : (⟪U,V⟫_ℂ).im = 0) (hl : ‖U-V‖ ≤ 2 * s) : ‖⟪U,V⟫_ℂ - 1‖ ≤ 2 * s ^ 2 := by
    rw [centered_inner_sub_one_norm _ _ hU hV hm]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hl 2]
  have hda (i : ι) : ‖a i - 1‖ ≤ 2 * s ^ 2 := hd _ _ (hx i) (hz i) (ha i) (hdx i)
  have hdb (i : ι) : ‖b i - 1‖ ≤ 2 * s ^ 2 := hd _ _ (hy i) (hz i) (hb i) (hdy i)
  have hde (i : ι) : ‖e i - 1‖ ≤ 8 * s ^ 2 := by
    have hzb : ‖⟪z i,y i⟫_ℂ - 1‖ = ‖b i - 1‖ := by
      rw [← inner_conj_symm (z i) (y i)]
      change ‖conj (b i) - 1‖ = _
      simpa only [map_sub, map_one] using Complex.norm_conj (b i - 1)
    change ‖⟪x i,y i⟫_ℂ - 1‖ ≤ _
    rw [centered_inner_pair _ _ _ (hz i)]
    have hi : ‖⟪x i - z i,y i - z i⟫_ℂ‖ ≤ (2 * s) * (2 * s) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (hdx i) (hdy i) (norm_nonneg _) (by positivity))
    calc
      _ ≤ ‖a i - 1‖ + ‖⟪z i,y i⟫_ℂ - 1‖ + ‖⟪x i-z i,y i-z i⟫_ℂ‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 2 * s ^ 2 + 2 * s ^ 2 + (2 * s) * (2 * s) :=
        add_le_add (add_le_add (hda i) (hzb.trans_le (hdb i))) hi
      _ = _ := by ring
  have hnorm (U V : E) (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) : ‖⟪U,V⟫_ℂ‖ ≤ 1 := by
    simpa only [hU, hV, one_mul] using norm_inner_le_norm U V
  have hpa := centered_product_errors a _ (by positivity : 0 ≤ 2 * s ^ 2)
    (fun i => hnorm _ _ (hx i) (hz i)) hda Finset.univ
  have hpb := centered_product_errors b _ (by positivity : 0 ≤ 2 * s ^ 2)
    (fun i => hnorm _ _ (hy i) (hz i)) hdb Finset.univ
  have hpe := centered_product_errors e _ (by positivity : 0 ≤ 8 * s ^ 2)
    (fun i => hnorm _ _ (hx i) (hy i)) hde Finset.univ
  simp only [Finset.card_univ] at hpa hpb hpe
  have hfirst (U : G) (hU : ‖U‖ = c) (A : ℂ)
      (hA : ⟪U,Z⟫_ℂ = (↑(c ^ 2) : ℂ) * A) (hsmall : ‖A-1‖ ≤ n * (2*s^2)) :
      ‖U - Z‖ ≤ 2 * Real.sqrt n * s * c := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    rw [norm_sub_sq (𝕜 := ℂ), hU, hZ, hA, RCLike.re_to_complex, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change c ^ 2 - 2 * (c ^ 2 * A.re) + c ^ 2 ≤ _
    have hre : 1 - A.re ≤ n * (2 * s ^ 2) := by
      have hle := (neg_le_abs (A - 1).re).trans ((Complex.abs_re_le_norm _).trans hsmall)
      simpa only [Complex.sub_re, Complex.one_re, neg_sub] using hle
    calc
      _ = 2 * c ^ 2 * (1 - A.re) := by ring
      _ ≤ 2 * c ^ 2 * (n * (2 * s ^ 2)) := mul_le_mul_of_nonneg_left hre (by positivity)
      _ = _ := by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hn]; ring
  refine ⟨hfirst X hX _ hxz hpa.1, hfirst Y hY _ hyz hpb.1, ?_⟩
  let ra := (∏ i, a i) - 1 - ∑ i, (a i - 1)
  let rb := (∏ i, b i) - 1 - ∑ i, (b i - 1)
  let re := (∏ i, e i) - 1 - ∑ i, (e i - 1)
  have hshape (f : ι → ℂ) :
      (∏ i, f i).re = 1 + (∑ i, ((f i).re - 1)) +
        ((∏ i, f i) - 1 - ∑ i, (f i - 1)).re := by
    have hsum : (∑ i, (f i - 1)).re = ∑ i, (f i - 1).re :=
      map_sum Complex.reCLM (fun i => f i - 1) Finset.univ
    simp only [Complex.sub_re, Complex.one_re, hsum]
    ring
  have hsum : ∑ i, ‖x i + y i - 2 • z i‖ ^ 2 ≤ n * (3 * s ^ 2) ^ 2 := by
    calc
      _ ≤ ∑ _ : ι, (3 * s ^ 2) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hds i) 2
      _ = _ := by simp [n]
  have hra : -ra.re ≤ (n * (2 * s ^ 2)) ^ 2 :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hpa.2)
  have hrb : -rb.re ≤ (n * (2 * s ^ 2)) ^ 2 :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hpb.2)
  have hre : re.re ≤ (n * (8 * s ^ 2)) ^ 2 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hpe.2)
  have hrep : ‖X + Y - 2 • Z‖ ^ 2 = c ^ 2 *
      ((∑ i, ‖x i + y i - 2 • z i‖ ^ 2) + 2 * re.re - 4 * ra.re - 4 * rb.re) := by
    rw [centered_symmetric_sq, hX, hY, hZ, hxy, hxz, hyz]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change c ^ 2 + c ^ 2 + 4 * c ^ 2 +
      2 * (c ^ 2 * (∏ i, e i).re) - 4 * (c ^ 2 * (∏ i, a i).re) -
      4 * (c ^ 2 * (∏ i, b i).re) = _
    rw [hshape a, hshape b, hshape e]
    dsimp only [ra, rb, re, a, b, e]
    simp only [centered_symmetric_sq, hx, hy, hz, one_pow,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hn₂ : n ≤ n ^ 2 := by
    change (↑(Fintype.card ι) : ℝ) ≤ (↑(Fintype.card ι) : ℝ) ^ 2
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card ι)
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [hrep]
  calc
    _ ≤ c ^ 2 * (n * (3 * s ^ 2) ^ 2 + 2 * (n * (8 * s ^ 2)) ^ 2 +
        4 * (n * (2 * s ^ 2)) ^ 2 + 4 * (n * (2 * s ^ 2)) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
      linarith
    _ ≤ c ^ 2 * (n ^ 2 * (3 * s ^ 2) ^ 2 + 2 * (n * (8 * s ^ 2)) ^ 2 +
        4 * (n * (2 * s ^ 2)) ^ 2 + 4 * (n * (2 * s ^ 2)) ^ 2) := by gcongr
    _ = _ := by ring

end Hilbert

private lemma centered_unitCoefficient_zero (D : Receiver t L P) (u : t.Port) :
    (WithLp.toLp 2 (unitCoefficient D u 0) : EuclideanSpace ℂ (Mode R)) =
      EuclideanSpace.single 0 1 := by
  have hw : QG.Canonical.GuideOffset.weight D u 0 = 1 := by
    unfold QG.Canonical.GuideOffset.weight
    simp only [coefficient_zero, apply_ite norm, norm_one, norm_zero, apply_ite (· ^ (2 : ℕ)),
      one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply PiLp.ext
  intro m
  change unitCoefficient D u 0 m = (Pi.single (0 : Mode R) 1 : Mode R → ℂ) m
  simp only [unitCoefficient, hw, Real.sqrt_one, Complex.ofReal_one, div_one, coefficient_zero]
  simp [Pi.single_apply]

set_option maxHeartbeats 800000 in
/-- Centering the route bump gives square-root occupation growth for the
first difference and linear occupation growth for the symmetric second difference. -/
theorem offsetGuide_centered_shift_bounds {M : Hilbert} {ε ρ : ℝ}
    (D : Receiver t L P) (old : Iso M (OldRegister D)) (W : Window D ε)
    (hR : 0 < R) (hgap : 1 < guideWidth d R * gap d R)
    (hρ : ρ ∈ Icc (-width R) (width R)) (π : Path t) (v : M.E) :
    let n := (∑ u : t.Port, (π u).val : ℕ)
    let V := fun σ => offsetGuide D old W σ π v
    ‖V ρ - V 0‖ ≤ 2 * Real.sqrt n * (|ρ| / guideWidth d R) * ‖v‖ ∧
      ‖V (-ρ) - V 0‖ ≤ 2 * Real.sqrt n * (|ρ| / guideWidth d R) * ‖v‖ ∧
      ‖V ρ + V (-ρ) - 2 • V 0‖ ≤ 13 * n * (ρ / guideWidth d R) ^ 2 * ‖v‖ := by
  let ι := Σ u : t.Port, Fin (π u).val
  let n := (∑ u : t.Port, (π u).val : ℕ)
  let s := |ρ| / guideWidth d R
  let V (σ : ℝ) := offsetGuide D old W σ π v
  let x (σ : ℝ) (i : ι) : EuclideanSpace ℂ (Mode R) :=
    WithLp.toLp 2 (unitCoefficient D i.1 σ)
  have hn : Fintype.card ι = n := by simp only [ι, n, Fintype.card_sigma, Fintype.card_fin]
  have hs : 0 ≤ s := div_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hR _).le
  have hw : 0 ≤ width R := Real.rpow_nonneg hR.le _
  have h0 : (0 : ℝ) ∈ Icc (-width R) (width R) := ⟨neg_nonpos.mpr hw, hw⟩
  have hneg : -ρ ∈ Icc (-width R) (width R) := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  have hunit (σ : ℝ) (hσ : σ ∈ Icc (-width R) (width R)) (i : ι) : ‖x σ i‖ = 1 := by
    have hv : ⟪x σ i,x σ i⟫_ℂ = 1 := by
      simpa only [PiLp.inner_apply, RCLike.inner_apply', x] using
        unitCoefficient_pair_self D i.1 σ (W σ hσ i.1).1
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hv, RCLike.one_re, one_pow]
  have hV (σ : ℝ) : ‖V σ‖ = ‖v‖ := (offsetGuide D old W σ π).norm_map v
  have hbase (i : ι) : x 0 i = EuclideanSpace.single 0 1 :=
    centered_unitCoefficient_zero D i.1
  have hlocal (i : ι) : ‖x ρ i - x 0 i‖ ≤ 2 * s ∧
      ‖x (-ρ) i - x 0 i‖ ≤ 2 * s ∧
      ‖x ρ i + x (-ρ) i - 2 • x 0 i‖ ≤ 3 * s ^ 2 := by
    rw [hbase]
    have hs2 : (ρ / guideWidth d R) ^ 2 = s ^ 2 := by
      change _ = (|ρ| / guideWidth d R) ^ 2
      rw [div_pow, div_pow, sq_abs]
    simpa only [hs2] using unitCoefficient_shift_bounds D hR hgap W hρ i.1
  have hcenter (σ : ℝ) (i : ι) : (⟪x σ i,x 0 i⟫_ℂ).im = 0 := by
    rw [hbase, EuclideanSpace.inner_single_right, one_mul]
    change (conj (unitCoefficient D i.1 σ 0)).im = 0
    simp only [Complex.conj_im, unitCoefficient, Complex.div_im, Complex.ofReal_im,
      centered_integral_im D hR hgap, zero_mul, mul_zero, sub_zero, zero_div, neg_zero]
  have hgram (α β : ℝ) (hα : α ∈ Icc (-width R) (width R)) (hβ : β ∈ Icc (-width R) (width R)) :
      ⟪V α,V β⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) * ∏ i, ⟪x α i,x β i⟫_ℂ := by
    rw [show ⟪V α,V β⟫_ℂ = _ from offsetGuide_occupation_gram D old W hα hβ π v v,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
    simp only [ι, Fintype.prod_sigma, PiLp.inner_apply, RCLike.inner_apply', x,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h := centered_product_shift (x ρ) (x (-ρ)) (x 0) (V ρ) (V (-ρ)) (V 0) ‖v‖ s
    (norm_nonneg _) hs (hunit ρ hρ) (hunit (-ρ) hneg) (hunit 0 h0) (hV ρ) (hV (-ρ)) (hV 0)
    (hgram ρ 0 hρ h0) (hgram (-ρ) 0 hneg h0) (hgram ρ (-ρ) hρ hneg) (hcenter ρ)
    (hcenter (-ρ)) (fun i => (hlocal i).1) (fun i => (hlocal i).2.1) (fun i => (hlocal i).2.2)
  have hs2 : s ^ 2 = (ρ / guideWidth d R) ^ 2 := by
    change (|ρ| / guideWidth d R) ^ 2 = _
    rw [div_pow, div_pow, sq_abs]
  simpa only [hn, hs2] using h


end QG.Scalar.Records
