import QG.Boson.Generator

/-! The Wick phase and Stone line for a white cubic with square-summable
first contractions. This also applies after projecting the real white slots. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Recognition

structure FaceWickCubic where
  A : WhiteTrilinear
  swap₁ : ∀ u v w, A u v w = A v u w
  swap₂ : ∀ u v w, A u v w = A u w v
  cost : ℝ
  hs : ∀ (b : WhiteBasis) u,
    Summable (fun ij : ℕ × ℕ => A u (b ij.1) (b ij.2) ^ 2) ∧
      (∑' ij : ℕ × ℕ, A u (b ij.1) (b ij.2) ^ 2) ≤ cost * ‖u‖ ^ 2

namespace FaceWickCubic

open private quadratic drift quadratic_symm quadratic_hs shifted_coeff quadratic_add
  from QG.Boson.Difference
open private matrix_sub coeff_tendsto from QG.Boson.FormLimit

variable (a : FaceWickCubic)

def form (d : realFrameSpace) : WickForm where
  B := quadratic a.A d
  L := drift a.A d
  r := a.A d d d
  symm := quadratic_symm a.A a.swap₂ d
  hs b := quadratic_hs a.A d b (a.hs b d).1

theorem form_B (d u v : realFrameSpace) : (a.form d).B u v = 3 * a.A d u v := rfl
theorem form_L (d u : realFrameSpace) : (a.form d).L u = 3 * a.A d d u := rfl
theorem form_r (d : realFrameSpace) : (a.form d).r = a.A d d d := rfl

set_option maxHeartbeats 750000 in
theorem poly_add (b : WhiteBasis) (d e : realFrameSpace) (n : ℕ) (x : Fin n → ℝ) :
    (a.form (d+e)).poly b n x =
      ((a.form d).translated e).poly b n x + (a.form e).poly b n x := by
  simp only [WickForm.poly_eq, WickForm.translated]
  have hc := shifted_coeff a.A a.swap₁ a.swap₂ d e (assemble b x)
  have hb (i : Fin n) : (a.form (d+e)).B (b i.val) (b i.val) =
      (a.form d).B (b i.val) (b i.val) + (a.form e).B (b i.val) (b i.val) :=
    quadratic_add a.A d e _ _
  simp_rw [hb, Finset.sum_add_distrib]
  rw [show (a.form (d+e)).B (assemble b x) (assemble b x) +
      (a.form (d+e)).L (assemble b x) + (a.form (d+e)).r =
    ((a.form d).B (assemble b x) (assemble b x) +
      ((a.form d).L + (2 : ℝ) • (a.form d).B e) (assemble b x) +
      ((a.form d).r + (a.form d).L e + (a.form d).B e e)) +
    ((a.form e).B (assemble b x) (assemble b x) +
      (a.form e).L (assemble b x) + (a.form e).r) from hc]
  ring

private theorem form_hs (b : WhiteBasis) (d : realFrameSpace) :
    (∑' ij : ℕ × ℕ, (a.form d).matrix b ij.1 ij.2 ^ 2) ≤
      9 * a.cost * ‖d‖ ^ 2 := by
  simp only [WickForm.matrix, form_B, mul_pow]
  rw [tsum_mul_left, mul_assoc (9 : ℝ), show (3:ℝ)^2 = 9 by norm_num]
  exact mul_le_mul_of_nonneg_left (a.hs b d).2 (by norm_num)

private theorem form_sub_matrix (d e : realFrameSpace) (i j : ℕ) :
    ((a.form d).sub (a.form e)).matrix b i j = (a.form (d-e)).matrix b i j :=
  matrix_sub a.A d e (b i) (b j)

set_option maxHeartbeats 850000 in
private theorem form_tendsto (b : WhiteBasis) {ι : Type} {l : Filter ι} {p : ι → realFrameSpace} {d : realFrameSpace}
    (hp : Tendsto p l (𝓝 d)) :
    Tendsto (fun i => ((a.form (p i)).sub (a.form d)).moment b) l (𝓝 0) := by
  let C := 9 * a.cost
  have hs : Tendsto (fun i => ∑' ij : ℕ × ℕ, (a.form (p i - d)).matrix b ij.1 ij.2 ^ 2)
      l (𝓝 0) := by
    have h := ((hp.sub_const d).norm.pow 2).const_mul C
    rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    exact squeeze_zero (fun _ => tsum_nonneg (fun _ => sq_nonneg _)) (fun i => a.form_hs b _) h
  have h := (hs.const_mul 2).add (coeff_tendsto a.A hp)
  rw [mul_zero, add_zero] at h
  simp only [WickForm.moment, form_sub_matrix, add_assoc]
  exact h

theorem moment_coeff (t : ℝ) (d u v : realFrameSpace) :
    (a.form (t • d)).B u v = t * (a.form d).B u v ∧
    (a.form (t • d)).L = (t ^ 2 : ℝ) • (a.form d).L ∧
    (a.form (t • d)).r = t ^ 3 * (a.form d).r := by
  suffices h : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : RealTrilinear E)
      (d u v : E), 3 * A (t • d) u v = t * (3 * A d u v) ∧
      (3 : ℝ) • A (t • d) (t • d) = t ^ 2 • ((3 : ℝ) • A d d) ∧
      A (t • d) (t • d) (t • d) = t ^ 3 * A d d d from h a.A d u v
  intro E _ _ A d u v
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul]; ring
  · ext x
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  · simp only [map_smul, smul_apply, smul_eq_mul]; ring

private theorem moment_small (b : WhiteBasis) {t : ℝ} (ht : |t| ≤ 1) (d : realFrameSpace) :
    (a.form (t • d)).moment b ≤ (a.form d).moment b * t ^ 2 := by
  have h₁ (i j : ℕ) : (a.form (t • d)).matrix b i j = t * (a.form d).matrix b i j :=
    (a.moment_coeff t d (b i) (b j)).1
  obtain ⟨h₂,h₃⟩ := (a.moment_coeff t d d d).2
  have ht' : t ^ 2 ≤ 1 := by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  have he : ‖(a.form (t • d)).L‖ = t^2 * ‖(a.form d).L‖ := by
    rw [h₂]
    have h {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) :
        ‖t^2 • L‖ = t^2 * ‖L‖ := by rw [norm_smul, Real.norm_of_nonneg (sq_nonneg t)]
    exact h (a.form d).L
  simp only [WickForm.moment, h₁, mul_pow, tsum_mul_left, he, h₃]
  have h₄ := mul_le_of_le_one_left (sq_nonneg t) ht'
  have h₆ := (mul_le_of_le_one_left (mul_nonneg (sq_nonneg t) (sq_nonneg t)) ht').trans h₄
  linarith only [mul_le_mul_of_nonneg_right h₄ (sq_nonneg ‖(a.form d).L‖),
    mul_le_mul_of_nonneg_right h₆ (sq_nonneg (a.form d).r)]


variable (hbar : ℝ) {H : Hilbert} (S : Sectors H) (b : WhiteBasis)

def twist (d : realFrameSpace) := (a.form d).action S b (-1 / hbar)

/-- The ordinary displacement composed with the native right Wick multiplier. -/
def weyl (f : Amp) : Unitary H H := (a.twist hbar S b (shift f)).trans (S.displacement f)

theorem weyl_independent (b' : WhiteBasis) (f : Amp) :
    a.weyl hbar S b f = a.weyl hbar S b' f := by
  ext x
  change S.displacement f ((a.form (shift f)).action S b (-1 / hbar) x) =
    S.displacement f ((a.form (shift f)).action S b' (-1 / hbar) x)
  rw [WickForm.action_independent S b b']

theorem weyl_mul {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (x : H.E) :
    a.weyl hbar S b f (a.weyl hbar S b g x) = ordinaryPhase f g • a.weyl hbar S b (f+g) x := by
  change S.displacement f ((a.twist hbar S b (shift f))
    (S.displacement g ((a.twist hbar S b (shift g)) x))) = _
  change _ = ordinaryPhase f g • S.displacement (f+g) ((a.twist hbar S b (shift (f+g))) x)
  simp only [twist, WickForm.action_translate S b _ hg, S.displacement_mul hf hg, shift_add hf hg]
  rw [WickForm.action_add S b _ _ _ (a.poly_add b (shift f) (shift g))]

private theorem weyl_zero (x : H.E) : a.weyl hbar S b 0 x = x := by
  apply (a.weyl hbar S b 0).injective
  rw [a.weyl_mul hbar S b zero_amplitude zero_amplitude, real_phase rfl, one_smul, zero_add]

private theorem twist_zero (x : H.E) : a.twist hbar S b 0 x = x := by
  have h := a.weyl_zero hbar S b x
  rwa [weyl, LinearIsometryEquiv.trans_apply, shift_zero, S.displacement_zero] at h

private theorem line_continuous {f : Amp} (hf : Amplitude f) :
    Continuous fun t : ℝ => ampLp (t • f) := by
  have he (t : ℝ) : ampLp (t • f) = t • ampLp f := ampLp_smul (t : ℂ) hf
  simp_rw [he]
  exact continuous_id.smul continuous_const

private theorem weyl_continuous {f : Amp} (hf : Amplitude f) (v : H.E) :
    Continuous fun t : ℝ => a.weyl hbar S b (t • f) v := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hA (s : ℝ) : Amplitude (s • f) := amplitude_smul (s : ℂ) hf
  have hLp := (line_continuous hf).tendsto t
  have hp := a.form_tendsto b (shift_tendsto hA (hA t) hLp)
  exact unitary_tendsto_apply (U := fun s : ℝ => S.displacement (s • f)) (V := S.displacement (t • f))
    (S.displacement_tendsto hA (hA t) hLp)
    ((a.form (shift (t • f))).action_tendsto S b (A := fun s : ℝ => a.form (shift (s • f))) hp _ v)

private theorem weyl_line {f : Amp} (hf : Amplitude f) (s t : ℝ) (v : H.E) :
    a.weyl hbar S b (s • f) (a.weyl hbar S b (t • f) v) = a.weyl hbar S b ((s+t) • f) v := by
  have hs : Amplitude (s • f) := amplitude_smul (s : ℂ) hf
  have ht : Amplitude (t • f) := amplitude_smul (t : ℂ) hf
  rw [a.weyl_mul hbar S b hs ht, ← add_smul, real_phase, one_smul]
  change pairAmp ((s : ℂ) • f) ((t : ℂ) • f) = pairAmp ((t : ℂ) • f) ((s : ℂ) • f)
  simp only [pair_smul_left, pair_smul_right, Complex.conj_ofReal]
  ring

/-- The maximal Stone spectrum on the original system Fock representation. -/
def spectrum {f : Amp} (hf : Amplitude f) : Spectrum H :=
  (stone_exists (fun t : ℝ => a.weyl hbar S b (t • f)) (a.weyl_line hbar S b hf)
    (a.weyl_continuous hbar S b hf)).choose

theorem stone {f : Amp} (hf : Amplitude f) :
    Stone (a.spectrum hbar S b hf) (fun t : ℝ => a.weyl hbar S b (t • f)) :=
  (stone_exists _ (a.weyl_line hbar S b hf) (a.weyl_continuous hbar S b hf)).choose_spec

def symbol (f : Amp) (u v : realFrameSpace) : ℂ :=
  -Complex.I * (pairAmp (configuration u) f - pairAmp f (configuration v)) +
    (3 / (hbar : ℂ)) * a.A (shift f) (v-u) (v-u)

private theorem fourier_ray (d u : realFrameSpace) :
    HasDerivAt (fun t : ℝ => (a.form (t • d)).fourier u)
      (gaussFactor u * -((3 * a.A d u u : ℝ) : ℂ)) 0 := by
  have he (t : ℝ) : (a.form (t • d)).fourier u = gaussFactor u *
      ((t : ℂ) ^ 3 * (a.form d).r - Complex.I * ((t : ℂ) ^ 2 * (a.form d).L u)
        - (t : ℂ) * (a.form d).B u u) := by
    obtain ⟨hb,hl,hr⟩ := a.moment_coeff t d u u
    rw [WickForm.fourier, hb, hr, hl, smul_apply, smul_eq_mul]
    push_cast
    rfl
  simp_rw [he]
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  have hd := ((((ht.pow 3).mul_const ((a.form d).r : ℂ)).sub
    (((ht.pow 2).mul_const ((a.form d).L u : ℂ)).const_mul Complex.I)).sub
    (ht.mul_const ((a.form d).B u u : ℂ))).const_mul (gaussFactor u)
  simpa only [Complex.ofReal_zero, Nat.reduceSub, pow_one, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_mul, zero_sub, neg_zero, one_mul, form_B, Pi.sub_apply, Pi.pow_apply] using! hd

private theorem twist_M_derivative (d u v : realFrameSpace) :
    HasDerivAt (fun t : ℝ => ⟪S.M v S.vac,a.twist hbar S b (t • d) (S.M u S.vac)⟫_ℂ)
      (Complex.I * (3 / (hbar : ℂ)) * a.A d (u-v) (u-v) * gaussFactor (u-v)) 0 := by
  let r := -1 / hbar
  have hd := ((a.fourier_ray d (u-v)).const_mul (Complex.I * (r : ℂ))).const_add
    (gaussFactor (u-v))
  rw [show Complex.I * (r : ℂ) * (gaussFactor (u-v) * -((3 * a.A d (u-v) (u-v) : ℝ) : ℂ)) =
      Complex.I * (3 / (hbar : ℂ)) * a.A d (u-v) (u-v) * gaussFactor (u-v) by
    dsimp only [r]
    push_cast
    ring] at hd
  refine weak_taylor (C := 2 * r ^ 2 * (a.form d).moment b) hd ?_
  filter_upwards [(continuous_abs.tendsto (0:ℝ)).eventually
    (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))] with t ht
  change ‖⟪S.M v S.vac, (a.form (t • d)).action S b r (S.M u S.vac)⟫_ℂ -
    (gaussFactor (u-v) + Complex.I * (r : ℂ) * (a.form (t • d)).fourier (u-v))‖ ≤ _
  rw [WickForm.M_pair, ← sub_sub, mul_assoc (2 * r ^ 2)]
  exact ((a.form (t • d)).remainder S b (u-v) r).trans (mul_le_mul_of_nonneg_left
    (a.moment_small b (le_of_lt ht) d) (by positivity))

private theorem twist_derivative (d u v : realFrameSpace) :
    HasDerivAt (fun t : ℝ => ⟪S.expVec (configuration v),
      a.twist hbar S b (t • d) (S.expVec (configuration u))⟫_ℂ)
      (Complex.I * (3 / (hbar : ℂ)) * a.A d (u-v) (u-v) *
        Complex.exp (pairAmp (configuration v) (configuration u))) 0 := by
  rw [← S.coherent_pair (config_valid v) (config_valid u)]
  simp only [S.expVec_M, map_smul, inner_smul_left]
  simp only [inner_smul_right, S.M_vac_pair]
  have hd := ((a.twist_M_derivative hbar S b d u v).const_mul (gaussFactor u)⁻¹).const_mul
    (conj (gaussFactor v)⁻¹)
  convert hd using 1
  ring

private theorem twist_local (d u : realFrameSpace) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝 0,
      ‖a.twist hbar S b (t • d) (S.expVec (configuration u)) - S.expVec (configuration u)‖ ≤
        C * |t| := by
  let r := -1 / hbar
  refine ⟨‖(gaussFactor u)⁻¹‖ * (Real.sqrt ((a.form d).moment b) * |r|), ?_⟩
  filter_upwards [(continuous_abs.tendsto (0:ℝ)).eventually
    (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))] with t ht
  rw [S.expVec_M, map_smul, ← smul_sub, norm_smul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine ((a.form (t • d)).orbit_bound S b u r).trans ?_
  refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (a.moment_small b (le_of_lt ht) d))
    (abs_nonneg r)).trans_eq ?_
  rw [Real.sqrt_mul ((a.form d).moment_nonneg b), Real.sqrt_sq_eq_abs, mul_right_comm]


/-- The signed Stone symbol of the right multiplier on the uncut coherent graph. -/
theorem coherent_graph {f : Amp} (hf : Amplitude f) (v : realFrameSpace) :
    ∃ y, Graph (a.spectrum hbar S b hf).operator (S.expVec (configuration v)) y ∧
      ∀ u : realFrameSpace, ⟪S.expVec (configuration u), y⟫_ℂ =
        a.symbol hbar f u v * Complex.exp (pairAmp (configuration u) (configuration v)) := by
  have hshift (t : ℝ) : shift (t • f) = t • shift f := shift_smul t hf
  have hprod : Stone (a.spectrum hbar S b hf) (fun t => (a.twist hbar S b (t • shift f)).trans
      (S.displacement (t • f))) := by
    simpa only [weyl, hshift] using a.stone hbar S b hf
  obtain ⟨y, hy, h⟩ := stone_product (fun t => S.displacement (t • f))
    (fun t => a.twist hbar S b (t • shift f)) hprod
    (fun w => by rw [zero_smul, S.displacement_zero])
    (fun w => by rw [zero_smul, a.twist_zero]) (S.expVec (configuration v))
    (S.displacement_local hf (config_valid v)) (a.twist_local hbar S b _ v)
  refine ⟨y, hy, fun u => ?_⟩
  have hA (t : ℝ) : Amplitude (t • f) := amplitude_smul (t : ℂ) hf
  have hc := S.displacement_tendsto hA (hA 0) ((line_continuous hf).tendsto 0)
    (S.expVec (configuration u))
  have he := h _ _ _ hc (S.displacement_derivative hf (config_valid v) (config_valid u))
    (a.twist_derivative hbar S b _ v u)
  rw [mul_assoc Complex.I (3 / (hbar : ℂ))] at he
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [he, symbol]
  linear_combination (pairAmp (configuration u) f - pairAmp f (configuration v)) *
    Complex.exp (pairAmp (configuration u) (configuration v)) * Complex.I_sq

end FaceWickCubic
end QG.Scalar.Laboratory
