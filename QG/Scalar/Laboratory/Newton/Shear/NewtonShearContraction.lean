import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearForm

/-! Convergence of a fixed-input shear contraction in the third amplitude's norm. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition
open private tensor tensor_mem tensor_sq firstLeg_mem_bound
  spinTriple_inner_of_firstLeg component_sqrt_le from QG.Boson.PlaneSquare
open private trialShearSpin_integrable_bound from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearForm

set_option autoImplicit false

private theorem shear_second_leg {D : ℝ → Shell 3 → ℂ} {M : Space3 → ℝ}
    (hD : ∀ L, Measurable (D L)) (hM : MemLp M 2 volume)
    (hDM : ∀ L k, ‖D L k‖ ≤ M (k 1))
    (hZero : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ᶠ L : ℝ in atTop, D L (planeTriple p) = 0)
    (a b d : Component) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ∀ ε > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {w : Amp}, Amplitude w →
      ‖∫ p, spinTriple a b d (D L) f g w p‖ ≤ ε * normAmp w := by
  let T (p : Space3 × Space3) := (p.1, -p.1 - p.2)
  let B := tensor M (fun k => ‖f k a‖)
  have hT : MeasurePreserving T volume volume := plane_pair 0 2 (by decide)
  have hB : MemLp (fun p => B (T p)) 2 volume :=
    (tensor_mem hM (hf.1 a).norm).comp_measurePreserving hT
  have hFirst (L : ℝ) := (firstLeg_mem_bound a (hD L) hM (hDM L) hf).1
  have hLimit : Tendsto (fun L => ∫ p, ‖firstLeg a (D L) f p‖ ^ 2) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F := fun L p => ‖firstLeg a (D L) f p‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun p => ‖B (T p)‖ ^ 2)
      (Eventually.of_forall fun L => (hFirst L).aestronglyMeasurable.norm.pow 2)
      (Eventually.of_forall fun L => ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        change ‖D L (planeTriple (-p.1 - p.2, p.1)) * f (-p.1 - p.2) a‖ ≤
          ‖M p.1 * ‖f (-p.1 - p.2) a‖‖
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (norm_nonneg (f _ _))]
        exact mul_le_mul_of_nonneg_right
          ((hDM L (planeTriple (-p.1 - p.2, p.1))).trans (le_abs_self (M p.1))) (norm_nonneg _))
      (hB.integrable_norm_pow (by decide)) (by
        have hPerm : MeasurePreserving (fun p : Space3 × Space3 => (-p.1 - p.2, p.1))
            volume volume := plane_pair 2 0 (by decide)
        filter_upwards [hPerm.quasiMeasurePreserving.ae hZero] with p hp
        refine tendsto_const_nhds.congr' (hp.mono fun L hL => ?_)
        simp [firstLeg, hL])
  have hSmall : Tendsto (fun L => Real.sqrt (∫ p, ‖firstLeg a (D L) f p‖ ^ 2) * normAmp g)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hLimit).mul_const (normAmp g)
  intro ε hε
  filter_upwards [hSmall.eventually (eventually_lt_nhds hε)] with L hL w hw
  have hLeft : ‖sqRep volume (star (firstLeg a (D L) f))‖ =
      Real.sqrt (∫ p, ‖firstLeg a (D L) f p‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (sqRep volume (star (firstLeg a (D L) f)))),
      sqNorm (hFirst L).star]
    simp only [Pi.star_apply, norm_star]
  have hRight : ‖sqRep volume (tensor (fun k => g k b) (fun k => w k d))‖ ≤
      normAmp g * normAmp w := by
    rw [← Real.sqrt_sq (norm_nonneg (sqRep volume _)), sqNorm (tensor_mem (hg.1 b) (hw.1 d)),
      tensor_sq, Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
    exact mul_le_mul (component_sqrt_le b hg) (component_sqrt_le d hw)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [spinTriple_inner_of_firstLeg a b d (hFirst L) hg hw]
  calc
    _ ≤ _ := norm_inner_le_norm _ _
    _ ≤ Real.sqrt (∫ p, ‖firstLeg a (D L) f p‖ ^ 2) * (normAmp g * normAmp w) := by
      rw [hLeft]
      exact mul_le_mul_of_nonneg_left hRight (Real.sqrt_nonneg _)
    _ ≤ ε * normAmp w := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hL.le (Real.sqrt_nonneg _)

/-- The cut shear form converges to the uncut form, uniformly over the unit ball
of the third amplitude, for each fixed pair of input amplitudes. -/
theorem newton_shear_contraction {K : Shell 3 → ℂ} {M : Space3 → ℝ}
    (hK : Measurable K) (hM : MemLp M 2 volume) (hM₀ : ∀ k, 0 ≤ M k)
    (hbound : ∀ k, ‖K k‖ ≤ if ‖k 0‖ ≤ ‖k 1‖ then M (k 0) else M (k 1))
    (a b d : Component) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    {χ : ℝ → Shell 3 → ℝ} (hχ : ∀ L, Measurable (χ L))
    (hχ₀ : ∀ L k, χ L k ∈ Icc 0 1)
    (hlim : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ᶠ L : ℝ in atTop, χ L (planeTriple p) = 1) :
    ∀ ε > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {w : Amp}, Amplitude w →
      ‖(∫ p, spinTriple a b d (fun k => (χ L k : ℂ) * K k) f g w p) -
        ∫ p, spinTriple a b d K f g w p‖ ≤ ε * normAmp w := by
  let C (L : ℝ) (k : Shell 3) := (χ L k : ℂ) * K k
  let D (L : ℝ) (k : Shell 3) := ((χ L k : ℂ) - 1) * K k
  let A (L : ℝ) (k : Shell 3) := if ‖k 0‖ ≤ ‖k 1‖ then D L k else 0
  let B (L : ℝ) (k : Shell 3) := if ‖k 0‖ ≤ ‖k 1‖ then 0 else D L k
  let σ := Equiv.swap (0 : Fin 3) 1
  let A' (L : ℝ) (k : Shell 3) := A L (k ∘ σ)
  let S (p : Space3 × Space3) := (p.2, p.1)
  have hS : MeasurePreserving S volume volume := plane_pair 1 0 (by decide)
  have hPlane (p : Space3 × Space3) : planeTriple (S p) ∘ σ = planeTriple p := by
    funext j
    fin_cases j
    · rfl
    · rfl
    · change -p.2 - p.1 = -p.1 - p.2
      abel
  have hC (L : ℝ) : Measurable (C L) := (hχ L).complex_ofReal.mul hK
  have hD (L : ℝ) : Measurable (D L) := ((hχ L).complex_ofReal.sub measurable_const).mul hK
  have hSet : MeasurableSet {k : Shell 3 | ‖k 0‖ ≤ ‖k 1‖} :=
    measurableSet_le (measurable_pi_apply 0).norm (measurable_pi_apply 1).norm
  have hA (L : ℝ) : Measurable (A L) := Measurable.ite hSet (hD L) measurable_const
  have hB (L : ℝ) : Measurable (B L) := Measurable.ite hSet measurable_const (hD L)
  have hA' (L : ℝ) : Measurable (A' L) :=
    (hA L).comp (Measurable.of_eval fun j => measurable_pi_apply (σ j))
  have hCbound (L : ℝ) (k : Shell 3) : ‖C L k‖ ≤ ‖K k‖ := by
    dsimp only [C]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ₀ L k).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ₀ L k).2
  have hDbound (L : ℝ) (k : Shell 3) : ‖D L k‖ ≤ ‖K k‖ := by
    dsimp only [D]
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hχ₀ L k).2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχ₀ L k).1])
  have hAbound (L : ℝ) (k : Shell 3) : ‖A L k‖ ≤ M (k 0) := by
    by_cases hk : ‖k 0‖ ≤ ‖k 1‖
    · simpa only [A, ite_eq_left hk] using (hDbound L k).trans (by simpa only [hk, ite_true] using hbound k)
    · simpa only [A, ite_eq_right hk, norm_zero] using hM₀ (k 0)
  have hBbound (L : ℝ) (k : Shell 3) : ‖B L k‖ ≤ M (k 1) := by
    by_cases hk : ‖k 0‖ ≤ ‖k 1‖
    · simpa only [B, ite_eq_left hk, norm_zero] using hM₀ (k 1)
    · simpa only [B, ite_eq_right hk] using (hDbound L k).trans (by simpa only [hk, ite_false] using hbound k)
  have hA'bound (L : ℝ) (k : Shell 3) : ‖A' L k‖ ≤ M (k 1) := by
    simpa [A', σ] using hAbound L (k ∘ σ)
  have hBzero : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ᶠ L : ℝ in atTop, B L (planeTriple p) = 0 := by
    filter_upwards [hlim] with p hp
    exact hp.mono fun L hL => by simp [B, D, hL]
  have hA'zero : ∀ᵐ p : Space3 × Space3 ∂volume, ∀ᶠ L : ℝ in atTop, A' L (planeTriple p) = 0 := by
    filter_upwards [hS.quasiMeasurePreserving.ae hlim] with p hp
    have hShift : planeTriple p ∘ σ = planeTriple (S p) := by simpa only [S] using hPlane (S p)
    exact hp.mono fun L hL => by simp [A', hShift, A, D, hL]
  intro ε hε
  filter_upwards [shear_second_leg hA' hM hA'bound hA'zero b a d hg hf (ε / 2) (by positivity),
    shear_second_leg hB hM hBbound hBzero a b d hf hg (ε / 2) (by positivity)] with L hAL hBL w hw
  have hShift (p : Space3 × Space3) :
      spinTriple a b d (A L) f g w p = spinTriple b a d (A' L) g f w (S p) := by
    have hr : -p.2 - p.1 = -p.1 - p.2 := by abel
    simp only [spinTriple, S, A', hPlane p, hr]
    ring
  have hA'int := spinTriple_integrable b a d (hA' L) hM (hA'bound L) hg hf hw
  have hAint : Integrable (spinTriple a b d (A L) f g w) :=
    (hS.integrable_comp_of_integrable hA'int).congr (Eventually.of_forall fun p => (hShift p).symm)
  have hAread : (∫ p, spinTriple a b d (A L) f g w p) = ∫ p, spinTriple b a d (A' L) g f w p := by
    simp_rw [hShift]
    exact plane_integral_comp hS hA'int.aestronglyMeasurable
  have hCint := (trialShearSpin_integrable_bound (hC L) hM hM₀
    (fun k => (hCbound L k).trans (hbound k)) a b d hf hg hw).1
  have hKint := (trialShearSpin_integrable_bound hK hM hM₀ hbound a b d hf hg hw).1
  have hSplit : (fun p => spinTriple a b d (C L) f g w p - spinTriple a b d K f g w p) =
      fun p => spinTriple a b d (A L) f g w p + spinTriple a b d (B L) f g w p := by
    funext p
    by_cases hp : ‖planeTriple p 0‖ ≤ ‖planeTriple p 1‖ <;>
      simp only [spinTriple, A, B, hp, ite_true, ite_false, D, C] <;> ring
  change ‖(∫ p, spinTriple a b d (C L) f g w p) - ∫ p, spinTriple a b d K f g w p‖ ≤ _
  rw [← integral_sub hCint hKint, hSplit, integral_add hAint
    (spinTriple_integrable a b d (hB L) hM (hBbound L) hf hg hw), hAread]
  exact (norm_add_le _ _).trans ((add_le_add (hAL hw) (hBL hw)).trans_eq (by ring))

end QG.Scalar.Laboratory
