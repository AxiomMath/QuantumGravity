import QG.Scalar.Fields.Returns.Laws.RareIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The two pair filters and their weighted limit in the rare-return law. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel

private def rarePairPrefactor (c : Constants) (z : Space3 × Space3) (i k : Axis) : ℂ :=
  let l := z.1 + z.2
  let Q := TTproject z.1 (Matrix.of fun a b => l a * l b)
  ((-c.kappa * Real.sqrt c.hbar * Q i k /
    (2 ^ (3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ) *
      Real.sqrt (‖z.1‖ * ‖z.2‖ * ‖l‖)) : ℝ) : ℂ)

private def angularRarePair (c : Constants) (d : History) (z : Space3 × Space3) (i k : Axis) : ℂ :=
  let l := z.1 + z.2
  let A := ‖z.1‖ + ‖z.2‖
  rarePairPrefactor c z i k *
    ((openLeg c d l A false + openLeg c d l A true) / ((A + ‖l‖ : ℝ) : ℂ))

/-- The angular and gap filters in the rare-return pair formula. -/
def filteredRarePair (c : Constants) (d : History) (cA cG : Space3 × Space3 → ℝ)
    (z : Space3 × Space3) (i k : Axis) : ℂ :=
  let l := z.1 + z.2
  let A := ‖z.1‖ + ‖z.2‖
  let positiveLeg := openLeg c d l A false
  let negativeLeg := openLeg c d l A true
  let s := ((A + ‖l‖ : ℝ) : ℂ)
  let δ := ((A - ‖l‖ : ℝ) : ℂ)
  rarePairPrefactor c z i k *
    ((cA z : ℂ) * ((positiveLeg + negativeLeg) / s) + (cG z : ℂ) * ((1 / δ - 1 / s) * positiveLeg))


/-- The filters act through one scalar multiple of the same tensor projection. -/
theorem filteredRarePair_tensor_factor (c : Constants) (d : History)
    (cA cG : Space3 × Space3 → ℝ) (z : Space3 × Space3) :
    ∃ b : ℂ, (z.1 = 0 → b = 0) ∧
      ∀ i k, filteredRarePair c d cA cG z i k = b *
        (TTproject z.1 (Matrix.of fun a b => (z.1 + z.2) a * (z.1 + z.2) b) i k : ℂ) := by
  let l := z.1 + z.2
  let A := ‖z.1‖ + ‖z.2‖
  let D : ℝ := 2 ^ (3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ) *
      Real.sqrt (‖z.1‖ * ‖z.2‖ * ‖l‖)
  let s := ((A + ‖l‖ : ℝ) : ℂ)
  let δ := ((A - ‖l‖ : ℝ) : ℂ)
  let W := (cA z : ℂ) * ((openLeg c d l A false + openLeg c d l A true) / s) +
    (cG z : ℂ) * ((1 / δ - 1 / s) * openLeg c d l A false)
  refine ⟨((-c.kappa * Real.sqrt c.hbar / D : ℝ) : ℂ) * W, ?_, fun i k => ?_⟩
  · intro h
    simp [D, h]
  · let Q := TTproject z.1 (Matrix.of fun a b => l a * l b)
    change ((-c.kappa * Real.sqrt c.hbar * Q i k / D : ℝ) : ℂ) * W =
      ((-c.kappa * Real.sqrt c.hbar / D : ℝ) : ℂ) * W * (Q i k : ℂ)
    push_cast
    ring

private theorem filteredRarePair_decompose (c : Constants) (d : History)
    (cA cG : Space3 × Space3 → ℝ) (z : Space3 × Space3) (i k : Axis) :
    filteredRarePair c d cA cG z i k =
      ((cA z - cG z : ℝ) : ℂ) * angularRarePair c d z i k + (cG z : ℂ) * rarePair c d z i k := by
  simp only [filteredRarePair, angularRarePair, rarePairPrefactor, rarePair, Complex.ofReal_sub,
    div_eq_mul_inv, one_mul]
  ring

/-- With both filters equal to one the formula gives the original rare pair. -/
theorem filteredRarePair_one (c : Constants) (d : History) (z : Space3 × Space3) (i k : Axis) :
    filteredRarePair c d 1 1 z i k = rarePair c d z i k := by
  rw [filteredRarePair_decompose]
  simp

private theorem filteredRarePair_sub (c : Constants) (d : History)
    (cA cG : Space3 × Space3 → ℝ) (z : Space3 × Space3) (i k : Axis) :
    filteredRarePair c d cA cG z i k - rarePair c d z i k =
      ((cA z - cG z : ℝ) : ℂ) * angularRarePair c d z i k +
        ((cG z - 1 : ℝ) : ℂ) * rarePair c d z i k := by
  simp only [filteredRarePair_decompose, Complex.ofReal_sub, Complex.ofReal_one]
  ring

private theorem angularRarePair_measurable (c : Constants) (d : History) (i k : Axis) :
    Measurable (fun z => angularRarePair c d z i k) := by
  have hl : Measurable (fun z : Space3 × Space3 => z.1 + z.2) := measurable_fst.add measurable_snd
  have h₁ : Measurable (fun z : Space3 × Space3 => ‖z.1‖) := measurable_fst.norm
  have h₂ : Measurable (fun z : Space3 × Space3 => ‖z.2‖) := measurable_snd.norm
  have hm : Measurable (fun z : Space3 × Space3 => (z.1 + z.2, ‖z.1‖ + ‖z.2‖)) :=
    hl.prodMk (h₁.add h₂)
  have ho (neg : Bool) : Measurable (fun z : Space3 × Space3 =>
      openLeg c d (z.1 + z.2) (‖z.1‖ + ‖z.2‖) neg) := by
    simpa only [Function.comp_def] using (openLeg_measurable c d neg).comp hm
  let Q (z : Space3 × Space3) :=
    TTproject z.1 (Matrix.of fun a b => (z.1 + z.2) a * (z.1 + z.2) b) i k
  have hQ : Measurable Q := tt_component_measurable i k
  have hpref : Measurable (fun z : Space3 × Space3 =>
      (-c.kappa * Real.sqrt c.hbar * Q z /
        (2 ^ (3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ) *
          Real.sqrt (‖z.1‖ * ‖z.2‖ * ‖z.1 + z.2‖)) : ℝ)) :=
    (measurable_const.mul hQ).div
      (measurable_const.mul (Real.continuous_sqrt.measurable.comp ((h₁.mul h₂).mul hl.norm)))
  have hplus : Measurable (fun z : Space3 × Space3 => ((‖z.1‖ + ‖z.2‖ + ‖z.1 + z.2‖ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((h₁.add h₂).add hl.norm)
  have h := (Complex.continuous_ofReal.measurable.comp hpref).mul
    (((ho false).add (ho true)).div hplus)
  simpa only [angularRarePair, rarePairPrefactor, Q, Function.comp_def, Pi.mul_def, Pi.add_def,
    Pi.div_def] using h

theorem filteredRarePair_measurable (c : Constants) (d : History)
    {cA cG : Space3 × Space3 → ℝ} (hA : Measurable cA) (hG : Measurable cG) (i k : Axis) :
    Measurable (fun z => filteredRarePair c d cA cG z i k) := by
  simp_rw [filteredRarePair_decompose]
  exact ((Complex.continuous_ofReal.measurable.comp (hA.sub hG)).mul (angularRarePair_measurable c d i k)).add
    ((Complex.continuous_ofReal.measurable.comp hG).mul (rarePair_measurable c d i k))

private theorem angularRarePair_annular_envelope (c : Constants) (d : History) (hd : closing c d) :
    ∃ r R M : ℝ, 0 < r ∧ r < R ∧ ∀ᵐ l : Space3 ∂volume, ∀ (k : Space3) (i j : Axis),
      let p := l - k
      let A := ‖k‖ + ‖p‖
      ‖angularRarePair c d (k, p) i j‖ ≤
        if ‖l‖ ∈ Set.Icc r R then M / (Real.sqrt (‖k‖ * ‖p‖) * (1 + A)) else 0 := by
  obtain ⟨r, R, hr, hR, hs⟩ := openLeg_annular c d hd
  obtain ⟨B, hB, hb⟩ := openLeg_uniform c d hd
  let Z : ℝ := 2 ^ (3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ)
  let K := |(-c.kappa * Real.sqrt c.hbar)| * (2 * R ^ 2)
  let E := (2 * B) * (1 + r⁻¹)
  let M := K * E / (Z * Real.sqrt r)
  have hR₀ := hr.trans hR
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨r, R, M, hr, hR, ae_of_all _ fun l k i j => ?_⟩
  let p := l - k
  let A := ‖k‖ + ‖p‖
  have hkp : k + p = l := by dsimp [p]; abel
  change ‖angularRarePair c d (k, p) i j‖ ≤
    if ‖l‖ ∈ Set.Icc r R then M / (Real.sqrt (‖k‖ * ‖p‖) * (1 + A)) else 0
  by_cases hann : ‖l‖ ∈ Set.Icc r R
  · rw [ite_eq_left hann]
    by_cases hk : k = 0
    · simp [angularRarePair, rarePairPrefactor, hk, M]
    by_cases hp : p = 0
    · simp [angularRarePair, rarePairPrefactor, hp, M]
    have hA₀ : 0 ≤ A := by dsimp [A]; positivity
    have hA : 0 < 1 + A := by positivity
    have hlpos : 0 < ‖l‖ := hr.trans_le hann.1
    have hmom : 0 < Real.sqrt (‖k‖ * ‖p‖) :=
      Real.sqrt_pos.mpr (mul_pos (norm_pos_iff.mpr hk) (norm_pos_iff.mpr hp))
    have hS : 0 < A + ‖l‖ := by positivity
    have hcompare : 1 + A ≤ (1 + r⁻¹) * (A + ‖l‖) := by
      have hinv : 1 ≤ r⁻¹ * ‖l‖ := by
        rw [inv_mul_eq_div]
        exact (le_div_iff₀ hr).mpr (by simpa only [one_mul] using hann.1)
      nlinarith [mul_nonneg (inv_nonneg.mpr hr.le) hA₀, norm_nonneg l]
    have hopen : ‖(openLeg c d l A false + openLeg c d l A true) / ((A + ‖l‖ : ℝ) : ℂ)‖ ≤
        E / (1 + A) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hS.le]
      calc
        _ ≤ (2 * B) / (A + ‖l‖) := by
          apply div_le_div_of_nonneg_right _ hS.le
          exact (norm_add_le _ _).trans (by linarith [hb l A false, hb l A true])
        _ ≤ _ := by
          rw [div_le_div_iff₀ hS hA]
          dsimp [E]
          nlinarith [mul_le_mul_of_nonneg_left hcompare (show 0 ≤ 2 * B by positivity)]
    have hsymbol : |(-c.kappa * Real.sqrt c.hbar) *
        TTproject k (Matrix.of fun a b => l a * l b) i j| ≤ K := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (rare_tt_abs_le k l hk i j).trans
      have hn := hann.2
      gcongr
    have hden : Z * (Real.sqrt (‖k‖ * ‖p‖) * Real.sqrt r) ≤
        Z * (Real.sqrt (‖k‖ * ‖p‖) * Real.sqrt ‖l‖) := by
      gcongr
      exact hann.1
    have hf : |(-c.kappa * Real.sqrt c.hbar) *
        TTproject k (Matrix.of fun a b => l a * l b) i j| /
        (Z * (Real.sqrt (‖k‖ * ‖p‖) * Real.sqrt ‖l‖)) ≤
          K / (Z * (Real.sqrt (‖k‖ * ‖p‖) * Real.sqrt r)) :=
      div_le_div₀ hK hsymbol (by positivity) hden
    have he : angularRarePair c d (k, p) i j =
        ((-c.kappa * Real.sqrt c.hbar * TTproject k (Matrix.of fun a b => l a * l b) i j /
          (Z * Real.sqrt (‖k‖ * ‖p‖ * ‖l‖)) : ℝ) : ℂ) *
        ((openLeg c d l A false + openLeg c d l A true) / ((A + ‖l‖ : ℝ) : ℂ)) := by
      simp only [angularRarePair, rarePairPrefactor, hkp, A, Z]
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < Z * Real.sqrt (‖k‖ * ‖p‖ * ‖l‖)),
      Real.sqrt_mul (by positivity : 0 ≤ ‖k‖ * ‖p‖)]
    calc
      _ ≤ (K / (Z * (Real.sqrt (‖k‖ * ‖p‖) * Real.sqrt r))) * (E / (1 + A)) :=
        mul_le_mul hf hopen (norm_nonneg _) (by positivity)
      _ = _ := by dsimp only [M]; field_simp
  · rw [ite_eq_right hann]
    simp [angularRarePair, hkp, A, hs l A false hann, hs l A true hann]

private def pairWeight (c : Constants) (a : ℝ) (z : Space3 × Space3) : ℝ :=
  (1 + (quantum c z.1 + quantum c z.2).1) ^ a

private theorem pairWeight_nonneg (c : Constants) (a : ℝ) (z : Space3 × Space3) :
    0 ≤ pairWeight c a z := by
  have hc := c.quantum
  unfold pairWeight quantum nullVec
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  positivity

private theorem pairWeight_measurable (c : Constants) {a : ℝ} (ha : 0 ≤ a) :
    Measurable (pairWeight c a) := by
  have hq : Continuous (quantum c) := by unfold quantum nullVec; fun_prop
  have h : Continuous fun z : Space3 × Space3 => 1 + (quantum c z.1 + quantum c z.2).1 := by
    fun_prop
  exact ((Real.continuous_rpow_const ha).comp h).measurable

private theorem pairWeight_borel {a : ℝ} (ha : 0 ≤ a) :
    BorelWeight a (fun p : Four => ((1 + p.1) ^ a : ℝ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp
    (((Real.continuous_rpow_const ha).comp (continuous_const.add continuous_fst)).measurable), ?_⟩
  intro p hp
  have hp₀ : 0 ≤ p.1 := (norm_nonneg p.2).trans hp
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private theorem pairWeight_sq_integrable (c : Constants) {a : ℝ}
    (ha : a ∈ Set.Ico (0 : ℝ) 1) {u : Space3 × Space3 → ℂ} (hu : Measurable u)
    (h : ∃ r R M : ℝ, 0 < r ∧ r < R ∧ ∀ᵐ l : Space3 ∂volume, ∀ k : Space3,
      let p := l - k
      let A := ‖k‖ + ‖p‖
      ‖u (k, p)‖ ≤ if ‖l‖ ∈ Set.Icc r R then M / (Real.sqrt (‖k‖ * ‖p‖) * (1 + A)) else 0) :
    Integrable (fun z => pairWeight c a z * ‖u z‖ ^ 2) := by
  obtain ⟨r, R, M, hr, hR, henv⟩ := h
  have h := weighted_integrable_of_pair_envelope c ha (pairWeight_borel ha.1) hu hr hR henv
  simpa only [pairWeight, RCLike.re_to_complex, ← Complex.ofReal_mul, Complex.ofReal_re] using h.re

private theorem pairWeight_majorant_integrable (c : Constants) (d : History) (hd : closing c d)
    {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) (i k : Axis) :
    Integrable (fun z => 8 * (pairWeight c a z * ‖angularRarePair c d z i k‖ ^ 2 +
      pairWeight c a z * ‖rarePair c d z i k‖ ^ 2)) := by
  have hA := pairWeight_sq_integrable c ha (angularRarePair_measurable c d i k)
    (by
      obtain ⟨r, R, M, hr, hR, h⟩ := angularRarePair_annular_envelope c d hd
      exact ⟨r, R, M, hr, hR, h.mono fun _ hl p => hl p i k⟩)
  have hG := pairWeight_sq_integrable c ha (rarePair_measurable c d i k)
    (by
      obtain ⟨r, R, M, hr, hR, _, h⟩ := rarePair_annular_envelope c d hd
      exact ⟨r, R, M, hr, hR, h.mono fun _ hl p => hl p i k⟩)
  exact (hA.add hG).const_mul 8

private theorem pairWeight_combo_le {a b u v : ℂ} (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2)
    {w : ℝ} (hw : 0 ≤ w) :
    ‖w * ‖a * u + b * v‖ ^ 2‖ ≤ 8 * (w * ‖u‖ ^ 2 + w * ‖v‖ ^ 2) := by
  rw [Real.norm_of_nonneg (by positivity)]
  have h : ‖a * u + b * v‖ ≤ 2 * ‖u‖ + 2 * ‖v‖ := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  calc
    _ ≤ w * (2 * ‖u‖ + 2 * ‖v‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hw
    _ ≤ w * (8 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hw
      nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
    _ = _ := by ring

private theorem norm_sub_le_two {a b : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖((a - b : ℝ) : ℂ)‖ ≤ 2 := by
  rw [Complex.norm_real]
  exact (norm_sub_le _ _).trans (by linarith)

/-- Each bounded measurable pair of filters preserves the weighted squared-norm
integrability of every tensor component. -/
theorem filteredRarePair_weighted_integrable (c : Constants) (d : History) (hd : closing c d)
    {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) {cA cG : Space3 × Space3 → ℝ}
    (hA : Measurable cA) (hG : Measurable cG)
    (hbA : ∀ᵐ z ∂volume, ‖cA z‖ ≤ 1) (hbG : ∀ᵐ z ∂volume, ‖cG z‖ ≤ 1) (i k : Axis) :
    Integrable (fun z => (1 + (quantum c z.1 + quantum c z.2).1) ^ a *
      ‖filteredRarePair c d cA cG z i k‖ ^ 2) := by
  apply (pairWeight_majorant_integrable c d hd ha i k).mono'
    (((pairWeight_measurable c ha.1).mul
      ((filteredRarePair_measurable c d hA hG i k).norm.pow_const 2)).aestronglyMeasurable)
  filter_upwards [hbA, hbG] with z hA hG
  change ‖pairWeight c a z * ‖filteredRarePair c d cA cG z i k‖ ^ 2‖ ≤ _
  rw [filteredRarePair_decompose]
  apply pairWeight_combo_le (norm_sub_le_two hA hG) _ (pairWeight_nonneg c a z)
  rw [Complex.norm_real]
  linarith

/-- Independent angular and gap filters tending to one almost everywhere
converge to the unfiltered pair in each weighted tensor-component square. -/
theorem filteredRarePair_weighted_tendsto (c : Constants) (d : History) (hd : closing c d)
    {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) (cA cG : ℕ → Space3 × Space3 → ℝ)
    (hA : ∀ n, Measurable (cA n)) (hG : ∀ n, Measurable (cG n))
    (hbA : ∀ n, ∀ᵐ z ∂volume, ‖cA n z‖ ≤ 1) (hbG : ∀ n, ∀ᵐ z ∂volume, ‖cG n z‖ ≤ 1)
    (hlA : ∀ᵐ z ∂volume, Tendsto (fun n => cA n z) atTop (𝓝 1))
    (hlG : ∀ᵐ z ∂volume, Tendsto (fun n => cG n z) atTop (𝓝 1)) (i k : Axis) :
    let err := fun n z => (1 + (quantum c z.1 + quantum c z.2).1) ^ a *
      ‖filteredRarePair c d (cA n) (cG n) z i k - rarePair c d z i k‖ ^ 2
    (∀ n, Integrable (err n)) ∧ Tendsto (fun n => ∫ z, err n z) atTop (𝓝 0) := by
  let err (n : ℕ) (z : Space3 × Space3) := pairWeight c a z *
    ‖filteredRarePair c d (cA n) (cG n) z i k - rarePair c d z i k‖ ^ 2
  let g (z : Space3 × Space3) := 8 * (pairWeight c a z * ‖angularRarePair c d z i k‖ ^ 2 +
    pairWeight c a z * ‖rarePair c d z i k‖ ^ 2)
  have hg : Integrable g := pairWeight_majorant_integrable c d hd ha i k
  have hm (n : ℕ) : AEStronglyMeasurable (err n) volume :=
    ((pairWeight_measurable c ha.1).mul
      (((filteredRarePair_measurable c d (hA n) (hG n) i k).sub
        (rarePair_measurable c d i k)).norm.pow_const 2)).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ z ∂volume, ‖err n z‖ ≤ g z := by
    filter_upwards [hbA n, hbG n] with z hA hG
    dsimp only [err, g]
    rw [filteredRarePair_sub]
    exact pairWeight_combo_le (norm_sub_le_two hA hG)
      (norm_sub_le_two hG (norm_one.le : ‖(1 : ℝ)‖ ≤ 1)) (pairWeight_nonneg c a z)
  change (∀ n, Integrable (err n)) ∧ Tendsto (fun n => ∫ z, err n z) atTop (𝓝 0)
  refine ⟨fun n => hg.mono' (hm n) (hb n), ?_⟩
  have hz : ∀ᵐ z ∂volume, Tendsto (fun n => err n z) atTop (𝓝 0) := by
    filter_upwards [hlA, hlG] with z hA hG
    have hca : Tendsto (fun n => (cA n z : ℂ)) atTop (𝓝 (Complex.ofReal 1)) :=
      (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hA
    have hcg : Tendsto (fun n => (cG n z : ℂ)) atTop (𝓝 (Complex.ofReal 1)) :=
      (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hG
    have hdiff : Tendsto (fun n => filteredRarePair c d (cA n) (cG n) z i k - rarePair c d z i k)
        atTop (𝓝 0) := by
      simp_rw [filteredRarePair_sub, Complex.ofReal_sub, Complex.ofReal_one]
      simpa only [Complex.ofReal_one, sub_self, zero_mul, zero_add] using
        (((hca.sub hcg).mul (tendsto_const_nhds (x := angularRarePair c d z i k))).add
          ((hcg.sub (tendsto_const_nhds (x := (1 : ℂ)))).mul (tendsto_const_nhds (x := rarePair c d z i k))))
    simpa [err] using ((hdiff.norm.pow 2).const_mul (pairWeight c a z))
  simpa only [integral_zero] using
    (tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) g hm hg hb hz)

end QG.Scalar.Fields
