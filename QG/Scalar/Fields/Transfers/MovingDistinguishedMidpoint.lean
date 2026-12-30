import QG.Scalar.Fields.Transfers.MovingDistinguishedForm

/-! Midpoint evaluation and the two physical energy caps of a wait row. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral

variable {H : Hilbert} {d e : ℕ}

/-- Weyl evaluation uses the midpoint between the two actual hard
momenta. The left and right amplitudes use their respective endpoints. -/
def movingDistinguishedMidpointKernel
    (q : MovingDistinguishedActive d × MovingDistinguishedActive e → Space3)
    (S l r : (MovingDistinguishedActive d × MovingDistinguishedActive e) × Space3 → ℂ)
    (n : ℕ) : MovingDistinguishedKernel d e n := fun p =>
  let a := (p.1.1,p.2)
  let k := p.1.2.1
  l (a,k) * S (a,k + (1/2 : ℝ) • q a) * r (a,k+q a)

set_option maxHeartbeats 800000 in
private theorem movingDistinguished_midpoint_measurable
    {q : MovingDistinguishedActive d × MovingDistinguishedActive e → Space3} (hq : Measurable q)
    {S l r : (MovingDistinguishedActive d × MovingDistinguishedActive e) × Space3 → ℂ}
    (hS : Measurable S) (hl : Measurable l) (hr : Measurable r) (n : ℕ) :
    Measurable (movingDistinguishedMidpointKernel q S l r n) := by
  let P := (MovingDistinguishedActive d × (Space3 × Modes n)) × MovingDistinguishedActive e
  let a (p : P) := (p.1.1,p.2)
  let k (p : P) := p.1.2.1
  let b (p : P) := q (a p)
  let m (p : P) := (1/2 : ℝ) • b p
  have hae : Measurable a := measurable_fst.fst.prodMk measurable_snd
  have hk : Measurable k := measurable_fst.snd.fst
  have hb : Measurable b := hq.comp hae
  have hm : Measurable m := hb.const_smul (1/2 : ℝ)
  change Measurable (fun p : P => l (a p,k p) * S (a p,k p + m p) * r (a p,k p+b p))
  have hl' : Measurable (fun p : P => l (a p,k p)) := hl.comp (hae.prodMk hk)
  have hS' : Measurable (fun p : P => S (a p,k p+m p)) := hS.comp (hae.prodMk (hk.add hm))
  have hr' : Measurable (fun p : P => r (a p,k p+b p)) := hr.comp (hae.prodMk (hk.add hb))
  exact (hl'.mul hS').mul hr'

private theorem movingDistinguished_midpoint_majorized
    (q : MovingDistinguishedActive d × MovingDistinguishedActive e → Space3)
    (S l r : (MovingDistinguishedActive d × MovingDistinguishedActive e) × Space3 → ℂ)
    {D : MovingDistinguishedActive d × MovingDistinguishedActive e → ℂ}
    (hS : ∀ a k, ‖S (a,k)‖ ≤ ‖D a‖)
    (hl : ∀ a k, ‖l (a,k)‖ ≤ 1) (hr : ∀ a k, ‖r (a,k)‖ ≤ 1)
    (n : ℕ) (p : (MovingDistinguishedActive d × (Space3 × Modes n)) × MovingDistinguishedActive e) :
    ‖movingDistinguishedMidpointKernel q S l r n p‖ ≤ ‖D (p.1.1,p.2)‖ := by
  dsimp only [movingDistinguishedMidpointKernel]
  rw [norm_mul,norm_mul]
  exact (mul_le_mul (mul_le_mul (hl _ _) (hS _ _) (norm_nonneg _) zero_le_one)
    (hr _ _) (norm_nonneg _) (by positivity)).trans_eq (by ring)

private theorem movingDistinguished_cap_graph (A : Spectrum H) {B F : ℝ}
    (hB : 0 ≤ B) (hF : 0 ≤ F) {g : ℝ → ℂ} (hg : Measurable g)
    (hgB : ∀ x, ‖g x‖ ≤ F) (hSup : ∀ x, x ∉ Set.Icc 0 B → g x = 0)
    (v : H.E) :
    ∃ y, Graph A.operator (A.bounded g v) y ∧
      (⟪A.bounded g v,y⟫_ℂ).re ≤ B * F^2 * ‖v‖^2 := by
  have hg' : IsBoundedBorel g := ⟨hg,F,hgB⟩
  have hp (x : ℝ) : ‖(freq*g) x‖ ≤ B * F := by
    by_cases hx : x ∈ Set.Icc 0 B
    · simp only [Pi.mul_apply,norm_mul,freq,Complex.norm_real,Real.norm_of_nonneg hx.1]
      exact mul_le_mul hx.2 (hgB x) (norm_nonneg _) hB
    · simp only [Pi.mul_apply,hSup x hx,mul_zero,norm_zero]
      positivity
  have hbb : IsBoundedBorel (freq*g) := ⟨freqMeas.mul hg,B*F,hp⟩
  let y := A.bounded (freq*g) v
  have hY : Graph A.operator (A.bounded g v) y :=
    (graphProduct hg freqMeas (graphBounded A hg' v)).mpr (graphBounded A hbb v)
  have huv : ‖A.bounded g v‖ ≤ F * ‖v‖ :=
    ((A.bounded g).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (boundedNorm _ hg' hF hgB) (norm_nonneg _))
  have hyv : ‖y‖ ≤ B * F * ‖v‖ :=
    ((A.bounded (freq*g)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (boundedNorm _ hbb (mul_nonneg hB hF) hp) (norm_nonneg _))
  refine ⟨y,hY,?_⟩
  calc
    _ ≤ ‖⟪A.bounded g v,y⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖A.bounded g v‖ * ‖y‖ := norm_inner_le_norm _ _
    _ ≤ (F * ‖v‖) * (B * F * ‖v‖) := mul_le_mul huv hyv (norm_nonneg _) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- The two-ended midpoint row has norm price proportional to the
geometric mean of its measured energy caps. Both guards apply on the
original Fock carrier, with no restriction on spectator occupation. -/
theorem movingDistinguished_midpoint_capped_bound (S : Sectors H) (u v : H.E)
    {w₁ w₂ : Space3 → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    {M₁ M₂ : ℝ} (hM₁ : ∀ k, w₁ k ∈ Set.Icc 0 M₁) (hM₂ : ∀ k, w₂ k ∈ Set.Icc 0 M₂)
    {B₁ B₂ F₁ F₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hF₁ : 0 ≤ F₁) (hF₂ : 0 ≤ F₂)
    {g₁ g₂ : ℝ → ℂ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hgB₁ : ∀ x, ‖g₁ x‖ ≤ F₁) (hgB₂ : ∀ x, ‖g₂ x‖ ≤ F₂)
    (hgS₁ : ∀ x, x ∉ Set.Icc 0 B₁ → g₁ x = 0) (hgS₂ : ∀ x, x ∉ Set.Icc 0 B₂ → g₂ x = 0)
    {q : MovingDistinguishedActive d × MovingDistinguishedActive e → Space3} (hq : Measurable q)
    {a l r : (MovingDistinguishedActive d × MovingDistinguishedActive e) × Space3 → ℂ}
    (ha : Measurable a) (hl : Measurable l) (hr : Measurable r)
    {D : MovingDistinguishedActive d × MovingDistinguishedActive e → ℂ}
    (hD : MemLp D 2 ((movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure e)))
    (hMajor : ∀ p k, ‖a (p,k)‖ ≤ ‖D p‖)
    (hLeft : ∀ p k, ‖l (p,k)‖ ≤ 1) (hRight : ∀ p k, ‖r (p,k)‖ ≤ 1) :
    let A := (sharpAdditiveObservable w₁ hw₁).spectral S
    let B := (sharpAdditiveObservable w₂ hw₂).spectral S
    ‖movingDistinguishedForm S (A.bounded g₁ u) (B.bounded g₂ v) w₁ w₂ q
      (movingDistinguishedMidpointKernel q a l r)‖ ≤
      Real.sqrt (∫ p, ‖D p‖^2
        ∂(movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure e)) *
      (Real.sqrt B₁ * F₁ * ‖u‖ * (Real.sqrt B₂ * F₂ * ‖v‖)) := by
  intro A B
  obtain ⟨y,hy,hyB⟩ := movingDistinguished_cap_graph A hB₁ hF₁ hg₁ hgB₁ hgS₁ u
  obtain ⟨z,hz,hzB⟩ := movingDistinguished_cap_graph B hB₂ hF₂ hg₂ hgB₂ hgS₂ v
  have h := movingDistinguished_form_bound S hw₁ hw₂ hM₁ hM₂ hy hz hq hD
    (fun n => (movingDistinguished_midpoint_measurable hq ha hl hr n).aestronglyMeasurable)
    (fun n => ae_of_all _ (movingDistinguished_midpoint_majorized q a l r hMajor hLeft hRight n))
  refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (by positivity))
    (Real.sqrt_nonneg _))
  · exact (Real.sqrt_le_sqrt hyB).trans_eq (by
      rw [Real.sqrt_mul (mul_nonneg hB₁ (sq_nonneg _)), Real.sqrt_mul hB₁,
        Real.sqrt_sq hF₁, Real.sqrt_sq (norm_nonneg _)])
  · exact (Real.sqrt_le_sqrt hzB).trans_eq (by
      rw [Real.sqrt_mul (mul_nonneg hB₂ (sq_nonneg _)), Real.sqrt_mul hB₂,
        Real.sqrt_sq hF₂, Real.sqrt_sq (norm_nonneg _)])

end QG.Scalar.Fields
