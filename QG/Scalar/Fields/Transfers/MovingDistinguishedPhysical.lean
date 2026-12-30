import QG.Scalar.Fields.Transfers.MovingDistinguishedDividedForm

/-! Physical momentum transfer and the four spectral caps of a divided
distinguished row in the ordered wait. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal QG.Spectral
open private movingDistinguished_cap_graph movingDistinguished_midpoint_measurable
  movingDistinguished_midpoint_majorized from QG.Scalar.Fields.Transfers.MovingDistinguishedMidpoint

variable {H : Hilbert} {d e : ℕ}

/-- Read the incoming hard momentum as a function of the outgoing one.
Conservation adds the outgoing minus incoming soft sum with the
physical factor ħ/r. -/
def movingDistinguishedPhysicalTransfer (h r : ℝ)
    (p : MovingDistinguishedActive d × MovingDistinguishedActive e) : Space3 :=
  (h/r) • ((∑ i : Fin d, p.1.2.1 i) - ∑ j : Fin e, p.2.2.1 j)

theorem movingDistinguishedPhysicalTransfer_measurable (h r : ℝ) :
    Measurable (movingDistinguishedPhysicalTransfer (d := d) (e := e) h r) := by
  have h₁ : Measurable (fun p : MovingDistinguishedActive d × MovingDistinguishedActive e =>
      ∑ i : Fin d, p.1.2.1 i) :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_fst.snd.fst
  have h₂ : Measurable (fun p : MovingDistinguishedActive d × MovingDistinguishedActive e =>
      ∑ j : Fin e, p.2.2.1 j) :=
    Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_snd.snd.fst
  exact (h₁.sub h₂).const_smul (h/r)

/-- Total physical momentum agrees at the two endpoints of the
transfer, with spectator momentum identical at both ends. -/
theorem movingDistinguishedPhysicalTransfer_conserves (h r : ℝ)
    (p : MovingDistinguishedActive d × MovingDistinguishedActive e) (k : Space3) :
    k + (h/r) • (∑ i : Fin d, p.1.2.1 i) =
      (k + movingDistinguishedPhysicalTransfer h r p) + (h/r) • (∑ j : Fin e, p.2.2.1 j) := by
  rw [movingDistinguishedPhysicalTransfer,smul_sub]
  abel

private theorem movingDistinguished_physical_support (S : Sectors H)
    {w s : Space3 → ℝ} (hw : Measurable w) (hs : Measurable s)
    {g f : ℝ → ℂ} (hg : IsBoundedBorel g) (hf : IsBoundedBorel f) {C : ℝ}
    (hCap : ∀ x, C < x → f x = 0) (u : H.E) (n : ℕ) :
    let A := (sharpAdditiveObservable w hw).spectral S
    let B := (sharpAdditiveObservable s hs).spectral S
    ∀ᵐ p ∂dm n, S.wave n (A.bounded g (B.bounded f u)) p.1 p.2 ≠ 0 →
      (∑ i, s (p.1 i)) ≤ C := by
  intro A B
  have h₁ := (sharpAdditiveObservable w hw).spectral_bounded S hg n (B.bounded f u)
  have h₂ := (sharpAdditiveObservable s hs).spectral_bounded S hf n u
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₁,
    Measure.quasiMeasurePreserving_fst.ae h₂] with p h₁ h₂ hp
  by_contra! h
  apply hp
  have he : f ((sharpAdditiveObservable s hs).value n p.1) = 0 := hCap _ h
  rw [h₁,h₂,he,zero_smul,smul_zero]
  rfl

set_option maxHeartbeats 1200000 in
/-- Apply the hard and soft spectral caps to an arbitrary admissible
kernel in the original transfer variables. -/
theorem movingDistinguished_physical_row_capped (S : Sectors H) (u v : H.E)
    {w₁ w₂ s₁ s₂ : Space3 → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hs₁ : Measurable s₁) (hs₂ : Measurable s₂)
    {M₁ M₂ N₁ N₂ C₁ C₂ B₁ B₂ F₁ F₂ : ℝ}
    (hM₁ : ∀ k, w₁ k ∈ Set.Icc 0 M₁) (hM₂ : ∀ k, w₂ k ∈ Set.Icc 0 M₂)
    (hN₁ : ∀ k, s₁ k ∈ Set.Icc 0 N₁) (hN₂ : ∀ k, s₂ k ∈ Set.Icc 0 N₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hF₁ : 0 ≤ F₁) (hF₂ : 0 ≤ F₂)
    {g₁ g₂ f₁ f₂ : ℝ → ℂ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hgB₁ : ∀ x, ‖g₁ x‖ ≤ F₁) (hgB₂ : ∀ x, ‖g₂ x‖ ≤ F₂)
    (hgS₁ : ∀ x, x ∉ Set.Icc 0 B₁ → g₁ x = 0) (hgS₂ : ∀ x, x ∉ Set.Icc 0 B₂ → g₂ x = 0)
    (hf₁ : IsBoundedBorel f₁) (hf₂ : IsBoundedBorel f₂)
    (hfS₁ : ∀ x, C₁ < x → f₁ x = 0) (hfS₂ : ∀ x, C₂ < x → f₂ x = 0)
    {q : MovingDistinguishedActive d × MovingDistinguishedActive e → Space3} (hq : Measurable q)
    {K : ∀ n, MovingDistinguishedKernel d e n}
    {D : MovingDistinguishedActive d × MovingDistinguishedActive e → ℂ}
    (hD : MemLp D 2 ((movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure e)))
    (hK : ∀ n, AEStronglyMeasurable (K n)
      (((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))).prod
        (movingDistinguishedActiveMeasure e)))
    (hMajor : ∀ n, ∀ᵐ p ∂((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))).prod
      (movingDistinguishedActiveMeasure e), ‖K n p‖ ≤ ‖D (p.1.1,p.2)‖) :
    let A₁ := (sharpAdditiveObservable w₁ hw₁).spectral S
    let A₂ := (sharpAdditiveObservable w₂ hw₂).spectral S
    let P₁ := (sharpAdditiveObservable s₁ hs₁).spectral S
    let P₂ := (sharpAdditiveObservable s₂ hs₂).spectral S
    let U := P₁.bounded f₁ u
    let V := P₂.bounded f₂ v
    Summable (fun n => ‖movingDistinguishedDividedTerm S (A₁.bounded g₁ U)
      (A₂.bounded g₂ V) w₁ w₂ s₁ s₂ q K n‖) ∧
    ‖movingDistinguishedDividedForm S (A₁.bounded g₁ U) (A₂.bounded g₂ V) w₁ w₂ s₁ s₂ q
      K‖ ≤
      Real.sqrt (∫ p, ‖D p‖^2
        ∂(movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure e)) *
      (Real.sqrt (C₁^d * B₁) * F₁ * ‖U‖ * (Real.sqrt (C₂^e * B₂) * F₂ * ‖V‖)) := by
  intro A₁ A₂ P₁ P₂ U V
  obtain ⟨y,hy,hyB⟩ := movingDistinguished_cap_graph A₁ hB₁ hF₁ hg₁ hgB₁ hgS₁ U
  obtain ⟨z,hz,hzB⟩ := movingDistinguished_cap_graph A₂ hB₂ hF₂ hg₂ hgB₂ hgS₂ V
  obtain ⟨hSum,h⟩ := movingDistinguishedDivided_form_bound S hw₁ hw₂ hs₁ hs₂ hM₁ hM₂ hN₁ hN₂ hC₁ hC₂
    (movingDistinguished_physical_support S hw₁ hs₁ ⟨hg₁,F₁,hgB₁⟩ hf₁ hfS₁ u)
    (movingDistinguished_physical_support S hw₂ hs₂ ⟨hg₂,F₂,hgB₂⟩ hf₂ hfS₂ v)
    hy hz hq hD hK hMajor
  refine ⟨hSum,h.trans (mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (by positivity))
    (Real.sqrt_nonneg _))⟩
  · calc
      _ ≤ Real.sqrt (C₁^d * (B₁ * F₁^2 * ‖U‖^2)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hyB (pow_nonneg hC₁ _))
      _ = _ := by
        rw [show C₁^d * (B₁ * F₁^2 * ‖U‖^2) = ((C₁^d * B₁) * F₁^2) * ‖U‖^2 by ring,
          Real.sqrt_mul (mul_nonneg (mul_nonneg (pow_nonneg hC₁ _) hB₁) (sq_nonneg _)),
          Real.sqrt_mul (mul_nonneg (pow_nonneg hC₁ _) hB₁),
          Real.sqrt_sq hF₁, Real.sqrt_sq (norm_nonneg _)]
  · calc
      _ ≤ Real.sqrt (C₂^e * (B₂ * F₂^2 * ‖V‖^2)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hzB (pow_nonneg hC₂ _))
      _ = _ := by
        rw [show C₂^e * (B₂ * F₂^2 * ‖V‖^2) = ((C₂^e * B₂) * F₂^2) * ‖V‖^2 by ring,
          Real.sqrt_mul (mul_nonneg (mul_nonneg (pow_nonneg hC₂ _) hB₂) (sq_nonneg _)),
          Real.sqrt_mul (mul_nonneg (pow_nonneg hC₂ _) hB₂),
          Real.sqrt_sq hF₂, Real.sqrt_sq (norm_nonneg _)]

/-- Apply the soft and hard guards at both endpoints of the physical
Weyl-translated row. Its divided estimate depends on the soft
spectral caps and on the square roots of the two hard caps, with
all active integrations on the original Cartesian and spin measures. -/
theorem movingDistinguished_physical_capped (S : Sectors H) (u v : H.E) (h r : ℝ)
    {w₁ w₂ s₁ s₂ : Space3 → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hs₁ : Measurable s₁) (hs₂ : Measurable s₂)
    {M₁ M₂ N₁ N₂ C₁ C₂ B₁ B₂ F₁ F₂ : ℝ}
    (hM₁ : ∀ k, w₁ k ∈ Set.Icc 0 M₁) (hM₂ : ∀ k, w₂ k ∈ Set.Icc 0 M₂)
    (hN₁ : ∀ k, s₁ k ∈ Set.Icc 0 N₁) (hN₂ : ∀ k, s₂ k ∈ Set.Icc 0 N₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hF₁ : 0 ≤ F₁) (hF₂ : 0 ≤ F₂)
    {g₁ g₂ f₁ f₂ : ℝ → ℂ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hgB₁ : ∀ x, ‖g₁ x‖ ≤ F₁) (hgB₂ : ∀ x, ‖g₂ x‖ ≤ F₂)
    (hgS₁ : ∀ x, x ∉ Set.Icc 0 B₁ → g₁ x = 0) (hgS₂ : ∀ x, x ∉ Set.Icc 0 B₂ → g₂ x = 0)
    (hf₁ : IsBoundedBorel f₁) (hf₂ : IsBoundedBorel f₂)
    (hfS₁ : ∀ x, C₁ < x → f₁ x = 0) (hfS₂ : ∀ x, C₂ < x → f₂ x = 0)
    {a l b : (MovingDistinguishedActive d × MovingDistinguishedActive e) × Space3 → ℂ}
    (ha : Measurable a) (hl : Measurable l) (hb : Measurable b)
    {D : MovingDistinguishedActive d × MovingDistinguishedActive e → ℂ}
    (hD : MemLp D 2 ((movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure e)))
    (hMajor : ∀ p k, ‖a (p,k)‖ ≤ ‖D p‖)
    (hLeft : ∀ p k, ‖l (p,k)‖ ≤ 1) (hRight : ∀ p k, ‖b (p,k)‖ ≤ 1) :
    let A₁ := (sharpAdditiveObservable w₁ hw₁).spectral S
    let A₂ := (sharpAdditiveObservable w₂ hw₂).spectral S
    let P₁ := (sharpAdditiveObservable s₁ hs₁).spectral S
    let P₂ := (sharpAdditiveObservable s₂ hs₂).spectral S
    let q := movingDistinguishedPhysicalTransfer (d := d) (e := e) h r
    let U := P₁.bounded f₁ u
    let V := P₂.bounded f₂ v
    Summable (fun n => ‖movingDistinguishedDividedTerm S (A₁.bounded g₁ U)
      (A₂.bounded g₂ V) w₁ w₂ s₁ s₂ q (movingDistinguishedMidpointKernel q a l b) n‖) ∧
    ‖movingDistinguishedDividedForm S (A₁.bounded g₁ U) (A₂.bounded g₂ V) w₁ w₂ s₁ s₂ q
      (movingDistinguishedMidpointKernel q a l b)‖ ≤
      Real.sqrt (∫ p, ‖D p‖^2
        ∂(movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure e)) *
      (Real.sqrt (C₁^d * B₁) * F₁ * ‖U‖ * (Real.sqrt (C₂^e * B₂) * F₂ * ‖V‖)) := by
  intro A₁ A₂ P₁ P₂ q U V
  have hq : Measurable q := movingDistinguishedPhysicalTransfer_measurable h r
  exact movingDistinguished_physical_row_capped S u v hw₁ hw₂ hs₁ hs₂ hM₁ hM₂ hN₁ hN₂
    hC₁ hC₂ hB₁ hB₂ hF₁ hF₂ hg₁ hg₂ hgB₁ hgB₂ hgS₁ hgS₂ hf₁ hf₂ hfS₁ hfS₂ hq hD
    (fun n => (movingDistinguished_midpoint_measurable hq ha hl hb n).aestronglyMeasurable)
    (fun n => ae_of_all _ (movingDistinguished_midpoint_majorized q a l b hMajor hLeft hRight n))

end QG.Scalar.Fields
