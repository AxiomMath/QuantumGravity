import QG.Scalar.Measurements.Survey.Apparatus.PilotSeparatedSynthesis

/-! A certificate that a symbol is a sum of controlled separable terms. -/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal

namespace QG.Scalar.Laboratory.NativePilotAdmission

variable {X I : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Budget for the sum of the products of the spatial and spectral suprema. -/
def GrazingSeparatedBound (μ : Measure X) (F : X → I → ℂ) (D : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (q : J → X → ℂ) (m : J → I → ℂ) (A B : J → ℝ),
    (∀ j, 0 ≤ A j) ∧ (∀ j, 0 ≤ B j) ∧
    (∀ j, AEStronglyMeasurable (q j) μ) ∧ (∀ j, ∀ᵐ x ∂μ, ‖q j x‖ ≤ A j) ∧
    (∀ j i, ‖m j i‖ ≤ B j) ∧
    (∀ᵐ x ∂μ, ∀ i, F x i = ∑ j, q j x * m j i) ∧
    (∑ j, A j * B j) ≤ D

namespace GrazingSeparatedBound

theorem norm_nonneg_bound {F : X → I → ℂ} {D : ℝ} (h : GrazingSeparatedBound μ F D) :
    0 ≤ D := by
  obtain ⟨J, _, q, m, A, B, hA, hB, hq, hb, hm, hF, hD⟩ := h
  exact (Finset.sum_nonneg fun j _ => mul_nonneg (hA j) (hB j)).trans hD

theorem mono {F : X → I → ℂ} {D E : ℝ} (h : GrazingSeparatedBound μ F D) (hDE : D ≤ E) :
    GrazingSeparatedBound μ F E := by
  obtain ⟨J, _, q, m, A, B, hA, hB, hq, hb, hm, hF, hD⟩ := h
  exact ⟨J, inferInstance, q, m, A, B, hA, hB, hq, hb, hm, hF, hD.trans hDE⟩

theorem congr {F G : X → I → ℂ} {D : ℝ} (h : GrazingSeparatedBound μ F D)
    (he : F =ᵐ[μ] G) : GrazingSeparatedBound μ G D := by
  obtain ⟨J, _, q, m, A, B, hA, hB, hq, hb, hm, hF, hD⟩ := h
  refine ⟨J, inferInstance, q, m, A, B, hA, hB, hq, hb, hm, ?_, hD⟩
  filter_upwards [hF, he] with x hx he
  simpa only [← he] using hx

theorem single (q : X → ℂ) (m : I → ℂ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq : AEStronglyMeasurable q μ) (hb : ∀ᵐ x ∂μ, ‖q x‖ ≤ A) (hm : ∀ i, ‖m i‖ ≤ B) :
    GrazingSeparatedBound μ (fun x i => q x * m i) (A * B) := by
  exact ⟨Unit, inferInstance, fun _ => q, fun _ => m, fun _ => A, fun _ => B,
    fun _ => hA, fun _ => hB, fun _ => hq, fun _ => hb, fun _ => hm,
    ae_of_all μ fun x i => by simp, by simp⟩

theorem add {F G : X → I → ℂ} {D E : ℝ}
    (h : GrazingSeparatedBound μ F D) (g : GrazingSeparatedBound μ G E) :
    GrazingSeparatedBound μ (fun x i => F x i + G x i) (D + E) := by
  obtain ⟨J, _, q, m, A, B, hA, hB, hq, hb, hm, hF, hD⟩ := h
  obtain ⟨K, _, r, n, C, H, hC, hH, hr, hc, hn, hG, hE⟩ := g
  refine ⟨J ⊕ K, inferInstance, Sum.elim q r, Sum.elim m n, Sum.elim A C, Sum.elim B H,
    Sum.rec hA hC, Sum.rec hB hH, Sum.rec hq hr, Sum.rec hb hc, Sum.rec hm hn, ?_, ?_⟩
  · filter_upwards [hF, hG] with x hx hy
    intro i
    rw [hx i, hy i, Fintype.sum_sum_type]
    rfl
  · rw [Fintype.sum_sum_type]
    exact add_le_add hD hE

theorem mul {F G : X → I → ℂ} {D E : ℝ}
    (h : GrazingSeparatedBound μ F D) (g : GrazingSeparatedBound μ G E) :
    GrazingSeparatedBound μ (fun x i => F x i * G x i) (D * E) := by
  obtain ⟨J, _, q, m, A, B, hA, hB, hq, hb, hm, hF, hD⟩ := h
  obtain ⟨K, _, r, n, C, H, hC, hH, hr, hc, hn, hG, hE⟩ := g
  refine ⟨J × K, inferInstance, fun j x => q j.1 x * r j.2 x, fun j i => m j.1 i * n j.2 i,
    fun j => A j.1 * C j.2, fun j => B j.1 * H j.2,
    fun j => mul_nonneg (hA _) (hC _), fun j => mul_nonneg (hB _) (hH _),
    fun j => (hq j.1).mul (hr j.2), ?_, ?_, ?_, ?_⟩
  · intro j
    filter_upwards [hb j.1, hc j.2] with x hx hy
    rw [norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) (hA _)
  · intro j i
    rw [norm_mul]
    exact mul_le_mul (hm _ _) (hn _ _) (norm_nonneg _) (hB _)
  · filter_upwards [hF, hG] with x hx hy
    intro i
    rw [hx i, hy i, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · rw [Fintype.sum_prod_type]
    calc
      _ = (∑ j, A j * B j) * (∑ k, C k * H k) := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      _ ≤ D * E := mul_le_mul hD hE (Finset.sum_nonneg fun k _ => mul_nonneg (hC k) (hH k))
        ((Finset.sum_nonneg fun j _ => mul_nonneg (hA j) (hB j)).trans hD)

theorem of_spatial (q : X → ℂ) {D : ℝ} (hD : 0 ≤ D)
    (hq : AEStronglyMeasurable q μ) (hb : ∀ᵐ x ∂μ, ‖q x‖ ≤ D) :
    GrazingSeparatedBound μ (fun x (_ : I) => q x) D := by
  simpa only [mul_one] using single (I := I) q (fun _ => 1) hD zero_le_one hq hb
    (fun _ => norm_one.le)

theorem of_spectral (m : I → ℂ) {D : ℝ} (hD : 0 ≤ D) (hm : ∀ i, ‖m i‖ ≤ D) :
    GrazingSeparatedBound μ (fun _x i => m i) D := by
  simpa only [one_mul] using single (μ := μ) (fun _ => 1) m zero_le_one hD aestronglyMeasurable_const
    (ae_of_all _ fun _ => norm_one.le) hm

theorem smul {F : X → I → ℂ} {D : ℝ} (h : GrazingSeparatedBound μ F D) (a : ℂ) :
    GrazingSeparatedBound μ (fun x i => a * F x i) (‖a‖ * D) :=
  (of_spatial (I := I) (fun _ : X => a) (norm_nonneg a) aestronglyMeasurable_const
    (ae_of_all _ fun _ => le_rfl)).mul h

theorem negate {F : X → I → ℂ} {D : ℝ} (h : GrazingSeparatedBound μ F D) :
    GrazingSeparatedBound μ (fun x i => -F x i) D := by
  simpa only [norm_neg, norm_one, one_mul, neg_mul] using h.smul (-1)

theorem synthesis [Fintype I] {F : X → I → ℂ} {D : ℝ} (h : GrazingSeparatedBound μ F D)
    (e : I → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (f : I → X → ℂ)
    (hf : ∀ i, e i =ᵐ[μ] f i) (c : I → ℂ) (v : Lp ℂ 2 μ)
    (profile : ∀ᵐ x ∂μ, v x = ∑ i, (c i * F x i) * f i x) :
    ‖v‖ ≤ D * Real.sqrt (∑ i, ‖c i‖ ^ 2) := by
  obtain ⟨J, _, q, m, A, B, hA, hB, hq, hb, hm, hF, hD⟩ := h
  refine (separatedFourierError_bound e he f hf c v q m A B hA hB hq hb hm ?_).trans
    (mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg _))
  filter_upwards [profile, hF] with x hx hy
  simpa only [hy] using hx

end GrazingSeparatedBound


end QG.Scalar.Laboratory.NativePilotAdmission
