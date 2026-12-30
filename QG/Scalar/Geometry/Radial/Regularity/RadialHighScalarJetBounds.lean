import QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorPrices

/-! Ordered Lebesgue jet estimates at any finite spatial order. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet.HighScalar
open QG.ScalarModel QG.Geometry

open private radial_memLp_mul_of_sup radial_productLists_length from QG.Scalar.Geometry.Radial.Evolution.RadialOrderedProduct
open private radial_word_add radial_word_scale from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice

set_option backward.isDefEq.respectTransparency false

/-- Bounded ordered spatial derivatives through order `m`. -/
structure CoefficientJets (m : ℕ) (B : ℝ) (f : Function3) : Prop where
  smooth : ∀ n : ℕ, ContDiff ℝ n f
  bound : ∀ l : List Axis, l.length ≤ m → ∀ x, ‖spatialDerivative f l x‖ ≤ B

/-- Square-integrable ordered spatial derivatives through order `m`. -/
structure RateJets (m : ℕ) (G : ℝ) (f : Function3) : Prop where
  smooth : ∀ n : ℕ, ContDiff ℝ n f
  bound : ∀ l : List Axis, l.length ≤ m →
    MemLp (spatialDerivative f l) 2 volume ∧ lpNorm (spatialDerivative f l) 2 volume ≤ G

/-- A bounded value and positive-order square-integrable derivatives. -/
structure ValueJets (m : ℕ) (G : ℝ) (f : Function3) : Prop where
  smooth : ∀ n : ℕ, ContDiff ℝ n f
  value : ∀ x, ‖f x‖ ≤ G
  bound : ∀ l : List Axis, 0 < l.length → l.length ≤ m →
    MemLp (spatialDerivative f l) 2 volume ∧ lpNorm (spatialDerivative f l) 2 volume ≤ G

variable {m : ℕ}

private theorem ordered_product_of_splits {f g : Function3}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    {D : ℝ} (hD : 0 ≤ D) (l : List Axis) (hl : l.length ≤ m)
    (h : ∀ p ∈ productLists l,
      let u := fun x => spatialDerivative f p.1 x * spatialDerivative g p.2 x
      MemLp u 2 volume ∧ lpNorm u 2 volume ≤ D) :
    MemLp (spatialDerivative (fun x => f x * g x) l) 2 volume ∧
      lpNorm (spatialDerivative (fun x => f x * g x) l) 2 volume ≤ (2 ^ m) * D := by
  let P := productLists l
  let U (i : Fin P.length) := fun x => spatialDerivative f P[i].1 x * spatialDerivative g P[i].2 x
  have hu (i : Fin P.length) := h P[i] (List.getElem_mem (l := P) i.isLt)
  rw [spatial_product hf hg]
  simp_rw [sum_map_eq_finset]
  change MemLp (fun x => ∑ i, U i x) 2 volume ∧ lpNorm (fun x => ∑ i, U i x) 2 volume ≤ _
  have he : (fun x => ∑ i, U i x) = ∑ i, U i :=
    funext fun x => (Finset.sum_apply x _ _).symm
  have hU : MemLp (∑ i, U i) 2 volume := by
    rw [← he]
    exact memLp_finsetSum Finset.univ fun i _ => (hu i).1
  rw [he]
  refine ⟨hU, (lpNorm_sum_le (s := Finset.univ) (fun i _ => (hu i).1) (by norm_num)).trans ?_⟩
  calc
    (∑ i, lpNorm (U i) 2 volume) ≤ ∑ _ : Fin P.length, D := Finset.sum_le_sum fun i _ => (hu i).2
    _ = (P.length : ℝ) * D := by simp
    _ ≤ (2 ^ m) * D := by
      apply mul_le_mul_of_nonneg_right _ hD
      change ((productLists l).length : ℝ) ≤ (2 ^ m)
      rw [radial_productLists_length]
      exact_mod_cast (show (2 : ℕ) ^ l.length ≤ (2 ^ m) from pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hl)

/-- Multiplication by a coefficient with bounded ordered jets costs at
most ((2 ^ m)) times the common coefficient bound on each L² word through `m`. -/
private theorem ordered_rate_product_price {f g : Function3}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hSup : ∀ a : List Axis, a.length ≤ m → ∀ x, ‖spatialDerivative f a x‖ ≤ B)
    (hNorm : ∀ a : List Axis, a.length ≤ m →
      MemLp (spatialDerivative g a) 2 volume ∧ lpNorm (spatialDerivative g a) 2 volume ≤ G)
    (l : List Axis) (hl : l.length ≤ m) :
    MemLp (spatialDerivative (fun x => f x * g x) l) 2 volume ∧
      lpNorm (spatialDerivative (fun x => f x * g x) l) 2 volume ≤ (2 ^ m) * (B * G) := by
  apply ordered_product_of_splits hf hg (mul_nonneg hB hG) l hl
  intro p hp
  obtain ⟨h₁,h₂,_⟩ := productLists_spec hp
  obtain ⟨hm,hp⟩ := hNorm p.2 (h₂.length_le.trans hl)
  exact radial_memLp_mul_of_sup (spatial_smooth hf p.1 0).continuous hm hB
    (hSup p.1 (h₁.length_le.trans hl)) hp

/-- A value variation may be homogeneous at order zero. Its positive
ordered jets are in L², and its value is bounded. The coefficient's L²
jets cover the Leibniz term with no derivatives on the variation. -/
private theorem ordered_value_product_price {f g : Function3}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hSup : ∀ a : List Axis, a.length ≤ m → ∀ x, ‖spatialDerivative f a x‖ ≤ B)
    (hCoeff : ∀ a : List Axis, a.length ≤ m →
      MemLp (spatialDerivative f a) 2 volume ∧ lpNorm (spatialDerivative f a) 2 volume ≤ B)
    (hValue : ∀ x, ‖g x‖ ≤ G)
    (hNorm : ∀ a : List Axis, 0 < a.length → a.length ≤ m →
      MemLp (spatialDerivative g a) 2 volume ∧ lpNorm (spatialDerivative g a) 2 volume ≤ G)
    (l : List Axis) (hl : l.length ≤ m) :
    MemLp (spatialDerivative (fun x => f x * g x) l) 2 volume ∧
      lpNorm (spatialDerivative (fun x => f x * g x) l) 2 volume ≤ (2 ^ m) * (B * G) := by
  apply ordered_product_of_splits hf hg (mul_nonneg hB hG) l hl
  intro p hp
  obtain ⟨h₁,h₂,_⟩ := productLists_spec hp
  cases h : p.2 with
  | nil =>
    obtain ⟨hm,hp⟩ := hCoeff p.1 (h₁.length_le.trans hl)
    simpa only [mul_comm, h, spatialDerivative, List.foldr_nil] using
      radial_memLp_mul_of_sup (hg 0).continuous hm hG hValue hp
  | cons i a =>
    obtain ⟨hm,hp⟩ := hNorm p.2 (by simp [h]) (h₂.length_le.trans hl)
    simpa only [h] using radial_memLp_mul_of_sup (spatial_smooth hf p.1 0).continuous hm hB
      (hSup p.1 (h₁.length_le.trans hl)) hp

namespace RateJets

theorem mono {B G : ℝ} {f : Function3} (h : RateJets m B f) (hBG : B ≤ G) :
    RateJets m G f :=
  ⟨h.smooth, fun l hl => ⟨(h.bound l hl).1, (h.bound l hl).2.trans hBG⟩⟩

theorem add {B G : ℝ} {f g : Function3} (hf : RateJets m B f) (hg : RateJets m G g) :
    RateJets m (B + G) (f + g) := by
  refine ⟨fun n => (hf.smooth n).add (hg.smooth n), fun l hl => ?_⟩
  rw [radial_word_add hf.smooth hg.smooth]
  obtain ⟨hfm, hfb⟩ := hf.bound l hl
  obtain ⟨hgm, hgb⟩ := hg.bound l hl
  exact ⟨hfm.add hgm, (lpNorm_add_le (g := spatialDerivative g l) hfm (by norm_num)).trans (add_le_add hfb hgb)⟩

theorem scale {G : ℝ} {f : Function3} (hf : RateJets m G f) (c : ℝ) :
    RateJets m (‖c‖ * G) (c • f) := by
  refine ⟨fun n => (hf.smooth n).const_smul c, fun l hl => ?_⟩
  rw [radial_word_scale]
  obtain ⟨hm, hb⟩ := hf.bound l hl
  refine ⟨hm.const_smul c, ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

end RateJets

namespace CoefficientJets

theorem mul {B G : ℝ} {f g : Function3}
    (hf : CoefficientJets m B f) (hg : CoefficientJets m G g)
    (hB : 0 ≤ B) (hG : 0 ≤ G) :
    CoefficientJets m ((2 ^ m) * (B * G)) (fun x => f x * g x) := by
  refine ⟨fun n => (hf.smooth n).mul (hg.smooth n), fun l hl x => ?_⟩
  rw [spatial_product hf.smooth hg.smooth]
  simp_rw [sum_map_eq_finset]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (productLists l).length, B * G := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨h₁,h₂,_⟩ := productLists_spec (List.getElem_mem i.isLt)
      rw [norm_mul]
      exact mul_le_mul (hf.bound _ (h₁.length_le.trans hl) x)
        (hg.bound _ (h₂.length_le.trans hl) x) (norm_nonneg _) hB
    _ = ((productLists l).length : ℝ) * (B * G) := by simp
    _ ≤ (2 ^ m) * (B * G) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hB hG)
      rw [radial_productLists_length]
      exact_mod_cast (show (2 : ℕ) ^ l.length ≤ (2 ^ m) from pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hl)

theorem mul_rate {B G : ℝ} {f g : Function3}
    (hf : CoefficientJets m B f) (hg : RateJets m G g)
    (hB : 0 ≤ B) (hG : 0 ≤ G) :
    RateJets m ((2 ^ m) * (B * G)) (fun x => f x * g x) :=
  ⟨fun n => (hf.smooth n).mul (hg.smooth n),
    ordered_rate_product_price hf.smooth hg.smooth hB hG hf.bound hg.bound⟩

theorem mul_value {B G : ℝ} {f g : Function3}
    (hf : CoefficientJets m B f) (hL : RateJets m B f) (hg : ValueJets m G g)
    (hB : 0 ≤ B) (hG : 0 ≤ G) :
    RateJets m ((2 ^ m) * (B * G)) (fun x => f x * g x) :=
  ⟨fun n => (hf.smooth n).mul (hg.smooth n),
    ordered_value_product_price hf.smooth hg.smooth hB hG hf.bound hL.bound hg.value hg.bound⟩

end CoefficientJets

namespace ValueJets

theorem mono {B G : ℝ} {f : Function3} (h : ValueJets m B f) (hBG : B ≤ G) :
    ValueJets m G f :=
  ⟨h.smooth, fun x => (h.value x).trans hBG,
    fun l h₀ hl => ⟨(h.bound l h₀ hl).1, (h.bound l h₀ hl).2.trans hBG⟩⟩

theorem add {B G : ℝ} {f g : Function3} (hf : ValueJets m B f) (hg : ValueJets m G g) :
    ValueJets m (B + G) (f + g) := by
  refine ⟨fun n => (hf.smooth n).add (hg.smooth n),
    fun x => (norm_add_le _ _).trans (add_le_add (hf.value x) (hg.value x)), fun l h₀ hl => ?_⟩
  rw [radial_word_add hf.smooth hg.smooth]
  obtain ⟨hfm, hfb⟩ := hf.bound l h₀ hl
  obtain ⟨hgm, hgb⟩ := hg.bound l h₀ hl
  exact ⟨hfm.add hgm, (lpNorm_add_le (g := spatialDerivative g l) hfm (by norm_num)).trans
    (add_le_add hfb hgb)⟩

theorem scale {G : ℝ} {f : Function3} (hf : ValueJets m G f) (c : ℝ) :
    ValueJets m (‖c‖ * G) (c • f) := by
  refine ⟨fun n => (hf.smooth n).const_smul c, fun x => ?_, fun l h₀ hl => ?_⟩
  · rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hf.value x) (norm_nonneg _)
  · rw [radial_word_scale]
    obtain ⟨hm, hb⟩ := hf.bound l h₀ hl
    refine ⟨hm.const_smul c, ?_⟩
    rw [lpNorm_const_smul, coe_nnnorm]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

end ValueJets

namespace CoefficientJets

theorem mono {B C : ℝ} {f : Function3} (hf : CoefficientJets m B f) (hBC : B ≤ C) :
    CoefficientJets m C f :=
  ⟨hf.smooth, fun l hl x => (hf.bound l hl x).trans hBC⟩

theorem scale {B : ℝ} {f : Function3} (hf : CoefficientJets m B f) (c : ℝ) :
    CoefficientJets m (‖c‖ * B) (c • f) := by
  refine ⟨fun n => (hf.smooth n).const_smul c, fun l hl x => ?_⟩
  rw [radial_word_scale, Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hf.bound l hl x) (norm_nonneg _)

theorem add {B C : ℝ} {f g : Function3}
    (hf : CoefficientJets m B f) (hg : CoefficientJets m C g) :
    CoefficientJets m (B + C) (f + g) := by
  refine ⟨fun n => (hf.smooth n).add (hg.smooth n), fun l hl x => ?_⟩
  rw [radial_word_add hf.smooth hg.smooth, Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (hf.bound l hl x) (hg.bound l hl x))

end CoefficientJets
/-- A bounded coefficient whose positive jets are in L² preserves
homogeneous value estimates. -/
theorem coefficient_mul_homogeneous {f g : Function3} {B G : ℝ}
    (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hf : CoefficientJets m B f) (hfV : ValueJets m B f) (hg : ValueJets m G g) :
    ValueJets m ((2 ^ m) * (B * G)) (fun x => f x * g x) := by
  refine ⟨fun n => (hf.smooth n).mul (hg.smooth n), fun x => ?_, fun l h₀ hl => ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul (hfV.value x) (hg.value x) (norm_nonneg _) hB).trans
      (le_mul_of_one_le_left (mul_nonneg hB hG) (one_le_pow₀ (by norm_num)))
  · apply ordered_product_of_splits hf.smooth hg.smooth (mul_nonneg hB hG) l hl
    intro p hp
    obtain ⟨h₁,h₂,hlen⟩ := productLists_spec hp
    by_cases h : p.2 = []
    · have hpos : 0 < p.1.length := by simp only [h, List.length_nil, add_zero] at hlen; omega
      obtain ⟨hm,hb⟩ := hfV.bound p.1 hpos (h₁.length_le.trans hl)
      simpa only [h, spatialDerivative, List.foldr_nil, mul_comm] using
        radial_memLp_mul_of_sup (hg.smooth 0).continuous hm hG hg.value hb
    · have hpos : 0 < p.2.length :=
        Nat.pos_of_ne_zero (fun hlen => h (List.length_eq_zero_iff.mp hlen))
      obtain ⟨hm,hb⟩ := hg.bound p.2 hpos (h₂.length_le.trans hl)
      exact radial_memLp_mul_of_sup (spatial_smooth hf.smooth p.1 0).continuous hm hB
        (hf.bound p.1 (h₁.length_le.trans hl)) hb

end QG.Scalar.Geometry.Dirichlet.HighScalar
