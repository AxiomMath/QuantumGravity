import QG.Scalar.Geometry.Radial.Evolution.RadialOrderedProduct
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedMomentum

/-! Quantitative order-six source estimate for the differentiated momentum
constraint in spatial Lebesgue measure. -/

noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry

set_option backward.isDefEq.respectTransparency false

open private gammaJet from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedMomentum
open private radial_productLists_length from QG.Scalar.Geometry.Radial.Evolution.RadialOrderedProduct
open private spatialDerivative_add_of_order from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedConstraintRay
open private spatialDifferentialWord_const_smul from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets

/-- Bounded ordered spatial derivatives through order six. -/
structure RadialCoefficientJets (B : ℝ) (f : Function3) : Prop where
  smooth : ∀ n : ℕ, ContDiff ℝ n f
  bound : ∀ l : List Axis, l.length ≤ 6 → ∀ x, ‖spatialDerivative f l x‖ ≤ B

/-- Square-integrable ordered spatial derivatives through order six. -/
structure RadialRateJets (G : ℝ) (f : Function3) : Prop where
  smooth : ∀ n : ℕ, ContDiff ℝ n f
  bound : ∀ l : List Axis, l.length ≤ 6 →
    MemLp (spatialDerivative f l) 2 volume ∧ lpNorm (spatialDerivative f l) 2 volume ≤ G

/-- A bounded value and positive-order square-integrable derivatives.
There is no ordinary L² premise on the undifferentiated configuration. -/
structure RadialValueJets (G : ℝ) (f : Function3) : Prop where
  smooth : ∀ n : ℕ, ContDiff ℝ n f
  value : ∀ x, ‖f x‖ ≤ G
  bound : ∀ l : List Axis, 0 < l.length → l.length ≤ 6 →
    MemLp (spatialDerivative f l) 2 volume ∧ lpNorm (spatialDerivative f l) 2 volume ≤ G

private theorem radial_word_add {f g : Function3}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g) (l : List Axis) :
    spatialDerivative (f + g) l = spatialDerivative f l + spatialDerivative g l :=
  spatialDerivative_add_of_order l (hf _) (hg _)

private theorem radial_word_scale (c : ℝ) (f : Function3) (l : List Axis) :
    spatialDerivative (c • f) l = c • spatialDerivative f l := by
  rw [← spatialDifferentialWord_real, spatialDifferentialWord_const_smul, spatialDifferentialWord_real]

namespace RadialRateJets

theorem mono {B G : ℝ} {f : Function3} (h : RadialRateJets B f) (hBG : B ≤ G) :
    RadialRateJets G f :=
  ⟨h.smooth, fun l hl => ⟨(h.bound l hl).1, (h.bound l hl).2.trans hBG⟩⟩

theorem add {B G : ℝ} {f g : Function3} (hf : RadialRateJets B f) (hg : RadialRateJets G g) :
    RadialRateJets (B + G) (f + g) := by
  refine ⟨fun n => (hf.smooth n).add (hg.smooth n), fun l hl => ?_⟩
  rw [radial_word_add hf.smooth hg.smooth]
  obtain ⟨hfm, hfb⟩ := hf.bound l hl
  obtain ⟨hgm, hgb⟩ := hg.bound l hl
  exact ⟨hfm.add hgm, (lpNorm_add_le (g := spatialDerivative g l) hfm (by norm_num)).trans (add_le_add hfb hgb)⟩

theorem scale {G : ℝ} {f : Function3} (hf : RadialRateJets G f) (c : ℝ) :
    RadialRateJets (‖c‖ * G) (c • f) := by
  refine ⟨fun n => (hf.smooth n).const_smul c, fun l hl => ?_⟩
  rw [radial_word_scale]
  obtain ⟨hm, hb⟩ := hf.bound l hl
  refine ⟨hm.const_smul c, ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

theorem sub {B G : ℝ} {f g : Function3} (hf : RadialRateJets B f) (hg : RadialRateJets G g) :
    RadialRateJets (B + G) (f - g) := by
  simpa only [norm_neg, norm_one, one_mul, neg_one_smul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem sum {ι : Type*} {G : ℝ} {f : ι → Function3} (s : Finset ι)
    (h : ∀ i ∈ s, RadialRateJets G (f i)) :
    RadialRateJets ((s.card : ℝ) * G) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, Finset.sum_empty]
    exact ⟨fun _ => contDiff_const, fun l _ => by
      simp only [show (fun _ : Space3 => (0 : ℝ)) = (0 : Function3) by rfl,
        spatialDerivative_zero, MemLp.zero, lpNorm_zero, le_refl, and_self]⟩
  | insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    simp only [Finset.sum_insert hi]
    exact ((h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mono (by rw [add_comm])

end RadialRateJets

namespace RadialCoefficientJets

theorem mul {B G : ℝ} {f g : Function3}
    (hf : RadialCoefficientJets B f) (hg : RadialCoefficientJets G g)
    (hB : 0 ≤ B) (hG : 0 ≤ G) :
    RadialCoefficientJets (64 * (B * G)) (fun x => f x * g x) := by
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
    _ ≤ 64 * (B * G) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hB hG)
      rw [radial_productLists_length]
      exact_mod_cast (show 2 ^ l.length ≤ 64 from pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hl)

theorem mul_rate {B G : ℝ} {f g : Function3}
    (hf : RadialCoefficientJets B f) (hg : RadialRateJets G g)
    (hB : 0 ≤ B) (hG : 0 ≤ G) :
    RadialRateJets (64 * (B * G)) (fun x => f x * g x) :=
  ⟨fun n => (hf.smooth n).mul (hg.smooth n),
    radial_ordered_rate_product_price hf.smooth hg.smooth hB hG hf.bound hg.bound⟩

theorem mul_value {B G : ℝ} {f g : Function3}
    (hf : RadialCoefficientJets B f) (hL : RadialRateJets B f) (hg : RadialValueJets G g)
    (hB : 0 ≤ B) (hG : 0 ≤ G) :
    RadialRateJets (64 * (B * G)) (fun x => f x * g x) :=
  ⟨fun n => (hf.smooth n).mul (hg.smooth n),
    radial_ordered_value_product_price hf.smooth hg.smooth hB hG hf.bound hL.bound hg.value hg.bound⟩

end RadialCoefficientJets

private theorem radial_coefficient_div_two_sum {B : ℝ} {f g h : Function3}
    (hf : RadialCoefficientJets B f) (hg : RadialCoefficientJets B g)
    (hh : RadialCoefficientJets B h) :
    RadialCoefficientJets (3 * B / 2) (fun x => (f x + g x - h x) / 2) := by
  have he : (fun x => (f x + g x - h x) / 2) = (2⁻¹ : ℝ) • ((f + g) + (-1 : ℝ) • h) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    ring
  rw [he]
  refine ⟨fun n => ?_, fun l hl x => ?_⟩
  · exact (((hf.smooth n).add (hg.smooth n)).add
      ((hh.smooth n).const_smul (-1 : ℝ))).const_smul (2⁻¹ : ℝ)
  · rw [radial_word_scale, radial_word_add (f := f + g) (g := (-1 : ℝ) • h)
      (fun n => (hf.smooth n).add (hg.smooth n)) (fun n => (hh.smooth n).const_smul (-1 : ℝ)), radial_word_add hf.smooth hg.smooth, radial_word_scale]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, norm_mul]
    norm_num
    have hsum := (norm_add_le (spatialDerivative f l x + spatialDerivative g l x)
      (-(spatialDerivative h l x))).trans
      (add_le_add (norm_add_le _ _) (le_of_eq (norm_neg _)))
    have hs := hsum.trans (add_le_add (add_le_add (hf.bound l hl x) (hg.bound l hl x)) (hh.bound l hl x))
    simp only [Real.norm_eq_abs] at hs
    linarith only [hs]

private theorem radial_rate_div_two_sum {B : ℝ} {f g h : Function3}
    (hf : RadialRateJets B f) (hg : RadialRateJets B g) (hh : RadialRateJets B h) :
    RadialRateJets (3 * B / 2) (fun x => (f x + g x - h x) / 2) := by
  have he : (fun x => (f x + g x - h x) / 2) = (2⁻¹ : ℝ) • (f + g - h) := by
    funext x
    simp [div_eq_inv_mul, smul_eq_mul]
  rw [he]
  apply (((hf.add hg).sub hh).scale 2⁻¹).mono
  norm_num
  ring_nf
  norm_num

/-- The selected momentum source uses only order-six bounded coefficient jets,
order-six rate jets and a homogeneous value jet for the inverse metric variation. -/
theorem radial_momentum_source_price
    {B dB P dP : Metric3} {D dD : Space3 → Axis → Mat3}
    {p dp : Function3} {a da : Space3 → Axis → ℝ} {C G : ℝ}
    (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hB : ∀ i j, RadialCoefficientJets C (fun x => B x i j))
    (hD : ∀ k i j, RadialCoefficientJets C (fun x => D x k i j))
    (hD₂ : ∀ k i j, RadialRateJets C (fun x => D x k i j))
    (hP : ∀ i j, RadialCoefficientJets C (fun x => P x i j))
    (hp : RadialCoefficientJets C p) (ha : ∀ i, RadialCoefficientJets C (fun x => a x i))
    (ha₂ : ∀ i, RadialRateJets C (fun x => a x i))
    (hdB : ∀ i j, RadialValueJets G (fun x => dB x i j))
    (hdD : ∀ k i j, RadialRateJets G (fun x => dD x k i j))
    (hdP : ∀ i j, RadialRateJets G (fun x => dP x i j))
    (hdp : RadialRateJets G dp) (hda : ∀ i, RadialRateJets G (fun x => da x i))
    (j : Axis) :
    RadialRateJets ((132 * 64 ^ 2) * C ^ 2 * G)
      (fun x => radialMomentumSource (B x) (dB x) (D x) (dD x) (P x) (dP x)
        (p x) (dp x) (a x) (da x) j) := by
  let Q := 64 ^ 2 * C ^ 2 * G
  have hD' (i k l : Axis) := radial_coefficient_div_two_sum (hD k i l) (hD l i k) (hD i k l)
  have hD'₂ (i k l : Axis) := radial_rate_div_two_sum (hD₂ k i l) (hD₂ l i k) (hD₂ i k l)
  have hdD' (i k l : Axis) := radial_rate_div_two_sum (hdD k i l) (hdD l i k) (hdD i k l)
  have hC' : 0 ≤ 3 * C / 2 := by positivity
  have hG' : 0 ≤ 3 * G / 2 := by positivity
  have hMatter (k : Axis) : RadialRateJets (3 * Q)
      (fun x => dB x j k * (p x * a x k) + B x j k * (dp x * a x k + p x * da x k)) := by
    have h₁ := ((hp.mul (ha k) hC hC).mul_value
      (hp.mul_rate (ha₂ k) hC hC) (hdB j k) (by positivity) hG)
    have h₂ := (ha k).mul_rate hdp hC hG
    have h₃ := hp.mul_rate (hda k) hC hG
    have h₂₃ := (hB j k).mul_rate (h₂.add h₃) hC (by positivity)
    have he : (fun x => B x j k * (a x k * dp x + p x * da x k)) =
        fun x => B x j k * (dp x * a x k + p x * da x k) := by
      funext x
      ring
    change RadialRateJets _ (fun x => B x j k * (a x k * dp x + p x * da x k)) at h₂₃
    rw [he] at h₂₃
    have he₁ : (fun x => p x * a x k * dB x j k) = fun x => dB x j k * (p x * a x k) :=
      funext fun x => mul_comm _ _
    rw [he₁] at h₁
    exact (h₁.add h₂₃).mono (by dsimp [Q]; ring_nf; exact le_rfl)
  have hγ₁ (k l : Axis) : RadialRateJets (3 * (64 * (3 * C / 2 * G)))
      (fun x => gammaJet (dB x) (D x) j k l) := by
    unfold gammaJet
    have h (i : Axis) : RadialRateJets (64 * (3 * C / 2 * G))
        (fun x => dB x j i * ((D x k i l + D x l i k - D x i k l) / 2)) := by
      simpa only [mul_comm] using (hD' i k l).mul_value (hD'₂ i k l) (hdB j i) hC' hG
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using
      RadialRateJets.sum Finset.univ (fun i _ => h i)
  have hγ₂ (k l : Axis) : RadialRateJets (3 * (64 * (C * (3 * G / 2))))
      (fun x => gammaJet (B x) (dD x) j k l) := by
    unfold gammaJet
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using
      RadialRateJets.sum Finset.univ (fun i _ => (hB j i).mul_rate (hdD' i k l) hC hG')
  have hGeom (k l : Axis) : RadialRateJets (14 * Q)
      (fun x => (gammaJet (dB x) (D x) j k l + gammaJet (B x) (dD x) j k l) * P x k l +
        gammaJet (B x) (D x) j k l * dP x k l) := by
    have h₁ := (hP k l).mul_rate ((hγ₁ k l).add (hγ₂ k l)) hC (by positivity)
    have h₁eq : (fun x => P x k l * (gammaJet (dB x) (D x) j k l + gammaJet (B x) (dD x) j k l)) =
        (fun x => (gammaJet (dB x) (D x) j k l + gammaJet (B x) (dD x) j k l) * P x k l) :=
      funext fun x => mul_comm _ _
    change RadialRateJets _ (fun x => P x k l * (gammaJet (dB x) (D x) j k l +
      gammaJet (B x) (dD x) j k l)) at h₁
    rw [h₁eq] at h₁
    have h₂ (i : Axis) := ((hB j i).mul (hD' i k l) hC hC').mul_rate (hdP k l) (by positivity) hG
    have h₂sum := RadialRateJets.sum Finset.univ fun i _ => h₂ i
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h₂sum
    simp only [← Finset.sum_mul] at h₂sum
    change RadialRateJets _ (fun x => gammaJet (B x) (D x) j k l * dP x k l) at h₂sum
    apply (h₁.add h₂sum).mono
    dsimp only [Q]
    nlinarith only [mul_nonneg (sq_nonneg C) hG]
  have hMatterSum := (RadialRateJets.sum Finset.univ fun k _ => hMatter k).scale (2⁻¹ : ℝ)
  have hGeomSum := RadialRateJets.sum Finset.univ fun k _ =>
    RadialRateJets.sum Finset.univ fun l _ => hGeom k l
  have h := hMatterSum.sub hGeomSum
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h
  convert h.mono (G := (132 * 64 ^ 2) * C ^ 2 * G) (by
    dsimp [Q]
    norm_num
    nlinarith only [mul_nonneg (sq_nonneg C) hG]) using 1
  funext x
  simp only [radialMomentumSource, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end QG.Scalar.Geometry.Dirichlet
