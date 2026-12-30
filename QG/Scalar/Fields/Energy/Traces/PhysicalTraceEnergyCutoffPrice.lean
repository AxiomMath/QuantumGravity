import QG.Scalar.Fields.Energy.Traces.PhysicalTraceEnergyCutoffLegs
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Prices for the two physical cutoff terms in the native energy norm. -/

noncomputable section

open ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Fields

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

private theorem nativeCutoff_linearJet_le {E H : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : E →L[ℝ] H) (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n A x‖ ≤ if n = 0 then ‖A‖ * ‖x‖ else if n = 1 then ‖A‖ else 0 := by
  rcases n with _ | _ | n
  · simpa using A.le_opNorm x
  · simp [A.fderiv]
  · have h : fderiv ℝ (⇑A) = (fun _ => A) := funext fun y => A.fderiv
    rw [← norm_iteratedFDeriv_fderiv, h, iteratedFDeriv_succ_const]
    simp

/-- The two cutoff terms use the `b` amplitude price and the `b²`
energy-direction price in different slots. Every derivative through order two
is bounded by the displayed finite product-rule sum in the native chart. -/
theorem signedFreeNativeCutoffTerms_iteratedFDeriv_le {b : ℝ} (hb : 0 ≤ b) (χ : ℝ → ℝ)
    (F : SignedFreeNativeEnergy b → ℝ)
    (Pplus : SignedFreeNativeEnergy b →L[ℝ] SignedFreeNativeEnergy b)
    (hχ : ContDiff ℝ 4 χ) (hF : ContDiff ℝ 3 F) (z : SignedFreeNativeEnergy b)
    {n : ℕ} (hn : n ≤ 2) :
    let v := Pplus z
    let a (e : ℝ) := χ e ^ 2 / 2
    let e (y : SignedFreeNativeEnergy b) := ‖y‖ ^ 2
    let d (k : ℕ) := ‖iteratedFDeriv ℝ k F v‖
    let c₁ (k : ℕ) := ‖iteratedFDeriv ℝ k (deriv a ∘ e) v‖
    let c₂ (k : ℕ) := ‖iteratedFDeriv ℝ k (iteratedDeriv 2 a ∘ e) v‖
    let m (k : ℕ) := if k = 0 then ‖v‖ else if k = 1 then 1 else 0
    let p (k : ℕ) := b^2 * ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * m i * m (k-i)
    let q (k : ℕ) := b^2 * ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * d (i+1) * m (k-i)
    ‖iteratedFDeriv ℝ n (signedFreeNativeCutoffTerms hb χ F Pplus) z‖ ≤
      ((∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * c₂ i *
        (∑ a ∈ Finset.range (n-i+1), ((n-i).choose a : ℝ) * d a * p (n-i-a))) +
       ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * c₁ i * q (n-i)) * ‖Pplus‖^n := by
  intro v a e d c₁ c₂ m p q
  let E := SignedFreeNativeEnergy b
  let A := signedFreeNativeOmegaAmplitude hb
  let B := signedFreeNativeOmegaEnergy b
  let G (y : E) := ‖A y‖^2
  let K (y : E) := fderiv ℝ F y (B y)
  let f₁ := deriv a ∘ e
  let f₂ := iteratedDeriv 2 a ∘ e
  let R (y : E) := f₂ y * (F y * G y) + f₁ y * K y
  have hR : signedFreeNativeCutoffTerms hb χ F Pplus = R ∘ Pplus := by
    funext y
    let u := Pplus y
    have h₁ : deriv a (e u) = χ (e u) * deriv χ (e u) := by
      have hd := ((hχ.differentiable (by decide) (e u)).hasDerivAt.pow 2).div_const 2
      simpa [a] using hd.deriv.trans (by ring)
    have h₂ : iteratedDeriv 2 a (e u) = (deriv χ (e u))^2 + χ (e u) * iteratedDeriv 2 χ (e u) := by
      have h' (r : ℝ) : deriv a r = χ r * deriv χ r := by
        have hd := ((hχ.differentiable (by decide) r).hasDerivAt.pow 2).div_const 2
        simpa [a] using hd.deriv.trans (by ring)
      rw [show iteratedDeriv 2 a = deriv (deriv a) by
        rw [iteratedDeriv_succ, iteratedDeriv_one], funext h']
      have hd := (hχ.differentiable (by decide) (e u)).hasDerivAt.mul
        (((ContDiff.deriv' (n := 3) hχ).differentiable (by decide) (e u)).hasDerivAt)
      change deriv (χ * deriv χ) (e u) = _
      rw [hd.deriv, show iteratedDeriv 2 χ = deriv (deriv χ) by
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
      ring
    change _ = f₂ u * (F u * G u) + f₁ u * K u
    unfold signedFreeNativeCutoffTerms
    dsimp only [f₁, f₂, Function.comp_apply, G, K, A, B]
    rw [h₁, h₂]
    ring
  have he : ContDiff ℝ 2 e := contDiff_id.norm_sq ℝ
  have ha : ContDiff ℝ 4 a := (hχ.pow 2).div_const 2
  have hda : ContDiff ℝ 3 (deriv a) := ContDiff.deriv' ha
  have h₁ : ContDiff ℝ 2 f₁ := (hda.of_le (by decide)).comp he
  have h₂ : ContDiff ℝ 2 f₂ := by
    change ContDiff ℝ 2 (iteratedDeriv 2 a ∘ e)
    rw [show iteratedDeriv 2 a = deriv (deriv a) by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact (ContDiff.deriv' (n := 2) hda).comp he
  have hF₂ : ContDiff ℝ 2 F := hF.of_le (by decide)
  have hD : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by decide)
  have hG : ContDiff ℝ 2 G := A.contDiff.norm_sq ℝ
  have hK : ContDiff ℝ 2 K := hD.clm_apply B.contDiff
  have hL : ContDiff ℝ 2 (fun y => f₂ y * (F y * G y)) := h₂.mul (hF₂.mul hG)
  have hM : ContDiff ℝ 2 (fun y => f₁ y * K y) := h₁.mul hK
  have hA (k : ℕ) : ‖iteratedFDeriv ℝ k A v‖ ≤ b * m k := by
    refine (nativeCutoff_linearJet_le A v k).trans ?_
    rcases k with _ | _ | k
    · exact mul_le_mul_of_nonneg_right (signedFreeNativeOmegaAmplitude_norm hb) (norm_nonneg _)
    · simpa [m, A] using signedFreeNativeOmegaAmplitude_norm hb
    · simp [m]
  have hB (k : ℕ) : ‖iteratedFDeriv ℝ k B v‖ ≤ b^2 * m k := by
    refine (nativeCutoff_linearJet_le B v k).trans ?_
    rcases k with _ | _ | k
    · exact mul_le_mul_of_nonneg_right (signedFreeNativeOmegaEnergy_norm b) (norm_nonneg _)
    · simpa [m, B] using signedFreeNativeOmegaEnergy_norm b
    · simp [m]
  have hm (k : ℕ) : 0 ≤ m k := by dsimp only [m]; split_ifs <;> positivity
  have hPG (k : ℕ) (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k G v‖ ≤ p k := by
    have he : G = fun y => (innerSL ℝ) (A y) (A y) := by
      funext y
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    rw [he]
    refine ((innerSL ℝ).norm_iteratedFDeriv_le_of_bilinear_of_le_one (A.contDiff (n := 2))
      A.contDiff v (n := k) (by exact_mod_cast hk) (norm_innerSL_le ℝ)).trans ?_
    unfold p
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      _ ≤ (k.choose i : ℝ) * (b * m i) * (b * m (k-i)) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hA _) (hA _) (norm_nonneg _)
          (mul_nonneg hb (hm _))) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hQK (k : ℕ) (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k K v‖ ≤ q k := by
    refine (norm_iteratedFDeriv_clm_apply hD B.contDiff v (n := k) (by exact_mod_cast hk)).trans ?_
    unfold q
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_iteratedFDeriv_fderiv]
    calc
      _ ≤ (k.choose i : ℝ) * d (i+1) * (b^2 * m (k-i)) :=
        mul_le_mul_of_nonneg_left (hB _) (by positivity)
      _ = _ := by ring
  have hLeft := norm_iteratedFDeriv_mul_le h₂ (hF₂.mul hG) v (n := n) (by exact_mod_cast hn)
  have hRight := norm_iteratedFDeriv_mul_le h₁ hK v (n := n) (by exact_mod_cast hn)
  rw [hR, Pplus.iteratedFDeriv_comp_right (hL.add hM) z (by exact_mod_cast hn)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hAdd := iteratedFDeriv_add_apply
    ((hL.of_le (show (n : WithTop ℕ∞) ≤ 2 by exact_mod_cast hn)).contDiffAt (x := v))
    ((hM.of_le (show (n : WithTop ℕ∞) ≤ 2 by exact_mod_cast hn)).contDiffAt (x := v))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change ‖iteratedFDeriv ℝ n
    ((fun y => f₂ y * (F y * G y)) + (fun y => f₁ y * K y)) v‖ * _ ≤ _
  rw [hAdd]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (norm_add_le _ _).trans (add_le_add (hLeft.trans ?_) (hRight.trans ?_))
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hni : n-i ≤ 2 := (Nat.sub_le _ _).trans hn
    refine (norm_iteratedFDeriv_mul_le hF₂ hG v (n := n-i) (by exact_mod_cast hni)).trans ?_
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (hPG (n-i-j) ((Nat.sub_le _ _).trans hni)) (by positivity)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (hQK (n-i) ((Nat.sub_le _ _).trans hn)) (by positivity)

end QG.Scalar.Fields
