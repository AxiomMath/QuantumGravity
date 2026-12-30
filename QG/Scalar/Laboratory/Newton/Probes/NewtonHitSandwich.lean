import QG.Scalar.Laboratory.Newton.Probes.NewtonHitWick

/-! The upward contact and its full adjoint use the same three modes.
The middle factor need only have a polynomial representative on the
square one count above the requested commutator. -/

noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private hit_square_inner from QG.Scalar.Laboratory.Newton.Probes.NewtonHitWeak

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable {n : ℕ} {ħ : ℝ} {f g : Amp} {V W : Set Space3}
    {M : Submodule ℂ (Op completedHilbert)}

private def hit_pairing (ħ : ℝ) (hf : Amplitude f) (hg : Amplitude g)
    (n : ℕ) (D : Op completedHilbert) (x y : completedHilbert.E) (b : Space3) :=
  ⟪newtonHitLower n (newtonHitTranslate_valid b hf) x,
    newtonHitSpatial ħ b D (newtonHitLower n (newtonHitTranslate_valid b hg) y)⟫_ℂ

private theorem hit_lower_range (r : ℕ) (hf : Amplitude f) :
    newtonHitQ r * newtonHitLower r hf = newtonHitLower r hf := by
  rw [← newtonHitLower_right (Nat.le_succ r) hf,← mul_assoc,
    newtonHitLower_left (Nat.lt_succ_self r)]

private theorem hit_sandwich_inner (hh : ħ ≠ 0) {r m : ℕ} (hm : r ≤ m)
    (hf : Amplitude f) (hg : Amplitude g) {B D : Op completedHilbert}
    (hB : newtonHitQ r * B * newtonHitQ r = newtonHitQ r * D * newtonHitQ r)
    (x y : completedHilbert.E) (b : Space3) :
    let Q := newtonHitQ r
    let T := (newtonHitLower m hf).adjoint * B * newtonHitLower m hg
    ⟪Q x,newtonHitSpatial ħ b T (Q y)⟫_ℂ = hit_pairing ħ hf hg r D (Q x) (Q y) b := by
  intro Q T
  let Φ := newtonHitSpatial ħ b
  let L := newtonHitLower r (newtonHitTranslate_valid b hf)
  let R := newtonHitLower r (newtonHitTranslate_valid b hg)
  have hLower {a : Amp} (ha : Amplitude a) (v : completedHilbert.E) :
      Φ (newtonHitLower m ha) (Q v) = newtonHitLower r (newtonHitTranslate_valid b ha) (Q v) := by
    have he := newtonHitSpatial_lower hh b m ha
    change Φ _ = _ at he
    rw [he]
    exact DFunLike.congr_fun ((newtonHitLower_right hm _).trans
      (newtonHitLower_right (le_refl r) _).symm) v
  have hEq : Q * Φ B * Q = Q * Φ D * Q := by
    have hΦ : Φ (newtonHitQ r) = Q := (newtonHitSpatial_action hh b univ).count r
    simpa only [map_mul,hΦ] using congrArg Φ hB
  have hl : Q (L (Q x)) = L (Q x) := DFunLike.congr_fun (hit_lower_range r _) (Q x)
  have hr : Q (R (Q y)) = R (Q y) := DFunLike.congr_fun (hit_lower_range r _) (Q y)
  have hPair := congrArg (fun Z : Op completedHilbert => ⟪L (Q x),Z (R (Q y))⟫_ℂ) hEq
  rw [hit_square_inner,hit_square_inner,hl,hr] at hPair
  change ⟪Q x,Φ ((newtonHitLower m hf).adjoint * B * newtonHitLower m hg) (Q y)⟫_ℂ = _
  rw [map_mul,map_mul,← ContinuousLinearMap.star_eq_adjoint,map_star,
    ContinuousLinearMap.star_eq_adjoint]
  change ⟪Q x,(Φ (newtonHitLower m hf)).adjoint
    (Φ B (Φ (newtonHitLower m hg) (Q y)))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right,hLower,hLower]
  exact hPair

private theorem hit_sandwich_up (hh : ħ ≠ 0)
    (region : (W ⊆ V ∧ M = newtonHitSpace V n) ∨ (Disjoint W V ∧ M = ⊥))
    (hf : Amplitude f) (hg : Amplitude g)
    (hfW : ∀ᵐ k ∂volume, k ∉ W → f k = 0) (hgW : ∀ᵐ k ∂volume, k ∉ W → g k = 0)
    {K J : ℝ} (hfK : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ K)
    (hgJ : ∀ i, ∀ᵐ k ∂volume, ‖g k i‖ ≤ J)
    (D T : Op completedHilbert)
    {B : ℕ → Op completedHilbert} (hb : B ∈ newtonHitBounded W)
    (hB : ∀ᶠ m in atTop, let Q := newtonHitQ (n+1)
      Q * B m * Q = Q * D * Q)
    (hT : ∀ x y : completedHilbert.E, newtonHitQ (n+1) x = x → newtonHitQ (n+1) y = y →
      let J := hit_pairing ħ hf hg (n+1) D x y
      Integrable J ∧ ⟪x,T y⟫_ℂ = ∫ b, J b) :
    NewtonHitContact V n M T := by
  have ha := (newtonHitBounded W).mul_mem (newtonHitBounded_raise hf hfW ⟨K,hfK⟩) hb
  apply newton_hit_wick hh region ha hg hgW hgJ T
  filter_upwards [hB,eventually_ge_atTop (n+1)] with m h hm x y P F
  have he (b : Space3) :
      ⟪P x,F b (P y)⟫_ℂ = hit_pairing ħ hf hg (n+1) D (P x) (P y) b :=
    hit_sandwich_inner hh hm hf hg h x y b
  simp_rw [he]
  have hi := (newtonHitQ_mul (le_refl (n+1))).1
  exact hT _ _ (DFunLike.congr_fun hi x) (DFunLike.congr_fun hi y)

/-- One interpolation of the physical middle and the weak cube
pairing on the enlarged square give both signed contractions. -/
theorem newton_hit_sandwich (hh : ħ ≠ 0)
    (region : (W ⊆ V ∧ M = newtonHitSpace V n) ∨ (Disjoint W V ∧ M = ⊥))
    (hf : Amplitude f) (hg : Amplitude g)
    (hfW : ∀ᵐ k ∂volume, k ∉ W → f k = 0) (hgW : ∀ᵐ k ∂volume, k ∉ W → g k = 0)
    {K J : ℝ} (hfK : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ K)
    (hgJ : ∀ i, ∀ᵐ k ∂volume, ‖g k i‖ ≤ J)
    (D T : Op completedHilbert)
    {B : ℕ → Op completedHilbert} (hb : B ∈ newtonHitBounded W)
    (hB : ∀ᶠ m in atTop, B m * newtonHitQ (n+1) = D * newtonHitQ (n+1))
    (hT : ∀ x y : completedHilbert.E, newtonHitQ (n+1) x = x → newtonHitQ (n+1) y = y →
      let J := fun b => ⟪newtonHitLower (n+1) (newtonHitTranslate_valid b hf) x,
        newtonHitSpatial ħ b D (newtonHitLower (n+1) (newtonHitTranslate_valid b hg) y)⟫_ℂ
      Integrable J ∧ ⟪x,T y⟫_ℂ = ∫ b, J b) :
    NewtonHitContact V n M T ∧ NewtonHitContact V n M T.adjoint := by
  let P := newtonHitQ (n+1)
  have h : ∀ᶠ m in atTop, P * B m * P = P * D * P := by
    filter_upwards [hB] with m hm
    rw [mul_assoc,hm,mul_assoc]
  refine ⟨hit_sandwich_up hh region hf hg hfW hgW hfK hgJ D T hb h hT,
    hit_sandwich_up hh region hg hf hgW hfW hgJ hfK D.adjoint T.adjoint
      (newtonHitBounded_adjoint hb) ?_ ?_⟩
  · filter_upwards [h] with m hm
    simpa only [star_mul,ContinuousLinearMap.star_eq_adjoint,P,newtonHitQ_adj,mul_assoc]
      using congrArg star hm
  · intro x y hx hy J'
    have he : J' = fun b => conj (hit_pairing ħ hf hg (n+1) D y x b) := by
      funext b
      dsimp only [J',hit_pairing]
      rw [← ContinuousLinearMap.star_eq_adjoint,map_star,
        ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,inner_conj_symm]
    rw [he]
    have ht : Integrable (hit_pairing ħ hf hg (n+1) D y x) ∧
        ⟪y,T x⟫_ℂ = ∫ b, hit_pairing ħ hf hg (n+1) D y x b := hT y x hy hx
    refine ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp ht.1,?_⟩
    rw [ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm,ht.2,integral_conj]

end QG.Scalar.Laboratory
