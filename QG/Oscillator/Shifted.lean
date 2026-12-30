import QG.Oscillator.Displace
import QG.Oscillator.WordBounds

/-! Displaced Hermite polynomials and their uniform half-number estimates. -/

noncomputable section

open scoped BigOperators

namespace QG.Oscillator
open ScalarModel

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}

/-- The canonical action after adding a real shift to a letter. -/
def shiftOp (hbar : ℝ) (z : Variable n → ℝ) (v : Variable n) : Module.End ℂ (CorePoly n) :=
  polyOp hbar v + (z v : ℂ) • 1

/-- The shifted action of an ordered word. -/
def shiftWord (hbar : ℝ) (z : Variable n → ℝ) (l : List (Variable n)) : Module.End ℂ (CorePoly n) :=
  (l.map (shiftOp hbar z)).prod

/-- Weyl averaging of the shifted action of a monomial. -/
def shiftOrder (hbar : ℝ) (z : Variable n → ℝ) (l : List (Variable n)) : Module.End ℂ (CorePoly n) :=
  (l.length.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin l.length),
    shiftWord hbar z (List.ofFn fun i => l[σ i])

/-- The Weyl polynomial with each canonical letter shifted by its real offset. -/
def shiftQuant (hbar : ℝ) (z : Variable n → ℝ) (q : SymbolPoly n) : Module.End ℂ (CorePoly n) :=
  (q.map fun m => (m.1 : ℂ) • shiftOrder hbar z m.2).sum

private def displacedRealize (hh : 0 < hbar) (x y : Coord n) : CorePoly n →ₗ[ℂ] SchwartzMap (Coord n) ℂ where
  toFun p := schwartzDisp hbar x y (schwartzRealize hh p)
  map_add' p r := by
    change schwartzDisp hbar x y (schwartzRealize hh (p + r)) = _
    rw [← schwartzDisp_add]
    apply congrArg (schwartzDisp hbar x y)
    ext t
    simp only [schwartzRealize_apply, add_apply, map_add, Pi.add_apply]
  map_smul' a p := by
    change schwartzDisp hbar x y (schwartzRealize hh (a • p)) = _
    rw [← schwartzDisp_smul]
    apply congrArg (schwartzDisp hbar x y)
    ext t
    simp only [schwartzRealize_apply, smul_apply, map_smul, Pi.smul_apply, RingHom.id_apply]

private theorem schwartzCanonical_displacedRealize (hh : 0 < hbar) (x y : Coord n) (v : Variable n)
    (p : CorePoly n) :
    schwartzCanonical hbar v (displacedRealize hh x y p) =
      displacedRealize hh x y (shiftOp hbar (offset x y) v p) := by
  simp only [shiftOp, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    map_add, map_smul]
  change schwartzCanonical hbar v (schwartzDisp hbar x y (schwartzRealize hh p)) = _
  rw [schwartzCanonical_disp hh, ← schwartz_polyOp hh, schwartzDisp_add, schwartzDisp_smul]
  rfl

private theorem foldr_displacedRealize (hh : 0 < hbar) (x y : Coord n) (l : List (Variable n))
    (p : CorePoly n) :
    l.foldr (schwartzCanonical hbar) (displacedRealize hh x y p) =
      displacedRealize hh x y (shiftWord hbar (offset x y) l p) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.foldr_cons, ih, schwartzCanonical_displacedRealize hh]
    rfl

private theorem schwartzOrder_displacedRealize (hh : 0 < hbar) (x y : Coord n)
    (l : List (Variable n)) (p : CorePoly n) :
    schwartzOrder hbar l (displacedRealize hh x y p) =
      displacedRealize hh x y (shiftOrder hbar (offset x y) l p) := by
  change (l.length.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin l.length),
    (List.ofFn fun i => l[σ i]).foldr (schwartzCanonical hbar) (displacedRealize hh x y p) = _
  simp only [foldr_displacedRealize hh, shiftOrder, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]

/-- The action of the Weyl polynomial on a displaced Hermite vector. -/
theorem schwartzQuantize_disp (hh : 0 < hbar) (q : SymbolPoly n) (x y : Coord n) (p : CorePoly n) :
    schwartzQuantize hbar q (schwartzDisp hbar x y (schwartzRealize hh p)) =
      schwartzDisp hbar x y (schwartzRealize hh (shiftQuant hbar (offset x y) q p)) := by
  change schwartzQuantize hbar q (displacedRealize hh x y p) =
    displacedRealize hh x y (shiftQuant hbar (offset x y) q p)
  induction q with
  | nil => simp only [schwartzQuantize, shiftQuant, List.map_nil, List.sum_nil, LinearMap.zero_apply, map_zero]
  | cons m q ih =>
    change (m.1 : ℂ) • schwartzOrder hbar m.2 (displacedRealize hh x y p) +
      schwartzQuantize hbar q (displacedRealize hh x y p) =
        displacedRealize hh x y (((m.1 : ℂ) • shiftOrder hbar (offset x y) m.2 + shiftQuant hbar (offset x y) q) p)
    simp only [schwartzOrder_displacedRealize hh, ih, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]

variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

private theorem shiftOp_bound (R : ℝ) (hR : 0 ≤ R) (z : Variable n → ℝ) (hz : ∀ v, |z v| ≤ R)
    (k : ℕ) (v : Variable n) (p : CorePoly n) :
    ‖core hh U (weight hh U (halfWeight k) (shiftOp hbar z v p))‖ ≤
      (2 * scale hbar * 2^k + R) * ‖core hh U (weight hh U (halfWeight (k + 1)) p)‖ := by
  have hN := halfWeight_mono_norm hh U (Nat.le_succ k) p
  have hletter := polyOp_bound hh U k v p
  simp only [shiftOp, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, add_mul]
  exact add_le_add hletter (mul_le_mul (hz v) hN (norm_nonneg _) hR)

private theorem shiftWord_bound (R : ℝ) (hR : 0 ≤ R) (m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Variable n → ℝ), (∀ v, |z v| ≤ R) →
      ∀ l : List (Variable n), l.length = m → ∀ p : CorePoly n,
      ‖core hh U (weight hh U (halfWeight k) (shiftWord hbar z l p))‖ ≤
        C * ‖core hh U (weight hh U (halfWeight (k + m)) p)‖ := by
  induction m generalizing k with
  | zero =>
    refine ⟨1, zero_le_one, fun z _ l hl p => ?_⟩
    simp only [List.length_eq_zero_iff.mp hl, shiftWord, List.map_nil, List.prod_nil,
      Module.End.one_apply, Nat.add_zero, one_mul, le_refl]
  | succ m ih =>
    obtain ⟨C, hC, hbound⟩ := ih (k + 1)
    have hfactor : 0 ≤ 2 * scale hbar * 2 ^ k + R := by
      have hscale := (scale_pos hh).le
      positivity
    refine ⟨(2 * scale hbar * 2 ^ k + R) * C, mul_nonneg hfactor hC, fun z hz l hl p => ?_⟩
    cases l with
    | nil => simp at hl
    | cons v l =>
      have hl' : l.length = m := Nat.succ.inj hl
      change ‖core hh U (weight hh U (halfWeight k) (shiftOp hbar z v (shiftWord hbar z l p)))‖ ≤ _
      refine (shiftOp_bound hh U R hR z hz k v _).trans ?_
      rw [show k + (m + 1) = k + 1 + m by omega]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hbound z hz l hl' p) hfactor

private theorem shiftOrder_bound (R : ℝ) (hR : 0 ≤ R) (l : List (Variable n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Variable n → ℝ), (∀ v, |z v| ≤ R) → ∀ p : CorePoly n,
      ‖core hh U (shiftOrder hbar z l p)‖ ≤ C * ‖core hh U (weight hh U (halfWeight l.length) p)‖ := by
  obtain ⟨C, hC, hbound⟩ := shiftWord_bound hh U R hR l.length 0
  let a : ℂ := (l.length.factorial : ℂ)⁻¹
  let P := Equiv.Perm (Fin l.length)
  refine ⟨‖a‖ * (Fintype.card P : ℝ) * C, by positivity, fun z hz p => ?_⟩
  have hmono (σ : P) := hbound z hz (List.ofFn fun i => l[σ i]) List.length_ofFn p
  have hzero : halfWeight (n := n) 0 = fun _ => 1 := by funext m; simp [halfWeight]
  simp only [hzero, weight_one, Module.End.one_apply, Nat.zero_add] at hmono
  simp only [shiftOrder, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, norm_smul]
  change ‖a‖ * ‖∑ σ : P, core hh U (shiftWord hbar z (List.ofFn fun i => l[σ i]) p)‖ ≤ _
  refine mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)|>.trans ?_
  calc
    _ ≤ ‖a‖ * ∑ _σ : P, C * ‖core hh U (weight hh U (halfWeight l.length) p)‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hmono σ) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- A degree bound controls all shifted polynomials uniformly on a bounded set of offsets. -/
theorem shiftQuant_bound (q : SymbolPoly n) (d : ℕ) (hq : ∀ a ∈ q, a.2.length ≤ d)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Variable n → ℝ), (∀ v, |z v| ≤ R) → ∀ p : CorePoly n,
      ‖core hh U (shiftQuant hbar z q p)‖ ≤ C * ‖core hh U (weight hh U (halfWeight d) p)‖ := by
  induction q with
  | nil =>
    refine ⟨0, le_rfl, fun z _ p => ?_⟩
    simp [shiftQuant]
  | cons a q ih =>
    obtain ⟨C, hC, hbound⟩ := ih (fun b hb => hq b (List.mem_cons_of_mem _ hb))
    obtain ⟨D, hD, ha⟩ := shiftOrder_bound hh U R hR a.2
    refine ⟨‖(a.1 : ℂ)‖ * D + C, by positivity, fun z hz p => ?_⟩
    change ‖core hh U (((a.1 : ℂ) • shiftOrder hbar z a.2 + shiftQuant hbar z q) p)‖ ≤ _
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, add_mul, mul_assoc]
    apply add_le_add _ (hbound z hz p)
    have hmono := halfWeight_mono_norm hh U (hq a (List.mem_cons_self)) p
    exact mul_le_mul_of_nonneg_left ((ha z hz p).trans (mul_le_mul_of_nonneg_left hmono hD)) (norm_nonneg _)

end QG.Oscillator
