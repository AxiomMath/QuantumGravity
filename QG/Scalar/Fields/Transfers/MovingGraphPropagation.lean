import QG.Scalar.Fields.Operators.StrongUnitaryComparison
import QG.Boson.Propagation.Duality
import QG.Boson.Removal.Transfer

/-! The graph price of a time-dependent unitary is controlled by the
commutator with its bounded inverse graph weight. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson

variable {H : Hilbert}

/-- The reverse column satisfies the inverse graph price on every signed
interval. This estimate is independent of the size of the bounded
generator, which may increase with the compression. -/
theorem moving_inverse_weight_bound (G : Op H) {U : ℝ → Unitary H H} {B : ℝ → Op H}
    (hU : ∀ s v, HasDerivAt (fun a => U a v) (B s (U s v)) s)
    (r t : ℝ) (hr : ∀ v, U r v = v) {M : ℝ}
    (hC : ∀ s ∈ uIcc r t, ∀ v, ‖G (B s v) - B s (G v)‖ ≤ M * ‖G v‖) (v : H.E) :
    ‖G ((U t).symm v)‖ ≤ Real.exp (M * |t-r|) * ‖G v‖ := by
  let d := r-t
  let τ (s : ℝ) := t + d*s
  let w := (U t).symm v
  let p (s : ℝ) := (U (τ s)).symm (G (U (τ s) w))
  let z (s : ℝ) := d • (U (τ s)).symm (G (B (τ s) (U (τ s) w)) - B (τ s) (G (U (τ s) w)))
  have hτ (s : ℝ) : HasDerivAt τ d s := by
    simpa only [τ, id_eq, mul_one] using ((hasDerivAt_id s).const_mul d).const_add t
  have hp (s : ℝ) : HasDerivAt p (z s) s := by
    let q (a : ℝ) := (U a).symm (G (U a w))
    have hq (u : ℝ) : HasDerivAt q
        ((U u).symm (G (B u (U u w)) - B u (G (U u w)))) u := by
      apply inverse_unitary_column_deriv (fun a => (hU u a).continuousAt)
      · simpa only [LinearIsometryEquiv.apply_symm_apply] using
          hU u ((U u).symm (G (U u w)))
      · exact (G.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u (hU u w)
    exact (hq (τ s)).scomp s (hτ s)
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : τ s ∈ uIcc r t := by
    have he : τ s = (1-s)*t + s*r := by dsimp [τ, d]; ring
    rw [he]
    have hs' : 0 ≤ 1-s := sub_nonneg.mpr hs.2
    constructor
    · calc
        min r t = (1-s)*min r t + s*min r t := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_right r t) hs')
          (mul_le_mul_of_nonneg_left (min_le_left r t) hs.1)
    · calc
        _ ≤ (1-s)*max r t + s*max r t := add_le_add
          (mul_le_mul_of_nonneg_left (le_max_right r t) hs')
          (mul_le_mul_of_nonneg_left (le_max_left r t) hs.1)
        _ = max r t := by ring
  have hNorm (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : ‖z s‖ ≤ (|d| * M) * ‖p s‖ := by
    dsimp only [z, p]
    rw [norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC (τ s) (hmem s (Ico_subset_Icc_self hs)) _) (abs_nonneg _)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (a := (0 : ℝ)) (b := 1) (K := |d| * M)
    (δ := ‖p 0‖) (ε := 0) (f := p) (f' := z)
    (fun s _ => (hp s).continuousAt.continuousWithinAt)
    (fun s _ => (hp s).hasDerivWithinAt) le_rfl
    (fun s hs => by simpa only [add_zero] using hNorm s hs) 1 (by norm_num)
  have hτ₀ : τ 0 = t := by simp [τ]
  have hτ₁ : τ 1 = r := by dsimp [τ, d]; ring
  have hn : ‖p 0‖ = ‖G v‖ := by simp [p, hτ₀, w]
  have hn' : ‖p 1‖ = ‖G ((U t).symm v)‖ := by simp [p, hτ₁, hr, w]
  simpa only [hn, hn', gronwallBound_ε0, sub_zero, mul_one, d, abs_sub_comm r t, mul_comm] using hg

/-- A bounded skew evolution preserves the range of a self-adjoint weight
with dense range. If the weight is an inverse spectral power, the range
witness is its actual maximal graph value after evolution. -/
theorem moving_graph_propagation (G : Op H) (hG : IsSelfAdjoint G) (hDense : DenseRange G)
    {U : ℝ → Unitary H H} {B : ℝ → Op H}
    (hU : ∀ s v, HasDerivAt (fun a => U a v) (B s (U s v)) s)
    (r t : ℝ) (hr : ∀ v, U r v = v) {M : ℝ}
    (hC : ∀ s ∈ uIcc r t, ∀ v, ‖G (B s v) - B s (G v)‖ ≤ M * ‖G v‖) (v : H.E) :
    ∃ w, U t (G v) = G w ∧ ‖w‖ ≤ Real.exp (M * |t-r|) * ‖v‖ := by
  apply exists_of_inner_le G hG hDense (by positivity)
  intro y
  have he := (U t).inner_map_map ((U t).symm y) (G v)
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  have hs : ⟪G ((U t).symm y), v⟫_ℂ = ⟪(U t).symm y, G v⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hG) ((U t).symm y) v
  rw [he, ← hs]
  calc
    _ ≤ ‖G ((U t).symm y)‖ * ‖v‖ := norm_inner_le_norm _ _
    _ ≤ (Real.exp (M * |t-r|) * ‖G y‖) * ‖v‖ := mul_le_mul_of_nonneg_right
      (moving_inverse_weight_bound G hU r t hr hC y) (norm_nonneg _)
    _ = _ := by ring

private theorem moving_graph_commutator_bound {G B C : Op H}
    (hG : IsSelfAdjoint G) (hB : B.adjoint = -B)
    (hC : B * G - G * B = G * C) (v : H.E) :
    ‖G (B v) - B (G v)‖ ≤ ‖C‖ * ‖G v‖ := by
  have hd : B * G - G * B = C.adjoint * G := by
    have he := congrArg star hC
    change star (B * G - G * B) = star (G * C) at he
    rw [star_sub, star_mul, star_mul, star_mul, hG.star_eq,
      show star B = -B from hB, mul_neg, neg_mul, neg_sub_neg] at he
    exact he
  have hm := DFunLike.congr_fun hd v
  change B (G v) - G (B v) = C.adjoint (G v) at hm
  rw [norm_sub_rev, hm]
  exact C.adjoint.le_opNorm _ |>.trans_eq (by change ‖star C‖ * ‖G v‖ = _; rw [norm_star])

/-- Compress the time-dependent generator using a bounded projection and
the first inverse graph factor. The commutator of the compressed operator
with the higher graph weight has the same bound as the original bounded
commutator, uniformly over the projection. -/
theorem moving_sandwiched_graph_propagation {E : Spectrum H} (hE : E.nonnegative)
    (m : ℕ) {P F : Op H} (hP : ‖P‖ ≤ 1) (hF : Removal.graphInverse E 1 * F = P)
    (hPG : Commute P (Removal.graphInverse E m)) (hFG : Commute F (Removal.graphInverse E m))
    {T Q : ℝ → Op H} {U : ℝ → Unitary H H} (r t : ℝ) (hr : ∀ v, U r v = v)
    (hU : ∀ s v, HasDerivAt (fun a => U a v) ((P * T s * F) (U s v)) s)
    (hSkew : ∀ s ∈ uIcc r t, (P * T s * F).adjoint = -(P * T s * F))
    (hQ : ∀ s ∈ uIcc r t, T s * Removal.graphInverse E m - Removal.graphInverse E m * T s =
      Removal.graphInverse E m * (Q s * Removal.graphInverse E 1))
    {M : ℝ} (hM : ∀ s ∈ uIcc r t, ‖Q s‖ ≤ M)
    {v z : H.E} (hz : Graph (E.power m) v z) :
    ∃ w, Graph (E.power m) (U t v) w ∧ ‖w‖ ≤ Real.exp (M * |t-r|) * ‖z‖ := by
  let G := Removal.graphInverse E m
  have hG := Removal.graphInverse_self hE m
  have hComm (s : ℝ) (hs : s ∈ uIcc r t) :
      P * T s * F * G - G * (P * T s * F) = G * (P * Q s * P) := by
    have hQ' := hQ s hs
    change T s * G - G * T s = G * (Q s * Removal.graphInverse E 1) at hQ'
    have hPG' : P * G = G * P := hPG.eq
    have hFG' : F * G = G * F := hFG.eq
    calc
      _ = P * (T s * G - G * T s) * F := by
        rw [mul_sub, sub_mul]
        congr 1
        · simpa only [mul_assoc] using congrArg (fun a => P * (T s * a)) hFG'
        · simpa only [mul_assoc] using congrArg (fun a => a * (T s * F)) hPG'.symm
      _ = G * (P * Q s * P) := by rw [hQ', ← mul_assoc P G, hPG']; simp only [mul_assoc, hF]
  have hC (s : ℝ) (hs : s ∈ uIcc r t) (v : H.E) :
      ‖G ((P * T s * F) v) - (P * T s * F) (G v)‖ ≤ M * ‖G v‖ := by
    refine (moving_graph_commutator_bound hG (hSkew s hs) (hComm s hs) v).trans ?_
    apply mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hb : ‖P * Q s‖ ≤ ‖Q s‖ := (norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hP)
    exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hP)).trans
      (hb.trans (hM s hs))
  obtain ⟨w, hw, hnorm⟩ := moving_graph_propagation G hG (Removal.graphInverse_dense hE m)
    hU r t hr hC z
  have hv := (Removal.graphInverse_iff hE m v z).mp hz
  refine ⟨w, (Removal.graphInverse_iff hE m _ _).mpr ?_, hnorm⟩
  rwa [hv]

end QG.Scalar.Fields
