import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCubicTermBound

/-! The whole phase-expanded word has a uniform finite-section bound. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Oscillator
open scoped ENNReal

namespace QG.Scalar.Laboratory

open private coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private ordinarySlots from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePositionRemoval

variable {n r : ℕ}

private theorem ofReal_map_sum {α : Type*} (xs : List α) (f : α → ℝ)
    (h : ∀ x ∈ xs, 0 ≤ f x) :
    ENNReal.ofReal ((xs.map f).sum) = (xs.map (fun x => ENNReal.ofReal (f x))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hX := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, 0 ≤ f y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hs : 0 ≤ (xs.map f).sum := by
      apply List.sum_nonneg
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact hxs z hz
    simp only [List.map_cons, List.sum_cons, ENNReal.ofReal_add hX hs, ih hxs]

private theorem sum_map_get {α M : Type*} [AddCommMonoid M] (xs : List α) (g : α → M) :
    (xs.map g).sum = ∑ i : Fin xs.length, g (xs.get i) := by
  conv_lhs => rw [← xs.ofFn_get, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem list_sq_bound {α E : Type*} [SeminormedAddCommGroup E]
    (xs : List α) (f : α → E) :
    ‖(xs.map f).sum‖^2 ≤ (xs.length : ℝ) * (xs.map (fun t => ‖f t‖^2)).sum := by
  rw [sum_map_get xs f, sum_map_get xs (fun t => ‖f t‖^2)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin xs.length => (1 : ℝ)) (fun i => ‖f (xs.get i)‖)

private theorem list_phase_norm_bound (B : CoordinateCubic n) (t : ℝ)
    (Ts : List (OneDateCubicTerm r)) (a : Fin r → Fin n) (f : SchwartzMap (Coord n) ℂ) :
    ENNReal.ofReal (‖coordL2 (cubicPhaseSchwartz B t
      ((Ts.map (fun T => (T.relabel a).apply B t f)).sum))‖^2) ≤
        (Ts.length : ℝ≥0∞) *
        (Ts.map (fun T => ENNReal.ofReal (‖coordL2 ((T.relabel a).apply B t f)‖^2))).sum := by
  change ENNReal.ofReal (‖(cubicPhaseSchwartz B t
    ((Ts.map (fun T => (T.relabel a).apply B t f)).sum)).toLp 2 volume‖^2) ≤ _
  rw [cubicPhaseSchwartz_toLp, LinearIsometryEquiv.norm_map]
  let L := SchwartzMap.toLpCLM ℂ (E := Coord n) (F := ℂ) 2 volume
  change ENNReal.ofReal (‖L ((Ts.map (fun T => (T.relabel a).apply B t f)).sum)‖^2) ≤ _
  rw [map_list_sum L, List.map_map]
  refine (ENNReal.ofReal_le_ofReal (list_sq_bound Ts (fun T => L ((T.relabel a).apply B t f)))).trans_eq ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ofReal_map_sum Ts _ (fun _ _ => sq_nonneg _)]
  rfl

/-- Every finite Schwartz section has a single dimension-independent
bound for the entire signed removal word with up to one weighted slot. -/
theorem oneDateCubicWord_sum_le (B : CoordinateCubic n) (hB : CubicSymmetric B) (t : ℝ)
    (m : ℕ) (hm : 0 < m) (w : Fin n → ℝ) (hw : ∀ i, 1 ≤ w i)
    (mark : Option (Fin r)) (is : List (Fin r)) (a : Fin r → Fin n)
    (hi : is.Nodup) (hr : is.length ≤ r) (f : SchwartzMap (Coord n) ℂ)
    (K : ℝ≥0∞) (hK : oneDateCubicTensorSq B (fun i => ENNReal.ofReal (((w i)^m)^2)) ≤ K) :
    oneDateSchwartzRemovalWordsPowerSq 0 (is.map (oneDateSlotWeight mark w m))
      (cubicPhaseSchwartz B t f) ≤
        ((r+1).factorial : ℝ≥0∞)^2 * ((oneDateJetBlockBound r t K)^r *
          oneDateSchwartzOccupationMass (fun v => (1 + ∑ i, w i * (v i : ℝ))^(2*(m+r))) f) := by
  let js := is.reverse
  let Ts := oneDateCubicWordTerms js
  let W := fun p i => ENNReal.ofReal ((oneDateSlotWeight mark w m p i)^2)
  let E := (oneDateJetBlockBound r t K)^r *
    oneDateSchwartzOccupationMass (fun v => (1 + ∑ i, w i * (v i : ℝ))^(2*(m+r))) f
  have hj : js.Nodup := List.nodup_reverse.mpr hi
  have hjr : js.length ≤ r := by simpa [js] using hr
  have hlen : Ts.length ≤ (r+1).factorial :=
    (oneDateCubicWordTerms_length_le js).trans (Nat.factorial_le (by omega))
  have hp (b : Fin r → Fin n) :
      oneDateRemoveAssigned is b (cubicPhaseSchwartz B t f) =
        cubicPhaseSchwartz B t ((Ts.map (fun T => (T.relabel b).apply B t f)).sum) := by
    have h := oneDateCubicWord_expand B hB t (js.map b) f
    rw [oneDateCubicWordTerms_relabel, List.map_map] at h
    simpa only [js, List.map_reverse, List.foldr_reverse, oneDateRemoveAssigned, Ts, Function.comp_def] using h
  rw [← oneDateWordSum_remove_eq _ _ hi a]
  calc
    _ ≤ oneDateWordSum W is a (fun b => (Ts.length : ℝ≥0∞) *
        (Ts.map (fun T => ENNReal.ofReal (‖coordL2 ((T.relabel b).apply B t f)‖^2))).sum) := by
      apply oneDateWordSum_mono
      intro b
      simp only [oneDateSchwartzNumberPower, hp b]
      exact list_phase_norm_bound B t Ts b f
    _ = (Ts.length : ℝ≥0∞) * (Ts.map (fun T => oneDateWordSum W js a
        (fun b => ENNReal.ofReal (‖coordL2 ((T.relabel b).apply B t f)‖^2)))).sum := by
      rw [oneDateWordSum_mul, oneDateWordSum_perm W (List.reverse_perm is).symm hi, oneDateWordSum_listSum]
    _ ≤ _ := by
      have hsum : (Ts.map (fun T => oneDateWordSum W js a
          (fun b => ENNReal.ofReal (‖coordL2 ((T.relabel b).apply B t f)‖^2)))).sum ≤
          (Ts.length : ℝ≥0∞) * E := by
        have h := List.sum_le_sum (l := Ts) (g := fun _ => E) (fun T hT =>
          oneDateCubicTerm_sum_le B hB t m hm w hw mark js a hj hjr T hT f K hK)
        have he : (Ts.map (fun _ => E)).sum = (Ts.length : ℝ≥0∞) * E := by
          rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
        exact h.trans_eq he
      have hCast : (Ts.length : ℝ≥0∞) ≤ ((r+1).factorial : ℝ≥0∞) := by exact_mod_cast hlen
      exact (mul_le_mul' hCast (hsum.trans (mul_le_mul' hCast le_rfl))).trans_eq
        (by rw [← mul_assoc, pow_two])

end QG.Scalar.Laboratory
