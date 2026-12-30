import QG.Spectral.RelativeCut
import QG.Spectral.ScalarShifts

/-! Shifted number powers. An additive offset makes every commutator
through a prescribed high order small with the same graph constant. -/

noncomputable section
namespace QG.Spectral
open ScalarModel Recognition

variable {ι : Type} {H : Hilbert} {b : HilbertBasis ι ℂ H.E} {a d D : ι → ℝ}
    {T : ι → ι → ℂ} {N l j : ℕ} {p q K M C δ : ℝ} {v w x y u z : H.E}

/-- Domination by the coordinates of one vector supplies existence on the
maximal graph as well as the norm estimate. -/
theorem weightBoundOfRepr (b : HilbertBasis ι ℂ H.E) (hK : 0 ≤ K)
    (h : ∀ i, ‖(↑(a i ^ p) : ℂ) * b.repr v i‖ ≤ K * ‖b.repr z i‖) :
    (weightSpectrum b a).graphBound p v (K * ‖z‖) := by
  refine (weightBoundIff b a p v (by positivity)).mpr fun s => ?_
  have hm := repr_sq_sum b z
  calc
    _ ≤ ∑ i ∈ s, (K * ‖b.repr z i‖) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _
    _ = K ^ 2 * ∑ i ∈ s, ‖b.repr z i‖ ^ 2 := by rw [Finset.mul_sum]; simp only [mul_pow]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left
        ((hm.summable.sum_le_tsum s fun _ _ => sq_nonneg _).trans_eq hm.tsum_eq) (sq_nonneg _)

/-- Comparison of two diagonal powers from pointwise domination. -/
theorem weightEstimate (b : HilbertBasis ι ℂ H.E) (hd : ∀ i, 1 ≤ d i)
    (ha : ∀ i, 1 ≤ a i) (hK : 0 ≤ K) (h : ∀ i, a i ^ q ≤ K * d i ^ p) :
    PowerEstimate (weightSpectrum b d) (weightSpectrum b a) p q K := by
  intro v w hw
  apply weightBoundOfRepr b hK
  intro i
  rw [(weightGraph b d p v w).mp hw i, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (ha i)) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (hd i)) _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

theorem weightCommute (hu : Graph ((weightSpectrum b a).power p) x u)
    (hy : Graph ((weightSpectrum b d).power q) x y) :
    Graph ((weightSpectrum b d).power q) u z ↔
      Graph ((weightSpectrum b a).power p) y z := by
  rw [weightGraph, weightGraph]
  exact forall_congr' fun i => by
    rw [(weightGraph _ _ _ _ _).mp hu i, (weightGraph _ _ _ _ _).mp hy i,
      mul_left_comm (↑(d i ^ q) : ℂ)]

/-- A uniform bound on the relative variation yields the cutoff estimate
with no low-column remainder. -/
theorem SparseMatrix.relativeCut (h : SparseMatrix T N) (hd : ∀ i, 1 ≤ d i)
    (ha : ∀ i, 1 ≤ a i) (hC : 0 ≤ C) (he : ∀ i j, ‖T i j‖ ≤ C * d j)
    (hδ : 0 < δ)
    (hr : ∀ i j, T i j ≠ 0 → |a i ^ p / a j ^ p - 1| ≤ δ / (N * C + 1)) :
    RelativeCut T d a p δ 0 := by
  let ε := δ / (N * C + 1)
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hsmall : N * (C * ε) ≤ δ := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans_eq
      (mul_div_cancel₀ _ (by positivity : (N : ℝ) * C + 1 ≠ 0))
  intro n hn s t f
  let F := cutEntry T a p n
  have hs (i j) (hij : F i j ≠ 0) : T i j ≠ 0 := fun hz => hij (by simp [F, cutEntry, hz])
  have hsp := h.mono hs
  have hentry (i j) (hij : F i j ≠ 0) :
      |(1 : ℝ)| * ‖F i j‖ ≤ C * ε * |cutWeight d a p 0 n j| := by
    have hpos (k : ι) := Real.rpow_pos_of_pos (zero_lt_one.trans_le (ha k)) p
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hu := le_min (hpos j).le hn'.le
    have hj := zero_le_one.trans (hd j)
    have hc := (truncation_relative _ _ _ (hpos i) (hpos j) hn').trans
      (mul_le_mul_of_nonneg_left (hr i j (hs i j hij)) hu)
    dsimp only [F]
    rw [abs_one, one_mul, cutWeight, add_zero, abs_of_nonneg (mul_nonneg hj hu),
      cutEntry, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul hc (he i j) (norm_nonneg _) (mul_nonneg hu hε)).trans_eq (by ring)
  have ht := finiteSparseUpper F N hsp.col hsp.row (fun _ => 1) _ _ hentry s t f
  simp only [Complex.ofReal_one, one_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsmall 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The shifted base for all orders at a fixed offset. -/
def offsetWeight (D : ι → ℝ) (M : ℝ) (i : ι) : ℝ := D i + M

theorem offsetWeight_one (hd : ∀ i, 1 ≤ D i) (hM : 0 ≤ M) (i : ι) :
    1 ≤ offsetWeight D M i := (hd i).trans (le_add_of_nonneg_right hM)

theorem offsetWeight_lower (hd : ∀ i, 1 ≤ D i) (hM : 0 ≤ M)
    (hw : Graph ((weightSpectrum b (offsetWeight D M)).power l) v w) :
    (weightSpectrum b (D ^ l)).graphBound 1 v ‖w‖ ∧ M ^ l * ‖v‖ ≤ ‖w‖ := by
  have hd0 (i) := zero_le_one.trans (hd i)
  constructor
  · rw [← one_mul ‖w‖]
    apply weightEstimate b (offsetWeight_one hd hM) (fun i => one_le_pow₀ (hd i))
      zero_le_one _ _ _ hw
    intro i
    rw [Real.rpow_one, one_mul, Real.rpow_natCast]
    exact pow_le_pow_left₀ (hd0 i) (le_add_of_nonneg_right hM) _
  · have hb : ‖(M ^ l : ℂ) • b.repr v‖ ≤ ‖b.repr w‖ := by
      apply lp.norm_mono (by norm_num)
      intro i
      rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hM, (weightGraph _ _ _ _ _).mp hw i, Real.rpow_natCast,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (pow_nonneg (zero_le_one.trans (offsetWeight_one hd hM i)) _)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hM (le_add_of_nonneg_left (hd0 i)) l) (norm_nonneg _)
    simpa only [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hM,
      LinearIsometryEquiv.norm_map] using hb

private theorem offsetScalar {x : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) (l : ℕ) :
    (x + M) ^ l ≤ 2 ^ l * (x ^ l + M ^ l) := by
  calc
    _ ≤ (2 * max x M) ^ l := pow_le_pow_left₀ (add_nonneg hx hM)
      (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)) _
    _ ≤ _ := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total x M with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg hx _)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg hM _)

theorem offsetWeight_upper (hd : ∀ i, 1 ≤ D i) (hM : 0 ≤ M)
    (hy : Graph ((weightSpectrum b (D ^ l)).power 1) v y) :
    (weightSpectrum b (offsetWeight D M)).graphBound l v
      (2 ^ l * (‖y‖ + M ^ l * ‖v‖)) := by
  let z := y + (M ^ l : ℂ) • v
  have hz : ‖z‖ ≤ ‖y‖ + M ^ l * ‖v‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hM])
  have hb : (weightSpectrum b (offsetWeight D M)).graphBound l v (2 ^ l * ‖z‖) := by
    apply weightBoundOfRepr b (by positivity)
    intro i
    have hi := zero_le_one.trans (hd i)
    have he : b.repr z i = (↑(D i ^ l + M ^ l) : ℂ) * b.repr v i := by
      simp only [z, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, (weightGraph _ _ _ _ _).mp hy i, Real.rpow_one, Pi.pow_apply,
        Complex.ofReal_add, Complex.ofReal_pow, add_mul]
    rw [he, offsetWeight, Real.rpow_natCast, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (add_nonneg hi hM) l),
      Real.norm_of_nonneg (add_nonneg (pow_nonneg hi _) (pow_nonneg hM _)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (offsetScalar hi hM l) (norm_nonneg _)
  obtain ⟨w, hw, hle⟩ := hb
  exact ⟨w, hw, hle.trans (mul_le_mul_of_nonneg_left hz (by positivity))⟩

end QG.Spectral
