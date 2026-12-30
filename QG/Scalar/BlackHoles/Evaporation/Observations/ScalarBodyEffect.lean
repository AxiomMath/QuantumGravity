import QG.Scalar.BlackHoles.Evaporation.Observations.ScalarBlockVariance
import QG.Scalar.BlackHoles.Evaporation.Observations.ScalarBypass

/-! The conditional quadratic effect on the original body and spectator. -/

noncomputable section

open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Evaporation.ScalarBodyEffect

open QG.Scalar.Microscopic ScalarContactMoments ScalarBlockVariance
open ScalarBypass (Body mix)
open private trace_mul_conjTranspose_eq_norm_sq from QG.Scalar.BlackHoles.Microscopic.Residence.MixerPurity

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A matrix entry of the original measurement, with the two distinct
incident spectator vectors included in the block. -/
def block (D : Body n E →L[ℂ] Body n E) (v : Body n E) (p : Address n) : Mat n :=
  Matrix.of fun i j => ⟪v p.1, (D (PiLp.single 2 j (v p.2))) i⟫_ℂ

private theorem entry_eq (F : Mat n) (u : LevelMixer n) (p : Address n) :
    entry F (atom p) u = (u.valᴴ * F * u.val) p.1 p.2 := by
  let X := u.valᴴ * F * u.val
  change Matrix.trace (X * Matrix.single p.2 p.1 1) = X p.1 p.2
  unfold Matrix.trace
  rw [Finset.sum_eq_single p.1]
  · simp [Matrix.mul_single_apply_same]
  · intro i _ hi
    simp [Matrix.mul_single_apply_of_ne, hi]
  · simp

private theorem mix_eq (v : Body n E) (u : LevelMixer n) :
    mix u v = ∑ i : Fin n, ∑ j : Fin n, u.val i j • PiLp.single 2 i (v j) := by
  ext k
  change (∑ j, u.val k j • v j) = _
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply]
  symm
  refine (Finset.sum_eq_single k ?_ ?_).trans ?_
  · intro i _ hi
    simp [hi.symm]
  · simp
  · simp

private theorem single_inner (i : Fin n) (w : E) (z : Body n E) :
    ⟪PiLp.single 2 i w, z⟫_ℂ = ⟪w, z i⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · simp

/-- The active quadratic reading equals the full block test without any
Schmidt regularity or truncation of the spectator. -/
theorem test_block (D : Body n E →L[ℂ] Body n E) (v : Body n E) (u : LevelMixer n) :
    test (block D v) u = ⟪mix u v, D (mix u v)⟫_ℂ := by
  simp only [test, entry_eq, Matrix.mul_apply, Matrix.conjTranspose_apply, block, Matrix.of_apply,
    Finset.sum_mul, Fintype.sum_prod_type]
  rw [mix_eq]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    single_inner]
  simp only [Finset.mul_sum]
  let Q (a b i j : Fin n) :=
    star (u.val i a) * ⟪v a, (D (PiLp.single 2 j (v b))) i⟫_ℂ * u.val j b
  calc
    (∑ a, ∑ b, ∑ j, ∑ i, Q a b i j) =
        ∑ b, ∑ a, ∑ j, ∑ i, Q a b i j := Finset.sum_comm
    _ = ∑ b, ∑ j, ∑ a, ∑ i, Q a b i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ b, ∑ a, ∑ i, Q a b i j := Finset.sum_comm
    _ = ∑ j, ∑ b, ∑ i, ∑ a, Q a b i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        unfold Q
        rw [starRingEnd_apply]
        ring

/-- Removing the scalar trace is the Frobenius orthogonal projection. -/
theorem centered_norm_sq_le (hn : n ≠ 0) (F : Mat n) :
    ‖centered F‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  let A := centered F
  let S : Mat n := (Matrix.trace F / (n : ℂ)) • 1
  have hF : F = A + S := (sub_add_cancel F S).symm
  have hAS : Matrix.trace (A * Sᴴ) = 0 := by
    simp [S, A, Matrix.conjTranspose_smul, trace_centered hn]
  have hSA : Matrix.trace (S * Aᴴ) = 0 := by
    have h := congrArg star hAS
    simpa only [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, star_zero] using h
  have htrace : Matrix.trace (F * Fᴴ) =
      Matrix.trace (A * Aᴴ) + Matrix.trace (S * Sᴴ) := by
    conv_lhs => rw [hF]
    simp only [Matrix.conjTranspose_add, add_mul, mul_add, Matrix.trace_add, hAS, hSA,
      add_zero, zero_add]
  simp_rw [trace_mul_conjTranspose_eq_norm_sq] at htrace
  rw [← Complex.ofReal_add] at htrace
  exact le_of_le_of_eq (le_add_of_nonneg_right (sq_nonneg ‖S‖)) (Complex.ofReal_injective htrace).symm

theorem block_sq_le (D : Body n E →L[ℂ] Body n E) (v : Body n E) (p : Address n) :
    ‖block D v p‖ ^ 2 ≤ (n : ℝ) * ‖D‖ ^ 2 * (‖v p.1‖ ^ 2 * ‖v p.2‖ ^ 2) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity),
    Finset.sum_comm]
  simp only [Real.rpow_two]
  have h (j : Fin n) :
      (∑ i, ‖block D v p i j‖ ^ 2) ≤ ‖D‖ ^ 2 * (‖v p.1‖ ^ 2 * ‖v p.2‖ ^ 2) := by
    let w := D (PiLp.single 2 j (v p.2))
    have hw : ‖w‖ ≤ ‖D‖ * ‖v p.2‖ := by
      simpa only [w, PiLp.norm_single] using D.le_opNorm (PiLp.single 2 j (v p.2))
    calc
      _ ≤ ∑ i, ‖v p.1‖ ^ 2 * ‖w i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖v p.1‖ ^ 2 * ‖w‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      _ ≤ ‖v p.1‖ ^ 2 * (‖D‖ * ‖v p.2‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (sq_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∑ _j : Fin n, ‖D‖ ^ 2 * (‖v p.1‖ ^ 2 * ‖v p.2‖ ^ 2) :=
      Finset.sum_le_sum fun j _ => h j
    _ = _ := by simp [mul_assoc]

/-- The observable on the mixed body and spectator has the one-copy
conditional mean and the two-copy conditional variance directly on its
input vector. The effect is an arbitrary bounded operator. -/
theorem active_variance (hn : 2 ≤ n) (D : Body n E →L[ℂ] Body n E) (v : Body n E) :
    let f (u : LevelMixer n) := ⟪mix u v, D (mix u v)⟫_ℂ
    (∫ u, ‖f u - ∫ z, f z ∂levelMixerHaar n‖ ^ 2 ∂levelMixerHaar n) ≤
      (n : ℝ) * ‖D‖ ^ 2 * ‖v‖ ^ 4 / ((n : ℝ) ^ 2 - 1) := by
  let F := block D v
  let g := test (fun p => centered (F p))
  let c := ∑ p : Address n, (Matrix.trace (F p) / (n : ℂ)) * Matrix.trace (atom p)
  have hpoint (u : LevelMixer n) : g u = test F u - c := by
    simp only [g, c, test, entry_centered, Finset.sum_sub_distrib]
  have hmean : (∫ u, test F u ∂levelMixerHaar n) = c := by
    have h0 := centered_test_mean F
    change (∫ u, g u ∂levelMixerHaar n) = 0 at h0
    simp_rw [hpoint] at h0
    rw [integral_sub ((test_continuous F).integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const _), integral_const] at h0
    simpa [probReal_univ] using sub_eq_zero.mp h0
  simp only [← test_block D v]
  change (∫ u, ‖test F u - ∫ z, test F z ∂levelMixerHaar n‖ ^ 2 ∂levelMixerHaar n) ≤ _
  rw [hmean]
  simp_rw [← hpoint]
  refine (centered_test_sq_le hn F).trans (div_le_div_of_nonneg_right ?_ ?_)
  · calc
      _ ≤ ∑ p : Address n, (n : ℝ) * ‖D‖ ^ 2 * (‖v p.1‖ ^ 2 * ‖v p.2‖ ^ 2) :=
        Finset.sum_le_sum fun p _ => (centered_norm_sq_le (by omega) _).trans (block_sq_le D v p)
      _ = _ := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← PiLp.norm_sq_eq_of_L2]
        ring
  · have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

section Affine

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [CompleteSpace E]

omit [CompleteSpace E] in
private theorem mix_continuous (v : Body n E) : Continuous (fun u : LevelMixer n => mix u v) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  apply continuous_finsetSum
  intro j _
  have he : Continuous (fun u : LevelMixer n => u.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  exact he.smul continuous_const

private theorem variance_with_cross (q l r : LevelMixer n → ℂ) (c : ℂ)
    (hq : Continuous q) (hl : Continuous l) (hr : Continuous r)
    (hl₀ : (∫ u, l u ∂levelMixerHaar n) = 0)
    (hr₀ : (∫ u, r u ∂levelMixerHaar n) = 0) :
    let f (u : LevelMixer n) := q u + c + l u + conj (r u)
    (∫ u, ‖f u - ∫ z, f z ∂levelMixerHaar n‖ ^ 2 ∂levelMixerHaar n) ≤
      3 * ((∫ u, ‖q u - ∫ z, q z ∂levelMixerHaar n‖ ^ 2 ∂levelMixerHaar n) +
        (∫ u, ‖l u‖ ^ 2 ∂levelMixerHaar n) + (∫ u, ‖r u‖ ^ 2 ∂levelMixerHaar n)) := by
  let ν := levelMixerHaar n
  let q₀ := ∫ z, q z ∂ν
  let qc (u : LevelMixer n) := q u - q₀
  intro f
  have hi {G : LevelMixer n → ℂ} (hG : Continuous G) : Integrable G ν :=
    hG.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁ : Integrable (fun u => q u + c) ν := hi (hq.add continuous_const)
  have h₂ : Integrable (fun u => q u + c + l u) ν := h₁.add (hi hl)
  have h₃ : Integrable (fun u => conj (r u)) ν := hi (continuous_star.comp hr)
  have hmean : (∫ u, f u ∂ν) = q₀ + c := by
    change (∫ u, q u + c + l u + conj (r u) ∂ν) = _
    rw [integral_add h₂ h₃, integral_add h₁ (hi hl),
      integral_add (hi hq) (integrable_const _), integral_conj]
    change q₀ + (∫ _ : LevelMixer n, c ∂ν) +
      (∫ u, l u ∂levelMixerHaar n) + conj (∫ u, r u ∂levelMixerHaar n) = _
    rw [hl₀, hr₀]
    simp [ν, probReal_univ]
  have hcost (u : LevelMixer n) :
      ‖f u - ∫ z, f z ∂ν‖ ^ 2 ≤ 3 * (‖qc u‖ ^ 2 + ‖l u‖ ^ 2 + ‖r u‖ ^ 2) := by
    rw [hmean, show f u - (q₀ + c) = qc u + l u + conj (r u) from by
      change q u + c + l u + conj (r u) - (q₀ + c) = q u - q₀ + l u + conj (r u)
      abel]
    have htriangle := (norm_add_le (qc u + l u) (conj (r u))).trans
      (add_le_add (norm_add_le (qc u) (l u)) le_rfl)
    rw [RCLike.norm_conj] at htriangle
    exact (pow_le_pow_left₀ (norm_nonneg _) htriangle 2).trans
      (by nlinarith only [sq_nonneg (‖qc u‖ - ‖l u‖), sq_nonneg (‖l u‖ - ‖r u‖),
        sq_nonneg (‖qc u‖ - ‖r u‖)])
  have hqI : Integrable (fun u => ‖qc u‖ ^ 2) ν :=
    ((hq.sub continuous_const).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hlI : Integrable (fun u => ‖l u‖ ^ 2) ν :=
    (hl.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hrI : Integrable (fun u => ‖r u‖ ^ 2) ν :=
    (hr.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  let cost (u : LevelMixer n) : ℝ := 3 * (‖qc u‖ ^ 2 + ‖l u‖ ^ 2 + ‖r u‖ ^ 2)
  let err (u : LevelMixer n) : ℝ := ‖f u - ∫ z, f z ∂ν‖ ^ 2
  have hcostI : Integrable cost ν := ((hqI.add hlI).add hrI).const_mul 3
  have hErr : (∫ u, err u ∂ν) ≤ ∫ u, cost u ∂ν :=
    integral_mono_of_nonneg (f := err) (g := cost)
      (Filter.Eventually.of_forall fun u => sq_nonneg ‖f u - ∫ z, f z ∂ν‖)
      hcostI (Filter.Eventually.of_forall hcost)
  change (∫ u, err u ∂ν) ≤ 3 * ((∫ u, ‖qc u‖ ^ 2 ∂ν) +
    (∫ u, ‖l u‖ ^ 2 ∂ν) + (∫ u, ‖r u‖ ^ 2 ∂ν))
  refine hErr.trans_eq ?_
  change (∫ u, 3 * (‖qc u‖ ^ 2 + ‖l u‖ ^ 2 + ‖r u‖ ^ 2) ∂ν) = _
  rw [integral_const_mul]
  congr 1
  have hqlI : Integrable (fun u => ‖qc u‖ ^ 2 + ‖l u‖ ^ 2) ν := hqI.add hlI
  rw [integral_add hqlI hrI, integral_add hqI hlI]

/-- The complete conditional scalar fluctuation for a source visited at
most once. The bypass and the active column remain coherent in this
reading of the same bounded measurement. -/
theorem affine_variance (hn : 2 ≤ n) (T : Body n E →L[ℂ] H) (B : H →L[ℂ] H)
    (v : Body n E) (b : H) :
    let f (u : LevelMixer n) := ⟪b + T (mix u v), B (b + T (mix u v))⟫_ℂ
    (∫ u, ‖f u - ∫ z, f z ∂levelMixerHaar n‖ ^ 2 ∂levelMixerHaar n) ≤
      3 * ((n : ℝ) * ‖T.adjoint.comp (B.comp T)‖ ^ 2 * ‖v‖ ^ 4 / ((n : ℝ) ^ 2 - 1) +
        2 * (‖B‖ ^ 2 * ‖T‖ ^ 2 * ‖b‖ ^ 2 * ‖v‖ ^ 2) / (n : ℝ)) := by
  let D := T.adjoint.comp (B.comp T)
  let X (u : LevelMixer n) := T (mix u v)
  let q (u : LevelMixer n) := ⟪mix u v, D (mix u v)⟫_ℂ
  let l (u : LevelMixer n) := ⟪b, B (X u)⟫_ℂ
  let r (u : LevelMixer n) := ⟪b, B.adjoint (X u)⟫_ℂ
  let c := ⟪b, B b⟫_ℂ
  intro f
  have hf (u : LevelMixer n) : f u = q u + c + l u + conj (r u) := by
    have hr : ⟪X u, B b⟫_ℂ = conj (r u) := by
      change ⟪X u, B b⟫_ℂ = conj ⟪b, B.adjoint (X u)⟫_ℂ
      rw [B.adjoint_inner_right, inner_conj_symm]
    have hq : ⟪X u, B (X u)⟫_ℂ = q u := (T.adjoint_inner_right _ _).symm
    change ⟪b + X u, B (b + X u)⟫_ℂ = _
    simp only [map_add, inner_add_left, inner_add_right, hr, hq]
    change c + conj (r u) + (l u + q u) = _
    abel
  have hX : Continuous X := T.continuous.comp (mix_continuous v)
  have hqc : Continuous q := (mix_continuous v).inner (D.continuous.comp (mix_continuous v))
  have hlc : Continuous l := continuous_const.inner (B.continuous.comp hX)
  have hrc : Continuous r := continuous_const.inner (B.adjoint.continuous.comp hX)
  have hl := ScalarBypass.interference T B v b
  have hr := ScalarBypass.interference T B.adjoint v b
  have hbound := variance_with_cross q l r c hqc hlc hrc hl.1 hr.1
  have he : f = fun u => q u + c + l u + conj (r u) := funext hf
  rw [he]
  refine hbound.trans ?_
  have hrNorm : ‖B.adjoint‖ = ‖B‖ := LinearIsometryEquiv.norm_map _ _
  have h₁ := active_variance hn D v
  have h₂ := hl.2
  have h₃ := hr.2
  rw [hrNorm] at h₃
  have hs := add_le_add (add_le_add h₁ h₂) h₃
  refine (mul_le_mul_of_nonneg_left hs (by norm_num : 0 ≤ (3 : ℝ))).trans_eq ?_
  change 3 * (((n : ℝ) * ‖D‖ ^ 2 * ‖v‖ ^ 4 / ((n : ℝ) ^ 2 - 1) +
      ‖B‖ ^ 2 * ‖T‖ ^ 2 * ‖b‖ ^ 2 * ‖v‖ ^ 2 / (n : ℝ)) +
      ‖B‖ ^ 2 * ‖T‖ ^ 2 * ‖b‖ ^ 2 * ‖v‖ ^ 2 / (n : ℝ)) =
    3 * ((n : ℝ) * ‖D‖ ^ 2 * ‖v‖ ^ 4 / ((n : ℝ) ^ 2 - 1) +
      2 * (‖B‖ ^ 2 * ‖T‖ ^ 2 * ‖b‖ ^ 2 * ‖v‖ ^ 2) / (n : ℝ))
  ring

end Affine

end QG.Scalar.Evaporation.ScalarBodyEffect
