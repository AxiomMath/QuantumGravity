import QG.Scalar.Scattering.Shifts.FastFlowEntry

/-! A two-date flow entry with first-order and higher-order corrections to both columns. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.RadialGroup

open private delay_free_adjoint from QG.Scalar.Scattering.Delay.DelayQuarticFree

variable {c : Constants} {x : Realized c}

/-- A uniform derivative norm bound at every free date. -/
def FastFlowColumn (F : Flow x) (L : ℝ) (u : x.H.E) : Prop :=
  ∀ d : ℝ, ∃ y, HasDerivAt (fun r => F.run r (x.F.free d u)) y 0 ∧ ‖y‖ ≤ L

/-- A uniform bound on the derivative pairing at every free date. -/
def FastFlowSmallPair (F : Flow x) (L : ℝ) (u v : x.H.E) : Prop :=
  ∀ (d : ℝ) (y : x.H.E), HasDerivAt (fun r => F.run r (x.F.free d u)) y 0 →
    ‖⟪x.F.free d v, y⟫_ℂ‖ ≤ L

private theorem fastFlow_derivative_norm {F : Flow x} {L : ℝ} {u : x.H.E}
    (h : FastFlowColumn F L u) {d : ℝ} {y : x.H.E}
    (hy : HasDerivAt (fun a => F.run a (x.F.free d u)) y 0) : ‖y‖ ≤ L := by
  obtain ⟨y', hy', hbound⟩ := h d
  rwa [hy.unique hy']

private theorem fastFlow_norm_add_bound {z w : ℂ} {A B : ℝ}
    (hz : ‖z‖ ≤ A) (hw : ‖w‖ ≤ B) : ‖z + w‖ ≤ A + B :=
  (norm_add_le _ _).trans (add_le_add hz hw)

/-- The two-date entry of the corrected columns is determined to order sixteen
by the signed derivative pairings of the original columns. -/
theorem fastFlow_correction (F : Flow x) {K : ℝ} (hK : 0 ≤ K) :
    ∃ L ≥ (0 : ℝ), ∀ {b : ℝ}, 0 < b → b ≤ 1 →
      ∀ (t s : ℝ) (u v j k r q : x.H.E),
        ‖j‖ ≤ K * b^4 → ‖k‖ ≤ K * b^4 → ‖r‖ ≤ K * b^8 → ‖q‖ ≤ K * b^8 →
        FastFlowColumn F (K * b^9) u → FastFlowColumn F (K * b^9) v →
        FastFlowColumn F (K * b^13) j → FastFlowColumn F (K * b^13) k →
        FastFlowSmallPair F (K * b^16) j v → FastFlowSmallPair F (K * b^16) u k →
        ∀ y z, HasDerivAt (fun a => F.run a (x.F.free t u)) y 0 →
          HasDerivAt (fun a => F.run a (x.F.free s u)) z 0 →
          let R := delayFreeConjugate x (unitaryOp (F.run 1))
          let U := u + j + r
          let V := v + k + q
          ‖⟪R s V, R t U⟫_ℂ - ⟪V, U⟫_ℂ -
            (⟪x.F.free t v, y⟫_ℂ - ⟪x.F.free s v, z⟫_ℂ)‖ ≤ L * b^16 := by
  refine ⟨21 * K^2 + 4 * K, by positivity, ?_⟩
  intro b hb hb₁ t s u v j k r q hj hk hr hq hu hv hjCol hkCol hjv huk y z hy hz R U V
  let A (l m : x.H.E) := ⟪R s m, R t l⟫_ℂ - ⟪m, l⟫_ℂ
  let D := ⟪x.F.free t v, y⟫_ℂ - ⟪x.F.free s v, z⟫_ℂ
  let B := K^2 * b^16
  have hPower (i j : ℕ) (hij : 16 ≤ i + j) : (K * b^i) * (K * b^j) ≤ B := by
    calc
      _ = K^2 * b^(i + j) := by rw [pow_add]; ring
      _ ≤ B := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.le hb₁ hij) (sq_nonneg _)
  have hFree (d : ℝ) (l m : x.H.E) : ⟪x.F.free d l, x.F.free d m⟫_ℂ = ⟪l, m⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, delay_free_adjoint]
    have hCancel : x.F.free (-d) (x.F.free d m) = m := by
      simpa only [neg_neg] using delay_free_cancel x (-d) m
    rw [hCancel]
  have hInner (d : ℝ) (l m : x.H.E) : ⟪R d l, R d m⟫_ℂ = ⟪l, m⟫_ℂ := by
    simp only [R, delayFreeConjugate_apply, hFree]
    exact ((F.run 1).inner_map_map (x.F.free d l) (x.F.free d m)).trans (hFree d l m)
  have hNorm (d : ℝ) (l : x.H.E) : ‖R d l‖ = ‖l‖ := by
    rw [show R d l = x.F.free (-d) (F.run 1 (x.F.free d l)) from rfl,
      free_norm, (F.run 1).norm_map, free_norm]
  have hBetween {l : x.H.E} {M : ℝ} (h : FastFlowColumn F M l) :
      ‖R t l - R s l‖ ≤ 2 * M := by
    obtain ⟨yt, hyt, hyt'⟩ := h t
    obtain ⟨ys, hys, hys'⟩ := h s
    have ht : ‖R t l - l‖ ≤ M := (fastFlow_displacement F t l hyt).trans hyt'
    have hs : ‖l - R s l‖ ≤ M := by
      rw [norm_sub_rev]
      exact (fastFlow_displacement F s l hys).trans hys'
    calc
      _ = ‖(R t l - l) + (l - R s l)‖ := by rw [sub_add_sub_cancel]
      _ ≤ M + M := (norm_add_le _ _).trans (add_le_add ht hs)
      _ = _ := (two_mul _).symm
  have hTwoEnd {l m yl zl : x.H.E} {i j : ℕ} (hc : FastFlowColumn F (K * b^i) l)
      (hd : FastFlowColumn F (K * b^j) m) (hij : 16 ≤ i + j)
      (hyl : HasDerivAt (fun a => F.run a (x.F.free t l)) yl 0)
      (hzl : HasDerivAt (fun a => F.run a (x.F.free s l)) zl 0) :
      ‖A l m - (⟪x.F.free t m, yl⟫_ℂ - ⟪x.F.free s m, zl⟫_ℂ)‖ ≤ 3 * B := by
    obtain ⟨ym, hym, hym'⟩ := hd t
    obtain ⟨zm, hzm, hzm'⟩ := hd s
    have hpair {a d : x.H.E} (ha : ‖a‖ ≤ K * b^i) (hd : ‖d‖ ≤ K * b^j) :
        ‖a‖ * ‖d‖ ≤ B :=
      (mul_le_mul ha hd (norm_nonneg _) (by positivity)).trans (hPower i j hij)
    have h₁ := hpair (fastFlow_derivative_norm hc hyl) hym'
    have h₂ := hpair (fastFlow_derivative_norm hc hzl) hzm'
    have h₃ := hpair (fastFlow_derivative_norm hc hyl) hzm'
    exact (fastFlow_two_end F t s l m hyl hym hzl hzm).trans (by linarith only [h₁, h₂, h₃])
  have hSmall {l m : x.H.E} {i j : ℕ} (hc : FastFlowColumn F (K * b^i) l)
      (hd : FastFlowColumn F (K * b^j) m) (hij : 16 ≤ i + j)
      (hsm : FastFlowSmallPair F (K * b^16) l m) :
      ‖A l m‖ ≤ 3 * B + 2 * (K * b^16) := by
    obtain ⟨yl, hyl, _⟩ := hc t
    obtain ⟨zl, hzl, _⟩ := hc s
    let E := ⟪x.F.free t m, yl⟫_ℂ - ⟪x.F.free s m, zl⟫_ℂ
    have hE : ‖E‖ ≤ 2 * (K * b^16) := by
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hsm t yl hyl) (hsm s zl hzl))
    rw [← sub_add_cancel (A l m) E]
    exact fastFlow_norm_add_bound (hTwoEnd hc hd hij hyl hzl) hE
  have hLeft {l m : x.H.E} {i j : ℕ} (hc : FastFlowColumn F (K * b^i) l)
      (hm : ‖m‖ ≤ K * b^j) (hij : 16 ≤ i + j) : ‖A l m‖ ≤ 2 * B := by
    have he : A l m = ⟪R s m, R t l - R s l⟫_ℂ := by simp only [A, inner_sub_right, hInner]
    rw [he]
    calc
      _ ≤ ‖m‖ * ‖R t l - R s l‖ := by rw [← hNorm s m]; exact norm_inner_le_norm _ _
      _ ≤ (K * b^j) * (2 * (K * b^i)) :=
        mul_le_mul hm (hBetween hc) (norm_nonneg _) (by positivity)
      _ = 2 * ((K * b^i) * (K * b^j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hPower i j hij) (by norm_num)
  have hRight {l m : x.H.E} {i j : ℕ} (hl : ‖l‖ ≤ K * b^i)
      (hd : FastFlowColumn F (K * b^j) m) (hij : 16 ≤ i + j) : ‖A l m‖ ≤ 2 * B := by
    have he : A l m = ⟪R s m - R t m, R t l⟫_ℂ := by simp only [A, inner_sub_left, hInner]
    rw [he]
    calc
      _ ≤ ‖R t m - R s m‖ * ‖l‖ := by rw [← hNorm t l, norm_sub_rev]; exact norm_inner_le_norm _ _
      _ ≤ (2 * (K * b^j)) * (K * b^i) :=
        mul_le_mul (hBetween hd) hl (norm_nonneg _) (by positivity)
      _ = 2 * ((K * b^i) * (K * b^j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hPower i j hij) (by norm_num)
  have hRQ : ‖A r q‖ ≤ 2 * B := by
    have hprod : ‖q‖ * ‖r‖ ≤ B :=
      (mul_le_mul hq hr (norm_nonneg _) (by positivity)).trans (hPower 8 8 (by decide))
    have hInnerBound : ‖⟪R s q, R t r⟫_ℂ‖ ≤ B :=
      (norm_inner_le_norm _ _).trans (by simpa only [hNorm] using hprod)
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hInnerBound ((norm_inner_le_norm _ _).trans hprod))
  have hExpand : A U V - D =
      (A u v - D) + A j v + A u k + A j k + A j q + A u q + A r v + A r k + A r q := by
    simp only [A, U, V, map_add, inner_add_left, inner_add_right]
    abel
  change ‖A U V - D‖ ≤ _
  rw [hExpand]
  have hUV : ‖A u v - D‖ ≤ 3 * B := hTwoEnd hu hv (by decide) hy hz
  have hJV := hSmall hjCol hv (by decide) hjv
  have hUK := hSmall hu hkCol (by decide) huk
  have hJK := hLeft hjCol hk (by decide)
  have hJQ := hLeft hjCol hq (by decide)
  have hUQ := hLeft hu hq (by decide)
  have hRV := hRight hr hv (by decide)
  have hRK := hRight hr hkCol (by decide)
  have hSum := fastFlow_norm_add_bound (fastFlow_norm_add_bound hUV hJV) hUK
  have hSum := fastFlow_norm_add_bound (fastFlow_norm_add_bound hSum hJK) hJQ
  have hSum := fastFlow_norm_add_bound (fastFlow_norm_add_bound hSum hUQ) hRV
  have hSum := fastFlow_norm_add_bound (fastFlow_norm_add_bound hSum hRK) hRQ
  exact hSum.trans_eq (by dsimp only [B]; ring)

end QG.Scalar.Scattering
