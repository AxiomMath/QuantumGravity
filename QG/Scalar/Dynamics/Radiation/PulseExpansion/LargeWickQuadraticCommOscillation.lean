import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicCutoffOscillation

/-! Oscillation of a clipped homogeneous power over neighbouring energy bins. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false

private def wickClip (q : ℕ) (M x : ℝ) : ℝ := min (|x|^q) M

private def wickOscConstant (q : ℕ) (d : ℝ) : ℝ := 18 * ((q : ℝ)+1) * (4*d)^q

private theorem wickClip_monotone {q : ℕ} {M x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    wickClip q M x ≤ wickClip q M y := by
  unfold wickClip
  rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]
  exact min_le_min (pow_le_pow_left₀ hx hxy _) le_rfl

private theorem wickClip_symbol (q : ℕ) (M x : ℝ) :
    wickVertexDyadic_homogeneousCut (q : ℝ) M x = (wickClip q M x : ℂ) := by
  simp only [wickVertexDyadic_homogeneousCut, wickClip, Real.rpow_natCast]

private theorem wickClip_nonneg (q : ℕ) {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    0 ≤ wickClip q M x :=
  le_min (pow_nonneg (abs_nonneg _) _) hM

private theorem wickClip_scale_three {q : ℕ} {M w : ℝ} (hM : 0 ≤ M) (hw : 0 ≤ w) :
    wickClip q M (3*w) ≤ (3 : ℝ)^q * wickClip q M w := by
  unfold wickClip
  rw [abs_of_nonneg (by positivity : 0 ≤ 3*w), abs_of_nonneg hw, mul_pow]
  rcases le_total M (w^q) with h | h
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (le_mul_of_one_le_left hM (one_le_pow₀ (by norm_num)))
  · rw [min_eq_left h]
    exact min_le_left _ _

private theorem wickClip_bin_oscillation (q : ℕ) (hq : 1 ≤ q) {r d M : ℝ}
    (hr : 0 < r) (hd : 1 ≤ d) (hM : 0 ≤ M) (j : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hlo : (d/r)*((j:ℝ)-1) ≤ x) (hhi : x ≤ (d/r)*((j:ℝ)+2)) :
    let f := wickClip q M
    let w := d/r
    let σ := (r⁻¹)^q
    let β := if j = 0 then σ else f (w*j)
    |f x - f (w*j)| ≤ (wickOscConstant q d / (j+1:ℝ)) * β := by
  intro f w σ β
  have hw : 0 < w := div_pos (zero_lt_one.trans_le hd) hr
  have hK : 0 ≤ wickOscConstant q d := by unfold wickOscConstant; positivity
  have hFour : (4 : ℝ)^q ≤ (4*d)^q :=
    pow_le_pow_left₀ (by norm_num) (le_mul_of_one_le_right (by norm_num) hd) q
  have hN (y : ℝ) : 0 ≤ f y := wickClip_nonneg q hM y
  have hMono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : f a ≤ f b :=
    wickClip_monotone ha hab
  rcases j with _ | j
  · simp only [β, ite_eq_left rfl, Nat.cast_zero]
    change |f x - f (w*0)| ≤ (wickOscConstant q d / (0+1:ℝ)) * σ
    have hf0 : f (w*0) = 0 := by
      simp [f, wickClip, zero_pow (show q ≠ 0 by omega), min_eq_left hM]
    rw [hf0, sub_zero, abs_of_nonneg (hN _), zero_add, div_one]
    have hBase : f x ≤ (2*w)^q := by
      change min (|x|^q) M ≤ _
      rw [abs_of_nonneg hx]
      exact (min_le_left _ _).trans (pow_le_pow_left₀ hx (by push_cast at hhi; linarith) _)
    have hRew : (2*w)^q = (2*d)^q*σ := by
      dsimp only [w, σ]
      rw [show 2*(d/r) = (2*d)*r⁻¹ by simp only [div_eq_mul_inv, mul_assoc], mul_pow]
    rw [hRew] at hBase
    refine hBase.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    unfold wickOscConstant
    exact (pow_le_pow_left₀ (by positivity) (by linarith : 2*d ≤ 4*d) q).trans
      (le_mul_of_one_le_left (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) q]))
  · have hJ : (0 : ℝ) < (j.succ : ℝ) := by positivity
    have hDen : 0 < (j.succ : ℝ)+1 := by positivity
    change |f x - f (w*(j.succ:ℝ))| ≤
      (wickOscConstant q d / ((j.succ:ℝ)+1)) * f (w*(j.succ:ℝ))
    rw [show wickOscConstant q d / ((j.succ:ℝ)+1) * f (w*(j.succ:ℝ)) =
      (wickOscConstant q d * f (w*(j.succ:ℝ))) / ((j.succ:ℝ)+1) from div_mul_eq_mul_div ..]
    apply (le_div_iff₀ hDen).2
    rcases eq_or_ne j 0 with rfl | hj
    · have hx' : x ≤ 3*w := by push_cast at hhi; linarith
      have hBounds : |f x - f (w*(Nat.succ 0:ℝ))| ≤ f (3*w) := by
        rw [abs_le]
        constructor <;> norm_num only [Nat.cast_zero, Nat.cast_succ, zero_add, mul_one] <;>
          linarith [hMono hx hx', hMono hw.le (show w ≤ 3*w by linarith), hN x, hN w]
      have hFactor : (2 : ℝ) * (3 : ℝ)^q ≤ wickOscConstant q d := by
        unfold wickOscConstant
        exact mul_le_mul
          (by linarith [Nat.cast_nonneg (α := ℝ) q])
          ((pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℝ) ≤ 4) q).trans hFour)
          (by positivity) (by positivity)
      calc
        _ ≤ f (3*w) * ((Nat.succ 0 : ℝ)+1) :=
          mul_le_mul_of_nonneg_right hBounds hDen.le
        _ ≤ ((3 : ℝ)^q * f w) * ((Nat.succ 0 : ℝ)+1) :=
          mul_le_mul_of_nonneg_right (wickClip_scale_three hM hw.le) hDen.le
        _ = (2 * (3 : ℝ)^q) * f (w*(Nat.succ 0:ℝ)) := by
          norm_num only [Nat.cast_succ, Nat.cast_zero, zero_add, mul_one]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hFactor (hN _)
    · let J : ℝ := j.succ
      have hJ2 : 2 ≤ J := by
        change (2 : ℝ) ≤ (j.succ : ℝ)
        exact_mod_cast (show 2 ≤ j.succ by omega)
      let a := w*(J-1)
      let b := w*(J+2)
      have ha : 0 < a := mul_pos hw (by linarith)
      have hab : a ≤ b := mul_le_mul_of_nonneg_left (by linarith) hw.le
      have hax : a ≤ x := hlo
      have hxb : x ≤ b := hhi
      have hAnchor : w*J ∈ Icc a b := by
        exact ⟨mul_le_mul_of_nonneg_left (by linarith) hw.le,
          mul_le_mul_of_nonneg_left (by linarith) hw.le⟩
      have hDiff : |f x - f (w*J)| ≤ f b - f a := by
        rw [abs_le]
        constructor <;> linarith [hMono ha.le hax, hMono hx hxb, hMono ha.le hAnchor.1,
          hMono (by positivity : 0 ≤ w*J) hAnchor.2]
      rcases eq_or_lt_of_le hM with rfl | hM₀
      · have hh (y : ℝ) : f y = 0 := min_eq_right (pow_nonneg (abs_nonneg _) _)
        simp only [hh, sub_self, abs_zero, zero_mul, mul_zero, le_refl]
      · let η := (q : ℝ) * ((b-a)/a) * (b/a)^q
        have hη : 0 ≤ η := by unfold η; positivity
        have hFa : 0 < f a := lt_min (pow_pos (abs_pos.mpr ha.ne') _) hM₀
        have hRel : f b / f a - 1 ≤ η := by
          simpa only [f, wickClip, abs_of_nonneg ha.le, abs_of_nonneg (ha.le.trans hab),
            Real.rpow_natCast] using wickVertexDyadic_capRatio (Nat.cast_nonneg (α := ℝ) q)
              ha hab hM₀ q le_rfl
        have hOsc : f b - f a ≤ f a * η := by
          have h := (div_le_iff₀ hFa).mp (show f b / f a ≤ η+1 by linarith)
          linarith
        have hRatio : b/a ≤ 4 := by
          apply (div_le_iff₀ ha).2
          dsimp only [a, b]
          nlinarith only [mul_nonneg hw.le (show 0 ≤ J-2 by linarith)]
        have hFactor : ((b-a)/a)*(J+1) ≤ 9 := by
          rw [div_mul_eq_mul_div]
          apply (div_le_iff₀ ha).2
          dsimp only [a, b]
          nlinarith only [mul_nonneg hw.le (show 0 ≤ J-2 by linarith)]
        have hP : (b/a)^q ≤ (4*d)^q :=
          (pow_le_pow_left₀ (div_nonneg (ha.le.trans hab) ha.le) hRatio _).trans hFour
        have hScale : η*(J+1) ≤ wickOscConstant q d := by
          unfold η wickOscConstant
          rw [show (q:ℝ)*((b-a)/a)*(b/a)^q*(J+1) =
            ((q:ℝ)*(((b-a)/a)*(J+1))) * (b/a)^q by ring]
          exact mul_le_mul
            ((mul_le_mul_of_nonneg_left hFactor (Nat.cast_nonneg _)).trans (by linarith))
            hP (by positivity) (by positivity)
        calc
          _ ≤ (f a * η) * (J+1) :=
            mul_le_mul_of_nonneg_right (hDiff.trans hOsc) hDen.le
          _ = (η*(J+1)) * f a := by ring
          _ ≤ wickOscConstant q d * f (w*J) :=
            mul_le_mul hScale (hMono ha.le hAnchor.1) (hN _) hK

end QG.Scalar.Dynamics.Radiation
