import QG.Scalar.Fields.Flight.Screen.FlightFrameAccumulation

/-! Uniform expansion of the exponential on a pair of reflected
spectra. At each step the real eigenvalues are t and -t. -/

noncomputable section

namespace QG.Scalar.Fields

open QG.Scalar.Geometry (amplitudeSpace)

set_option autoImplicit false
set_option maxHeartbeats 1600000

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

theorem flight_frame_quadratures (r : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ {A : FrameOp} {t : ℝ}, ‖A‖ ≤ M → |t| ≤ M →
    ∀ (u v : ℕ → amplitudeSpace), ‖u (r+4)‖ ≤ M*l^4 → ‖v (r+4)‖ ≤ M*l^4 →
    (∀ j < r+4, ‖A (u j) - t • v j - l⁻¹ • v (j+1)‖ ≤ M*(l⁻¹)^r ∧
      ‖A (v j) - t • u j - l⁻¹ • u (j+1)‖ ≤ M*(l⁻¹)^r) →
    ∃ b d : Fin (r+4) → ℝ, (∀ j, |b j| ≤ C ∧ |d j| ≤ C) ∧
      ‖NormedSpace.exp (-A) (u 0) - ∑ j, (b j • u j.val + d j • v j.val)‖ ≤ C*(l⁻¹)^r := by
  obtain ⟨C,hC,hExp⟩ := flight_frame_accumulation r (show 1 ≤ M+M by linarith)
  refine ⟨C,hC,?_⟩
  intro l hl A t hA ht u v hu hv hStep
  let n := r+4
  have ha : ‖-A‖ ≤ M+M := by rw [ContinuousLinearMap.opNorm_neg]; linarith
  let P (j : ℕ) := (-1:ℝ)^j • (u j + v j)
  let Q (j : ℕ) := u j - v j
  have hAbs (j : ℕ) : |(-1:ℝ)^j| = 1 := by simp
  have hP : ‖P n‖ ≤ (M+M)*l^4 := by
    dsimp only [P]
    rw [norm_smul, Real.norm_eq_abs, hAbs, one_mul, add_mul]
    exact (norm_add_le _ _).trans (add_le_add hu hv)
  have hQ : ‖Q n‖ ≤ (M+M)*l^4 := by
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hu hv)
  let e (j : ℕ) := A (u j) - t • v j - l⁻¹ • v (j+1)
  let f (j : ℕ) := A (v j) - t • u j - l⁻¹ • u (j+1)
  have hP' (j : ℕ) (hj : j < n) :
      ‖(-A - (-t) • (1 : FrameOp)) (P j) - l⁻¹ • P (j+1)‖ ≤ (M+M)*(l⁻¹)^r := by
    have he : (-A - (-t) • (1 : FrameOp)) (P j) - l⁻¹ • P (j+1) =
        (-1:ℝ)^j • (-(e j + f j)) := by
      simp only [P,e,f,sub_apply,smul_apply,one_apply_eq_self,neg_apply,map_add,map_smul,pow_succ]
      module
    rw [he,norm_smul,Real.norm_eq_abs,hAbs,one_mul,norm_neg,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hStep j hj).1 (hStep j hj).2)
  have hQ' (j : ℕ) (hj : j < n) :
      ‖(-A - t • (1 : FrameOp)) (Q j) - l⁻¹ • Q (j+1)‖ ≤ (M+M)*(l⁻¹)^r := by
    have he : (-A - t • (1 : FrameOp)) (Q j) - l⁻¹ • Q (j+1) = f j - e j := by
      simp only [Q,e,f,sub_apply,smul_apply,one_apply_eq_self,neg_apply,map_sub]
      module
    rw [he,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hStep j hj).2 (hStep j hj).1)
  obtain ⟨a,ha',hp⟩ := hExp hl (-A) (-t) ha (by rw [abs_neg]; linarith) P hP hP'
  obtain ⟨b,hb,hq⟩ := hExp hl (-A) t ha (by linarith) Q hQ hQ'
  let d (j : Fin n) := a j * (-1:ℝ)^j.val
  let x (j : Fin n) := (d j + b j)/2
  let y (j : Fin n) := (d j - b j)/2
  refine ⟨x,y,fun j => ?_,?_⟩
  · have hd : |d j| ≤ C := by simp only [d,abs_mul,hAbs,mul_one]; exact ha' j
    have hd' := abs_le.mp hd
    have hb' := abs_le.mp (hb j)
    dsimp only [x,y]
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  let T := NormedSpace.exp (-A)
  have hMul : (2:ℝ) • (T (u 0) - ∑ j, (x j • u j.val + y j • v j.val)) =
      (T (P 0) - ∑ j, a j • P j.val) + (T (Q 0) - ∑ j, b j • Q j.val) := by
    have he : (2:ℝ) • (T (u 0)) = T (P 0) + T (Q 0) := by
      simp only [P,Q,pow_zero,one_smul,map_add,map_sub]
      module
    rw [smul_sub,he,Finset.smul_sum,sub_add_sub_comm,← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [x,y,d,P,Q]
    module
  have h := (norm_add_le _ _).trans (add_le_add hp hq)
  rw [← hMul,norm_smul,Real.norm_of_nonneg zero_le_two] at h
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)).mp (h.trans_eq (two_mul _).symm)

end QG.Scalar.Fields
