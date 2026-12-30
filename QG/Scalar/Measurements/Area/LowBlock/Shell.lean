import QG.Scalar.Measurements.Area.LowBlock.Bands
import QG.Scalar.Measurements.Area.LowBlock.RadialSymbol

/-! A common finite polynomial approximation for the radial part of
the physical marked leg. Both scaled free momenta are retained. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Measurements.Area.LowBlock
open ScalarModel Boson Boson.Removal
open private radius scale radialTerm weightTerm weight_eq rho_mem from QG.Boson.Dyadic

set_option maxHeartbeats 1300000

variable {cut : ShearCut} {R L t : ℝ}

def relativeScale (cut : ShearCut) (L t : ℝ) (j : ℕ) : ℝ := scale cut j * t / L

def angularScale (cut : ShearCut) (L t : ℝ) (j : ℕ) : ℝ :=
  relativeScale cut L t j * Real.sqrt (Real.log (2 + scale cut j))

def retainedShells (cut : ShearCut) (L R t : ℝ) : Finset ℕ :=
  (Finset.range ⌈8*R⌉₊).filter fun j => relativeScale cut L t j ≤ 8

private theorem scale_pos (cut : ShearCut) (j : ℕ) : 0 < scale cut j := by unfold scale; positivity

private theorem retained_of_small (b : BandScale cut L R t) (j : ℕ)
    (h : relativeScale cut L t j ≤ 8) : j ∈ retainedShells cut L R t := by
  have hr := scale_pos cut j
  have hlog : Real.log (scale cut j) ≤ Real.log (8*(L/t)) := by
    apply Real.log_le_log hr
    rw [← mul_div_assoc,le_div_iff₀ b.pos]
    exact (div_le_iff₀ b.Lpos).mp h
  rw [Real.log_mul (by norm_num) (div_pos b.Lpos b.pos).ne', scale, Real.log_pow] at hlog
  have h₂ : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hj : (j : ℝ) < 8*R := by
    push_cast at hlog
    linarith [mul_le_mul_of_nonneg_left h₂
      (add_nonneg (Nat.cast_nonneg (α := ℝ) j) (Nat.cast_nonneg cut.first)),
      Nat.cast_nonneg (α := ℝ) cut.first,b.log_relative.2,b.large,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hj),h⟩

private theorem scales_in_box (b : BandScale cut L R t) {j : ℕ}
    (hj : j ∈ retainedShells cut L R t) :
    relativeScale cut L t j ∈ Icc 0 R ∧ angularScale cut L t j ∈ Icc 0 R := by
  have h := (Finset.mem_filter.mp hj).2
  have hr := scale_pos cut j
  have ha : 0 < relativeScale cut L t j := div_pos (mul_pos hr b.pos) b.Lpos
  refine ⟨⟨ha.le,h.trans (by linarith [b.large])⟩,mul_nonneg ha.le (Real.sqrt_nonneg _),?_⟩
  have hscale : scale cut j ≤ 8*(L/t) := by
    rw [← mul_div_assoc,le_div_iff₀ b.pos]
    exact (div_le_iff₀ b.Lpos).mp h
  have hs := (Real.sqrt_le_sqrt (Real.log_le_log (by positivity : 0 < 2+scale cut j)
    (add_le_add_right hscale (2 : ℝ)))).trans b.log_range
  exact (mul_le_mul h hs (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by ring)

private def scaledTriple (L t : ℝ) (x y : Space3) : Shell 3 :=
  ![L⁻¹ • (t • x), L⁻¹ • (t • (-x-y)), L⁻¹ • (t • y)]

private theorem nil_shell (b : BandScale cut L R t) {x y : Space3}
    (h : firstWindow (-x-y) ≠ 0) (j : ℕ) (hj : j ∉ retainedShells cut L R t) :
    weightTerm cut (scaledTriple L t x y) j = 0 := by
  let k := scaledTriple L t x y
  by_cases h₀ : radialTerm cut (radius k) j = 0
  · exact mul_eq_zero_of_left h₀ _
  have hi : ‖k 1‖ ≤ radius k :=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
      (Finset.single_le_sum (f := fun i => ‖k i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
  have h' := (mul_le_mul_of_nonneg_left hi (scale_pos cut j).le).trans (rho_mem cut h₀).2.le
  change scale cut j * ‖L⁻¹ • (t • (-x-y))‖ ≤ 2 at h'
  rw [norm_smul_of_nonneg (inv_nonneg.mpr b.Lpos.le),norm_smul_of_nonneg b.pos.le,
    ← div_eq_inv_mul, ← mul_div_assoc, ← mul_assoc, mul_div_right_comm] at h'
  have ha : 0 < relativeScale cut L t j := div_pos (mul_pos (scale_pos cut j) b.pos) b.Lpos
  change relativeScale cut L t j * ‖-x-y‖ ≤ 2 at h'
  exact (hj (retained_of_small b j (by
    linarith [mul_le_mul_of_nonneg_left (firstWindow_ring h).1.le ha.le]))).elim

def radialKernel (cut : ShearCut) (L t : ℝ) (x y : Space3) :=
  firstWindow (-x-y) * labWeight cut L (t • x,t • y) /
    (Real.sqrt (‖x‖ * ‖y‖ * ‖-x-y‖) * (‖x‖ + ‖y‖ + ‖-x-y‖))

private theorem scaledTriple_norm (hL : 0 < L) (ht : 0 < t) (x : Space3) :
    ‖L⁻¹ • (t • x)‖ = (t/L)*‖x‖ := by
  rw [norm_smul_of_nonneg (by positivity),norm_smul_of_nonneg ht.le]
  ring

private theorem weightTerm_symbol (b : BandScale cut L R t) (n : ℕ) (hc : cut = dyadicCut n)
    (x y : Space3) (j : ℕ) :
    firstWindow (-x-y) * weightTerm cut (scaledTriple L t x y) j /
      (Real.sqrt (‖x‖*‖y‖*‖-x-y‖) * (‖x‖+‖y‖+‖-x-y‖)) =
    radialSymbol n (relativeScale cut L t j) (angularScale cut L t j) (‖x‖^2) (‖y‖^2) (‖-x-y‖^2) := by
  have hL := b.Lpos
  have ht := b.pos
  have hr : radius (scaledTriple L t x y) = (t/L)*Real.sqrt (‖x‖^2+‖y‖^2+‖-x-y‖^2) := by
    unfold radius
    rw [Fin.sum_univ_three]
    change Real.sqrt (‖L⁻¹ • (t • x)‖^2 + ‖L⁻¹ • (t • (-x-y))‖^2 + ‖L⁻¹ • (t • y)‖^2) = _
    rw [scaledTriple_norm hL ht,scaledTriple_norm hL ht,scaledTriple_norm hL ht,
      show (t/L*‖x‖)^2 + (t/L*‖-x-y‖)^2 + (t/L*‖y‖)^2 = (t/L)^2 * (‖x‖^2+‖y‖^2+‖-x-y‖^2) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  have hρ : scale cut j * radius (scaledTriple L t x y) =
      relativeScale cut L t j * Real.sqrt (‖x‖^2+‖y‖^2+‖-x-y‖^2) := by
    rw [hr,relativeScale]; ring
  have hμ (v : Space3) : scale cut j * Real.sqrt (Real.log (2+scale cut j)) * ‖L⁻¹ • (t • v)‖ =
      angularScale cut L t j * ‖v‖ := by
    rw [scaledTriple_norm hL ht,angularScale,relativeScale]; ring
  rw [weightTerm,radialTerm,hρ,Fin.prod_univ_three]
  simp only [show scaledTriple L t x y 0 = L⁻¹ • (t • x) from rfl,
    show scaledTriple L t x y 1 = L⁻¹ • (t • (-x-y)) from rfl,
    show scaledTriple L t x y 2 = L⁻¹ • (t • y) from rfl,hμ, firstWindow,radialSymbol,Real.sqrt_sq (norm_nonneg _)]
  rw [hc]
  ring

theorem BandScale.radialKernel_sum (b : BandScale cut L R t) (n : ℕ)
    (hc : cut = dyadicCut n) (x y : Space3) :
    radialKernel cut L t x y = ∑ j ∈ retainedShells cut L R t,
      radialSymbol n (relativeScale cut L t j) (angularScale cut L t j) (‖x‖^2) (‖y‖^2) (‖-x-y‖^2) := by
  simp_rw [← weightTerm_symbol b n hc x y]
  rw [← Finset.sum_div,← Finset.mul_sum]
  by_cases hz : firstWindow (-x-y) = 0
  · simp [radialKernel,hz]
  have he : labWeight cut L (t • x,t • y) = cut.weight (scaledTriple L t x y) := by
    rw [labWeight_eq]
    simp only [scaledTriple,smul_sub,smul_neg]
  rw [radialKernel,he,weight_eq,tsum_eq_sum (s := retainedShells cut L R t) (nil_shell b hz)]

def relativeBox (R : ℝ) (x : Space3) : Prop := 1/R ≤ ‖x‖ ∧ ‖x‖ ≤ R

theorem bandBox_iff (ht : 0 < t) (R : ℝ) (x : Space3) :
    bandBox R t (t • x) ↔ relativeBox R x := by
  unfold bandBox relativeBox
  rw [norm_smul_of_nonneg ht.le, show t/R = t*(1/R) by ring, mul_comm R t,
    mul_le_mul_iff_right₀ ht,mul_le_mul_iff_right₀ ht]

private theorem square_in_range {N : ℕ} (hR : 0 < R) (hN : 4*R^2 ≤ (N : ℝ))
    (x : Space3) (hx : relativeBox R x) : ‖x‖^2 ∈ Icc (1/(N : ℝ)) (N : ℝ) := by
  have h : R^2 ≤ (N : ℝ) := by nlinarith only [hN,sq_nonneg R]
  refine ⟨?_,(pow_le_pow_left₀ (norm_nonneg _) hx.2 _).trans h⟩
  have hu := pow_le_pow_left₀ (by positivity) hx.1 2
  rw [div_pow,one_pow] at hu
  exact (div_le_div_of_nonneg_left zero_le_one (by positivity) h).trans hu

private theorem retained_card (b : BandScale cut L R t) :
    ((retainedShells cut L R t).card : ℝ) ≤ 9*R := by
  have h := Finset.card_filter_le (Finset.range ⌈8*R⌉₊)
    (fun j => relativeScale cut L t j ≤ 8)
  rw [Finset.card_range] at h
  refine (Nat.cast_le.mpr h).trans ?_
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 8*R by linarith [b.large]), b.large]

/-- Uniform retained-box approximation. The exponent and threshold
work for all laboratory scales and starting indices. -/
theorem exists_radialKernelPolynomial :
    ∃ C K : ℕ, ∀ N ≥ K, ∀ {L R t : ℝ} {n : ℕ}, BandScale (dyadicCut n) L R t →
      4*R^2 ≤ (N : ℝ) → ∃ P : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ N^C ∧
        ∀ x y : Space3, relativeBox R x → relativeBox R y →
          |MvPolynomial.eval ![‖x‖^2,‖y‖^2,‖-x-y‖^2] P -
            radialKernel (dyadicCut n) L t x y| ≤ 9*R*Real.exp (-(N : ℝ)) := by
  obtain ⟨C,K,h⟩ := exists_radialSymbolPolynomial
  refine ⟨C,K,?_⟩
  intro N hK L R t n b hN
  let cut := dyadicCut n
  let s := retainedShells cut L R t
  have hR : R ≤ (N : ℝ) := by nlinarith only [hN,b.large,sq_nonneg (R-1)]
  have hp (j : ℕ) (hj : j ∈ s) := h N hK n (relativeScale cut L t j) (angularScale cut L t j)
    (Icc_subset_Icc_right hR (scales_in_box b hj).1)
    (Icc_subset_Icc_right hR (scales_in_box b hj).2)
  choose! P hP hE using hp
  refine ⟨∑ j ∈ s, P j,MvPolynomial.totalDegree_finsetSum_le hP,?_⟩
  intro x y hx hy
  have hz : ‖-x-y‖^2 ∈ Icc 0 (N : ℝ) := by
    have hu := norm_sub_le (-x) y
    rw [norm_neg] at hu
    have hv : ‖-x-y‖ ≤ 2*R := by linarith [hx.2,hy.2]
    exact ⟨sq_nonneg _, (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans (by linarith)⟩
  rw [b.radialKernel_sum n rfl,map_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ s).trans ?_
  refine le_trans (b := ∑ _j ∈ s, Real.exp (-(N : ℝ))) (Finset.sum_le_sum ?_) ?_
  · intro j hj
    exact hE j hj ![‖x‖^2,‖y‖^2,‖-x-y‖^2] (square_in_range b.Rpos hN x hx)
      (square_in_range b.Rpos hN y hy) hz
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (retained_card b) (Real.exp_nonneg _)

end QG.Scalar.Measurements.Area.LowBlock
