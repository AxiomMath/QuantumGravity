import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The occupation summation of Volume III's fourth-root Wick estimate. -/

noncomputable section

open Finset

namespace QG.Scalar.Laboratory

private def wickLegSq (b : ℕ → ℝ) (u r : ℕ) : ℝ :=
  ((u+r).choose r : ℝ) * b (u+r)^2

private def wickLeg (b : ℕ → ℝ) (u r : ℕ) : ℝ :=
  Real.sqrt ((u+r).choose r : ℝ) * b (u+r)

private theorem wickLeg_sq (b : ℕ → ℝ) (u r : ℕ) :
    wickLeg b u r ^ 2 = wickLegSq b u r := by
  rw [wickLeg, wickLegSq, mul_pow, Real.sq_sqrt (by positivity)]

/-- The literal binomial sector bound, summing all contraction orders
for each pair of unpaired degrees. -/
def areaEnclosureWickSectorBound (b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ uv ∈ antidiagonal k, Real.sqrt (k.choose uv.1 : ℝ) *
    ∑' r, (Real.sqrt ((uv.1+r).choose r : ℝ) * b (uv.1+r)) *
      (Real.sqrt ((uv.2+r).choose r : ℝ) * b (uv.2+r))

theorem areaEnclosureWickSectorBound_nonneg {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (k : ℕ) :
    0 ≤ areaEnclosureWickSectorBound b k :=
  sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun _ =>
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hb _)) (mul_nonneg (Real.sqrt_nonneg _) (hb _)))

/-- The exact factorial weight from expanding the sector with unpaired
degrees `u,v` and contraction order `r`. -/
theorem areaEnclosureWickCoefficient_factorial (u v r : ℕ) :
    Real.sqrt ((u+v).choose u : ℝ) *
      (Real.sqrt ((u+r).choose r : ℝ) * Real.sqrt ((v+r).choose r : ℝ)) =
        Real.sqrt (((u+v).factorial : ℝ) * (u+r).factorial * (v+r).factorial) /
          ((u.factorial : ℝ) * v.factorial * r.factorial) := by
  have hChoose (i j : ℕ) :
      ((i+j).choose j : ℝ) = ((i+j).factorial : ℝ) / (i.factorial * (j.factorial : ℝ)) := by
    apply (eq_div_iff (by positivity)).mpr
    rw [← mul_assoc]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have hOuter : ((u+v).choose u : ℝ) = ((u+v).factorial : ℝ) / (u.factorial * (v.factorial : ℝ)) := by
    rw [Nat.add_comm u v, hChoose, mul_comm (v.factorial : ℝ)]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hOuter, hChoose u r, hChoose v r]
  field_simp

private theorem wickWeightedAntidiagonal (b : ℕ → ℝ) (n : ℕ) :
    (∑ ur ∈ antidiagonal n, (2 : ℝ)^ur.1 * wickLegSq b ur.1 ur.2) = (3 : ℝ)^n * b n^2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ u ∈ range (n+1), ((2 : ℝ)^u * (n.choose u : ℝ)) * b n^2 := by
      apply sum_congr rfl
      intro u hu
      have hle : u ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hu)
      rw [wickLegSq, Nat.add_sub_of_le hle, Nat.choose_symm hle, mul_assoc]
    _ = _ := by
      rw [← sum_mul]
      congr 1
      simpa only [one_pow, mul_one, show (2 : ℝ) + 1 = 3 by norm_num] using
        (add_pow (2 : ℝ) 1 n).symm

private theorem wickWeightedSum {b : ℕ → ℝ} (hBudget : Summable (fun n => (3 : ℝ)^n * b n^2)) :
    (∀ u, Summable (wickLegSq b u)) ∧
      Summable (fun u => (2 : ℝ)^u * ∑' r, wickLegSq b u r) ∧
      (∑' u, (2 : ℝ)^u * ∑' r, wickLegSq b u r) = ∑' n, (3 : ℝ)^n * b n^2 := by
  let F (ur : ℕ × ℕ) := (2 : ℝ)^ur.1 * wickLegSq b ur.1 ur.2
  let G (x : Σ n : ℕ, antidiagonal n) := F x.2
  have hF₀ (ur : ℕ × ℕ) : 0 ≤ F ur := by unfold F wickLegSq; positivity
  have hFin (n : ℕ) : (∑' x : antidiagonal n, G ⟨n,x⟩) = (3 : ℝ)^n * b n^2 := by
    rw [tsum_fintype]
    change (∑ x : antidiagonal n, F x.val) = _
    rw [Finset.sum_coe_sort]
    exact wickWeightedAntidiagonal b n
  have hGroups : Summable (fun n => ∑' x : antidiagonal n, G ⟨n,x⟩) := by
    simpa only [hFin] using hBudget
  have hG : Summable G := (summable_sigma_of_nonneg (f := G) (fun x => hF₀ x.2)).mpr
    ⟨fun _ => Summable.of_finite, hGroups⟩
  let e : (Σ n : ℕ, antidiagonal n) ≃ ℕ × ℕ := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hF : Summable F := (e.summable_iff (f := F)).mp (show Summable (F ∘ e) from hG)
  have hRows (u : ℕ) : Summable (wickLegSq b u) := by
    exact (summable_mul_left_iff (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))).mp (hF.prod_factor u)
  have hProd (u : ℕ) : (∑' r, F (u,r)) = (2 : ℝ)^u * ∑' r, wickLegSq b u r := by
    exact (hRows u).tsum_mul_left ((2 : ℝ)^u)
  refine ⟨hRows, by simpa only [hProd] using hF.prod, ?_⟩
  calc
    _ = ∑' u, ∑' r, F (u,r) := tsum_congr (fun u => (hProd u).symm)
    _ = ∑' ur, F ur := hF.tsum_prod.symm
    _ = ∑' x, G x := (e.tsum_eq F).symm
    _ = ∑' n, ∑' x : antidiagonal n, G ⟨n,x⟩ := hG.tsum_sigma
    _ = _ := tsum_congr hFin

/-- The exact binomial regrouping in the weighted occupation sum. Both
the individual rows and the outer series are summable. -/
theorem areaEnclosureWickWeightedSum {b : ℕ → ℝ}
    (hBudget : Summable (fun n => (3 : ℝ)^n * b n^2)) :
    (∀ u, Summable (fun r => ((u+r).choose r : ℝ) * b (u+r)^2)) ∧
      Summable (fun u => (2 : ℝ)^u * ∑' r, ((u+r).choose r : ℝ) * b (u+r)^2) ∧
      (∑' u, (2 : ℝ)^u * ∑' r, ((u+r).choose r : ℝ) * b (u+r)^2) =
        ∑' n, (3 : ℝ)^n * b n^2 :=
  wickWeightedSum hBudget

private theorem nonnegative_cauchy_schwarz {f g : ℕ → ℝ} (hf₀ : ∀ n, 0 ≤ f n)
    (hg₀ : ∀ n, 0 ≤ g n) (hf : Summable (fun n => f n^2)) (hg : Summable (fun n => g n^2)) :
    Summable (fun n => f n*g n) ∧
      (∑' n, f n*g n) ≤ Real.sqrt (∑' n, f n^2) * Real.sqrt (∑' n, g n^2) := by
  have hFin (s : Finset ℕ) :
      (∑ n ∈ s, f n*g n) ≤ Real.sqrt (∑' n, f n^2) * Real.sqrt (∑' n, g n^2) :=
    (Real.sum_mul_le_sqrt_mul_sqrt s f g).trans
      (mul_le_mul (Real.sqrt_le_sqrt (hf.sum_le_tsum s (fun _ _ => sq_nonneg _)))
        (Real.sqrt_le_sqrt (hg.sum_le_tsum s (fun _ _ => sq_nonneg _)))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h : Summable (fun n => f n*g n) :=
    summable_of_sum_le (fun n => mul_nonneg (hf₀ n) (hg₀ n)) hFin
  exact ⟨h, h.tsum_le_of_sum_le hFin⟩

private theorem wickContractionSum {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (hRows : ∀ u, Summable (wickLegSq b u)) (u v : ℕ) :
    Summable (fun r => wickLeg b u r * wickLeg b v r) ∧
      (∑' r, wickLeg b u r * wickLeg b v r) ≤
        Real.sqrt (∑' r, wickLegSq b u r) * Real.sqrt (∑' r, wickLegSq b v r) := by
  have h₀ (u r : ℕ) : 0 ≤ wickLeg b u r := mul_nonneg (Real.sqrt_nonneg _) (hb _)
  have h₂ (u : ℕ) : Summable (fun r => wickLeg b u r ^ 2) := by
    simpa only [wickLeg_sq] using hRows u
  simpa only [wickLeg_sq] using nonnegative_cauchy_schwarz (h₀ u) (h₀ v) (h₂ u) (h₂ v)

/-- Each infinite contraction series in the exact sector bound converges
absolutely under the fourth-root occupation budget. -/
theorem areaEnclosureWickContraction_summable {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (hBudget : Summable (fun n => (3 : ℝ)^n * b n^2)) (u v : ℕ) :
    Summable (fun r => Real.sqrt ((u+r).choose r : ℝ) * b (u+r) *
      (Real.sqrt ((v+r).choose r : ℝ) * b (v+r))) :=
  (wickContractionSum hb (wickWeightedSum hBudget).1 u v).1

private theorem wickPascalWeight (k : ℕ) :
    (∑ uv ∈ antidiagonal k, (k.choose uv.1 : ℝ)) = (2 : ℝ)^k := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact_mod_cast Nat.sum_range_choose k

private theorem wickSector_sq_le {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (hRows : ∀ u, Summable (wickLegSq b u)) (k : ℕ) :
    areaEnclosureWickSectorBound b k ^ 2 ≤
      ∑ uv ∈ antidiagonal k, ((2 : ℝ)^uv.1 * ∑' r, wickLegSq b uv.1 r) *
        ((2 : ℝ)^uv.2 * ∑' r, wickLegSq b uv.2 r) := by
  let A (u : ℕ) := ∑' r, wickLegSq b u r
  let x (uv : ℕ × ℕ) := Real.sqrt (k.choose uv.1 : ℝ)
  let y (uv : ℕ × ℕ) := Real.sqrt (A uv.1) * Real.sqrt (A uv.2)
  have hA₀ (u : ℕ) : 0 ≤ A u := tsum_nonneg (fun _ => by unfold wickLegSq; positivity)
  have hCS : areaEnclosureWickSectorBound b k ≤ ∑ uv ∈ antidiagonal k, x uv * y uv :=
    sum_le_sum fun uv _ => mul_le_mul_of_nonneg_left
      (wickContractionSum hb hRows uv.1 uv.2).2 (Real.sqrt_nonneg _)
  calc
    _ ≤ (∑ uv ∈ antidiagonal k, x uv * y uv)^2 :=
      (sq_le_sq₀ (areaEnclosureWickSectorBound_nonneg hb k) (sum_nonneg fun _ _ => by
        unfold x y; positivity)).mpr hCS
    _ ≤ (∑ uv ∈ antidiagonal k, x uv ^ 2) * ∑ uv ∈ antidiagonal k, y uv ^ 2 :=
      sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (2 : ℝ)^k * ∑ uv ∈ antidiagonal k, A uv.1 * A uv.2 := by
      simp only [x, y, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (hA₀ _),
        wickPascalWeight]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl (fun uv huv => ?_)
      change (2 : ℝ)^k * (A uv.1 * A uv.2) = ((2 : ℝ)^uv.1 * A uv.1) * ((2 : ℝ)^uv.2 * A uv.2)
      rw [← Finset.mem_antidiagonal.mp huv, pow_add]
      ring

/-- The full Fock occupation estimate from the sector inequality. The
right hand side is the square of the Fock norm with per-leg weight √3
absorbed into the squared sector coefficients. -/
theorem areaEnclosureWickFourthCount {b d : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hd : ∀ k, 0 ≤ d k)
    (hBudget : Summable (fun n => (3 : ℝ)^n * b n^2))
    (hSector : ∀ k, d k ≤ areaEnclosureWickSectorBound b k) :
    Summable (fun k => d k^2) ∧ Real.sqrt (∑' k, d k^2) ≤ ∑' n, (3 : ℝ)^n * b n^2 := by
  obtain ⟨hRows, hWeighted, hSum⟩ := wickWeightedSum hBudget
  let a (u : ℕ) := (2 : ℝ)^u * ∑' r, wickLegSq b u r
  let C (k : ℕ) := ∑ uv ∈ antidiagonal k, a uv.1 * a uv.2
  have ha : Summable a := hWeighted
  have hProd : Summable (fun uv : ℕ × ℕ => a uv.1 * a uv.2) := ha.mul_of_nonneg ha
    (fun u => mul_nonneg (by positivity) (tsum_nonneg (fun _ => by unfold wickLegSq; positivity)))
    (fun u => mul_nonneg (by positivity) (tsum_nonneg (fun _ => by unfold wickLegSq; positivity)))
  have hC : Summable C := summable_sum_mul_antidiagonal_of_summable_mul hProd
  have hSq (k : ℕ) : d k^2 ≤ C k :=
    ((sq_le_sq₀ (hd k) (areaEnclosureWickSectorBound_nonneg hb k)).mpr (hSector k)).trans
      (wickSector_sq_le hb hRows k)
  have hD : Summable (fun k => d k^2) := hC.of_nonneg_of_le (fun _ => sq_nonneg _) hSq
  refine ⟨hD, ?_⟩
  have hCsum : (∑' k, C k) = (∑' n, (3 : ℝ)^n * b n^2)^2 := by
    rw [← ha.tsum_mul_tsum_eq_tsum_sum_antidiagonal ha hProd,
      show (∑' u, a u) = ∑' n, (3 : ℝ)^n * b n^2 from hSum, pow_two]
  have hBudget₀ : 0 ≤ ∑' n, (3 : ℝ)^n * b n^2 := tsum_nonneg (fun _ => by positivity)
  calc
    _ ≤ Real.sqrt (∑' k, C k) := Real.sqrt_le_sqrt (hD.tsum_le_tsum hSq hC)
    _ = _ := by rw [hCsum, Real.sqrt_sq hBudget₀]

end QG.Scalar.Laboratory
