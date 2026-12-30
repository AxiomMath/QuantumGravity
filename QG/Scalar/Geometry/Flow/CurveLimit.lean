import QG.Scalar.Geometry.Flow.CurveQuotient
import QG.Scalar.Geometry.Flow.QuotientLimit
import QG.Scalar.Geometry.Dirichlet.Agreement

/-! Uniform strong convergence of solution quotients for curves of initial data. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry
open ScalarModel Boson Canonical Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

universe u
variable {c : Constants}

/-- Uniform physical control of initial increments and initial quotients,
together with all-order trajectory bounds, gives a uniform strong quotient
limit on the entire signed time interval. -/
theorem HamiltonianBranch.curve_limit (H : HamiltonianBranch c) :
    ∃ r > 0, r ≤ H.radius ∧
      ∀ {ι : Type u} {T ρ L : ℝ} {M : ℕ → ℝ} {S : Set ι} {x : ℝ → ι → Amp} {u : ℝ → ι → ℝ → Amp},
        0 ≤ T → 0 < ρ → 0 ≤ L →
        (∀ i ∈ S, ∀ h : ℝ, |h| ≤ ρ → SmoothEnergy (x h i)) →
        (∀ i ∈ S, ∀ h : ℝ, |h| ≤ ρ → normAmp (x h i - x 0 i) ≤ L * |h|) →
        (∀ i ∈ S, ∀ a b : ℝ, a ≠ 0 → |a| ≤ ρ → b ≠ 0 → |b| ≤ ρ →
          normAmp (variationQuotient a (x a i) (x 0 i) -
            variationQuotient b (x b i) (x 0 i)) ≤ L * (Real.sqrt |a| + Real.sqrt |b|)) →
        (∀ i ∈ S, ∀ h : ℝ, |h| ≤ ρ → solves r H.gradient.grad (x h i) (u h i) T) →
        (∀ i ∈ S, ∀ h : ℝ, |h| ≤ ρ → ∀ t, |t| ≤ T → ∀ m, xNorm m (u h i t) ≤ M m) →
        ∃ v : ι × ℝ → Amp, (∀ p ∈ S ×ˢ Icc (-T) T, SmoothEnergy (v p)) ∧
          ∀ m, TendstoUniformlyOn
            (fun h (p : ι × ℝ) => coordinates m (variationQuotient h (u h p.1 p.2) (u 0 p.1 p.2)))
            (coordinates m ∘ v) (𝓝[≠] 0) (S ×ˢ Icc (-T) T) := by
  obtain ⟨r, hr, hrH, hcurve⟩ := HamiltonianBranch.curve_quotient.{u} H
  refine ⟨r, hr, hrH, ?_⟩
  intro ι T ρ L M S x u hT hρ hL hX hdata hinit hsolves hbounded
  let B := max L (max (M 3) (M 8))
  have hLB : L ≤ B := le_max_left _ _
  have hB : 0 ≤ B := hL.trans hLB
  have hM (m : ℕ) (hm : m ∈ ({3, 8} : Finset ℕ)) : M m ≤ B := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact (le_max_left (M 3) (M 8)).trans (le_max_right _ _)
    · exact (le_max_right (M 3) (M 8)).trans (le_max_right _ _)
  obtain ⟨C, hC, hweak⟩ := hcurve (L := B) hT hρ hB hX
    (fun i hi h hh => (hdata i hi h hh).trans (mul_le_mul_of_nonneg_right hLB (abs_nonneg _)))
    (fun i hi a b ha hρa hb hρb => (hinit i hi a b ha hρa hb hρb).trans
      (mul_le_mul_of_nonneg_right hLB (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
    hsolves (fun i hi h hh t ht m hm => (hbounded i hi h hh t ht m).trans (hM m hm))
  let q (h : ℝ) (p : ι × ℝ) := variationQuotient h (u h p.1 p.2) (u 0 p.1 p.2)
  have hzero : |(0 : ℝ)| ≤ ρ := by simpa only [abs_zero] using hρ.le
  refine strong_quotient_limit (S := S ×ˢ Icc (-T) T) (q := q) hρ hC ?_ ?_ ?_
  · intro h _ hh p hp m
    exact variationQuotient_X h (((hsolves p.1 hp.1 h hh).2 p.2 hp.2).2.1 m)
      (((hsolves p.1 hp.1 0 hzero).2 p.2 hp.2).2.1 m)
  · intro a b ha hρa hb hρb p hp
    exact hweak p.1 hp.1 a b (abs_pos.mp ha) hρa (abs_pos.mp hb) hρb p.2 (abs_le.mpr hp.2)
  · intro m
    let D := 2 * |M m| + 1
    have hD : 0 < D := by dsimp only [D]; positivity
    refine ⟨D, hD, ?_⟩
    intro h hh hρh p hp
    have ht : |p.2| ≤ T := abs_le.mpr hp.2
    have hu := ((hsolves p.1 hp.1 h hρh).2 p.2 hp.2).2.1 m
    have h₀ := ((hsolves p.1 hp.1 0 hzero).2 p.2 hp.2).2.1 m
    have hdiff : xNorm m (u h p.1 p.2 - u 0 p.1 p.2) ≤ D := by
      calc
        _ ≤ xNorm m (u h p.1 p.2) + xNorm m (u 0 p.1 p.2) := xNorm_sub_le_add hu h₀
        _ ≤ M m + M m := add_le_add (hbounded p.1 hp.1 h hρh p.2 ht m)
          (hbounded p.1 hp.1 0 hzero p.2 ht m)
        _ ≤ D := by dsimp only [D]; linarith [le_abs_self (M m)]
    dsimp only [q, variationQuotient]
    rw [xNorm_smul _ (x_sub hu h₀), abs_inv, div_eq_mul_inv, mul_comm D]
    exact mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hh.le)

end QG.Scalar.Geometry
