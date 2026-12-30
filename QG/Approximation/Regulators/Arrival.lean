import QG.Approximation.Regulators.Benchmark

/-! Apply the matrix fit at the start of each visit, using the permanent phase at its exact ground, then charge the whole added block before choosing its divided errors. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {c : Constants} {P : WeightedAxes} {A : Counts} {L : Bands}
    {a b J h : ℕ} {D : GraphConstants (L.input A).r}
    {V M : AtCounts a b A} {F E : Box a b → Spectrum (oscillatorSpace (A.g+A.s))}

namespace Demand

variable (t : Demand)

def spend (i : ℕ) := Cutoffs.dyadic (i+3) * t.ε

def total (i : ℕ) := (1/2 - Cutoffs.dyadic (i+2)) * t.ε

theorem spend_pos (i : ℕ) : 0 < t.spend i := mul_pos (dyadic_pos _) t.accuracy

theorem first (i : ℕ) : t.ε / 4 ≤ t.total i := by
  have hb : Cutoffs.dyadic (i+2) ≤ Cutoffs.dyadic 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  norm_num [Cutoffs.dyadic] at hb
  unfold total Cutoffs.dyadic
  linarith only [mul_le_mul_of_nonneg_right hb t.accuracy.le]

theorem succ (i : ℕ) : t.spend i + t.total i = t.total (i+1) := by
  unfold total spend Cutoffs.dyadic
  rw [show i+1+2 = i+3 by omega,show i+3 = i+2+1 by omega,pow_succ]
  ring

theorem last (i : ℕ) : t.ε / 8 + t.total i ≤ t.ε := by
  unfold total
  linarith only [t.accuracy,mul_pos (dyadic_pos (i+2)) t.accuracy]

end Demand

def laterTest (r : Reference c.quantum (coordinates (A.g+A.s))) (t : Demand)
    (i : ℕ) (T W : CoreOp (A.g+A.s)) :=
  Pays r t.toWordTest W T (t.spend i) ∧
    Pays r (largeTest (i+1)) W T (Cutoffs.dyadic (i+1) / 2)

def wordTests (L : Bands) (c : Constants) (t : Counts → Demand) : BlockTests where
  first s T := L.Approx c s (t (counts s)).toWordTest T ((t (counts s)).ε / 4)
  later i s := laterTest (A := counts s) ((L.permanent c).ref s) (t (counts s)) i

theorem Bands.arrival (L : Bands) (c : Constants) (P : WeightedAxes) (t : Counts → Demand)
    (i J : ℕ) (he : Even J) :
    Replaceable c.hbar (Counts.visit i) (fun M =>
      (L.permanent c).Valid (Counts.visit i) M ∧ (wordTests L c t).Fresh c i J M) := by
  let A := Counts.visit i
  let u := t A
  let h := u.k+u.m+1
  have hh : 1 ≤ h := by unfold h; omega
  have hε := div_pos u.accuracy (by norm_num : (0:ℝ) < 8)
  apply L.newest c _ i J hh (Nat.le_succ (u.k+u.m)) u.pos u.radius
    (S := 1) zero_le_one (ρ := 1) zero_lt_one hε
  intro K V M _ hM D hd hj _
  obtain ⟨_,_,F,E,_,_,_,hfit,hc⟩ := hM
  filter_upwards [hfit.control.pairs L he hd hj (D := D) le_rfl u.toWordTest hε] with μ hp
  intro θ e hy
  obtain ⟨W,hw,hb,hw',hv⟩ := hfit.sees hh P θ
  refine ⟨_,hfit.benchmark θ,fun O ho => ?_⟩
  have hcmp : Charge c.quantum (coordinates (A.g+A.s)) u.toWordTest (outcome W)
      ⟨L.κ A,addSpectrum (F θ) (-L.κ A),(L.input A).vectorAt c (boxParameters θ)⟩
        (u.ε/8) := by
    refine ⟨?_,?_⟩
    · simp only [outcome,hb,A,sub_self,abs_zero]
      exact hε.le
    simp only [outcome,hw',hv]
    exact MixedCost.of_comparison hε.le (hc θ)
  exact ((hp θ e hy O W ho hw).trans hcmp).mono
    (show u.ε/8+u.ε/8 ≤ u.ε/4 by linarith)

end QG.Approximation
