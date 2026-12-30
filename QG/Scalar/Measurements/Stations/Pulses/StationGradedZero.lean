import QG.Scalar.Scattering.UpperClock.Operators.FiniteCountGroup
import Mathlib.Analysis.Calculus.MeanValue

/-! Weak evolution on number tests with linear growth. -/

noncomputable section

open Set Filter
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel Scattering.FiniteCount.Action

set_option autoImplicit false

variable {H : Hilbert}

private def gradeWeight (n j : ℕ) (v : H.E) := powerMajorant n v j / n.factorial

private theorem gradeWeight_step {n : ℕ} {v w : H.E} {C u : ℝ}
    (hw : ‖w‖ ≤ C * ((n:ℝ)+1) * ‖v‖) (hu : |u| * C ≤ 1/4) (j : ℕ) :
    |u| * gradeWeight (n+1) j w ≤ ((j:ℝ)+1) * gradeWeight n (j+1) v := by
  have hs : |u| * ‖w‖ ≤ 1/4 * ((n:ℝ)+1) * ‖v‖ := calc
    _ ≤ |u| * (C * ((n:ℝ)+1) * ‖v‖) := mul_le_mul_of_nonneg_left hw (abs_nonneg _)
    _ = (|u| * C) * ((n:ℝ)+1) * ‖v‖ := by ring
    _ ≤ _ := by gcongr
  have hj : 0 < (j.factorial:ℝ) := by positivity
  have hn : 0 < (n.factorial:ℝ) := by positivity
  unfold gradeWeight powerMajorant
  rw [show n+1+j+1 = n+(j+1)+1 by omega, Nat.factorial_succ n, Nat.factorial_succ j, pow_succ]
  push_cast
  calc
    _ = (1/4:ℝ)^j * ↑(n+(j+1)+1).factorial * (|u| * ‖w‖) /
        j.factorial / (((n:ℝ)+1)*n.factorial) := by ring
    _ ≤ (1/4:ℝ)^j * ↑(n+(j+1)+1).factorial * (1/4 * ((n:ℝ)+1) * ‖v‖) /
        j.factorial / (((n:ℝ)+1)*n.factorial) := by gcongr
    _ = _ := by field_simp

/-- A weak identity can be evolved without assuming the unitary orbit
stays in any finite grade. Only the test vectors are differentiated. -/
theorem stationGradedZero (D : ℕ → Submodule ℂ H.E) (A : Module.End ℂ H.E)
    {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ n v, v ∈ D n → A v ∈ D (n+1) ∧ ‖A v‖ ≤ C * ((n:ℝ)+1) * ‖v‖)
    (f : H.E → ℝ → ℂ) (h₀ : ∀ n v, v ∈ D n → f v 0 = 0)
    (hd : ∀ n v, v ∈ D n → ∀ t, HasDerivAt (f v) (Complex.I * f (A v) t) t)
    (hb : ∀ a : ℝ, ∃ M ≥ (0:ℝ), ∀ t ∈ Icc (a-1) (a+1), ∀ n v, v ∈ D n →
      ‖f v t‖ ≤ M * ((n:ℝ)+1) * ‖v‖) :
    ∀ n v, v ∈ D n → ∀ t, f v t = 0 := by
  let Z := {t | ∀ n v, v ∈ D n → f v t = 0}
  have hclosed : IsClosed Z := by
    simp only [Z,ofPred_forall]
    exact isClosed_iInter fun n => isClosed_iInter fun v => isClosed_iInter fun hv =>
      isClosed_eq (continuous_iff_continuousAt.mpr fun t => (hd n v hv t).continuousAt)
        continuous_const
  have hopen : IsOpen Z := by
    apply Metric.isOpen_iff.mpr
    intro a ha
    obtain ⟨M,hM,hm⟩ := hb a
    let r := min 1 ((1/4)/(C+1))
    refine ⟨r,by unfold r; positivity,?_⟩
    intro b hba
    let u := b-a
    have hu : |u| < r := by simpa only [Metric.mem_ball,Real.dist_eq] using hba
    have hus : |u| * C ≤ 1/4 := calc
      _ ≤ |u| * (C+1) := by gcongr; linarith
      _ ≤ _ := (le_div_iff₀ (by positivity : 0 < C+1)).mp (hu.le.trans (min_le_right _ _))
    have hline (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : a + u*s ∈ Icc (a-1) (a+1) := by
      have h : |u*s| ≤ 1 := by
        rw [abs_mul,abs_of_nonneg hs.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans (hu.le.trans (min_le_left _ _))
      exact ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩
    have hbound (j n : ℕ) (v : H.E) (hv : v ∈ D n) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
        ‖f v (a + u*s)‖ ≤ M * gradeWeight n j v * s^j := by
      induction j generalizing n v s with
      | zero =>
        refine (hm _ (hline s hs) n v hv).trans_eq ?_
        unfold gradeWeight powerMajorant
        simp only [Nat.add_zero, Nat.factorial_succ n, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one, pow_zero, one_mul, Nat.factorial_zero, div_one, mul_one]
        have hn : 0 < (n.factorial:ℝ) := by positivity
        field_simp
      | succ j ih =>
        let g (t : ℝ) := f v (a + u*t)
        let g' (t : ℝ) := u • (Complex.I * f (A v) (a + u*t))
        have hder (t : ℝ) : HasDerivAt g (g' t) t := by
          simpa only [mul_one,Function.comp_def,g,g'] using
            (hd n v hv (a + u*t)).scomp t (((hasDerivAt_id' t).const_mul u).const_add a)
        let k := M * gradeWeight n (j+1) v
        have hk (t : ℝ) : HasDerivAt (fun x : ℝ => k * x^(j+1)) (k * (((j:ℝ)+1) * t^j)) t := by
          simpa using (((hasDerivAt_id' t).pow (j+1)).const_mul k)
        refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := g) (f' := g')
          (fun t _ => (hder t).continuousAt.continuousWithinAt)
          (fun t _ => (hder t).hasDerivWithinAt) (by simp [g,ha n v hv]) hk ?_ hs
        intro t ht
        obtain ⟨hw,hw'⟩ := hg n v hv
        dsimp only [g']
        rw [norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul]
        calc
          _ ≤ |u| * (M * gradeWeight (n+1) j (A v) * t^j) :=
            mul_le_mul_of_nonneg_left (ih (n+1) _ hw t ⟨ht.1,ht.2.le⟩) (abs_nonneg _)
          _ = M * (|u| * gradeWeight (n+1) j (A v)) * t^j := by ring
          _ ≤ M * (((j:ℝ)+1) * gradeWeight n (j+1) v) * t^j := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (gradeWeight_step hw' hus j) hM)
              (pow_nonneg ht.1 _)
          _ = _ := by unfold k; ring
    intro n v hv
    have ht : Tendsto (fun j => M * gradeWeight n j v) atTop (𝓝 0) := by
      simpa only [gradeWeight,zero_div,mul_zero] using
        ((powerMajorant_summable n v).tendsto_atTop_zero.div_const (n.factorial:ℝ)).const_mul M
    apply norm_le_zero_iff.mp
    refine le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall fun j => ?_)
    simpa only [mul_one,one_pow,u,add_sub_cancel] using hbound j n v hv 1 ⟨zero_le_one,le_rfl⟩
  have hall : Z = univ := (show IsClopen Z from ⟨hclosed,hopen⟩).eq_univ ⟨0,h₀⟩
  intro n v hv t
  exact (show t ∈ Z by rw [hall]; exact mem_univ t) n v hv

end QG.Scalar.Measurements.Stations
