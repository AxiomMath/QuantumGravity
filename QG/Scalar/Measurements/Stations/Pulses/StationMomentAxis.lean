import QG.Scalar.Measurements.Stations.Pulses.StationGradedCore
import QG.Scalar.Measurements.Stations.Pulses.StationMomentGrade
import QG.Scalar.Measurements.Stations.Pulses.StationMomentBracket

/-! Real quadrature combinations on the joint number core. -/

noncomputable section
open scoped Classical Matrix

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationFlags QG.Spectral QG.Recognition

set_option autoImplicit false

variable {ι : Type} [Fintype ι] {H : Hilbert}

def stationMomentAxis (R : ι × Bool → Module.End ℂ H.E) (a : ι × Bool → ℝ) :
    Module.End ℂ H.E := ∑ i, (a i : ℂ) • R i

private theorem stationMomentAxis_apply (R : ι × Bool → Module.End ℂ H.E)
    (a : ι × Bool → ℝ) (v : H.E) :
    stationMomentAxis R a v = ∑ i, (a i : ℂ) • R i v := by
  simp only [stationMomentAxis, LinearMap.sum_apply, LinearMap.smul_apply]

private theorem stationMomentAxis_mem_grade (T : Columns H (ι → ℕ))
    (R : ι × Bool → Module.End ℂ H.E) (h : StationMomentLadder (fun n => T.V n) R)
    (a : ι × Bool → ℝ) {m : ℕ} {v : H.E} (hv : v ∈ stationMomentGrade T m) :
    stationMomentAxis R a v ∈ stationMomentGrade T (m+1) := by
  rw [stationMomentAxis_apply]
  exact (stationMomentGrade T (m+1)).sum_mem fun i _ =>
    (stationMomentGrade T (m+1)).smul_mem _ ((stationMomentGrade_bounds T R h).2.2 i m v hv).1

theorem stationMomentAxis_bound (T : Columns H (ι → ℕ))
    (R : ι × Bool → Module.End ℂ H.E) (h : StationMomentLadder (fun n => T.V n) R)
    (a : ι × Bool → ℝ) (n : ℕ) (v : H.E) (hv : v ∈ stationMomentGrade T (2*n)) :
    ‖stationMomentAxis R a v‖ ≤ (4 * ∑ i, |a i|)*((n:ℝ)+1)*‖v‖ := by
  have hsqrt : Real.sqrt (((2*n : ℕ) : ℝ)+1) ≤ (n:ℝ)+1 := by
    apply (Real.sqrt_le_left (by positivity)).2
    push_cast
    nlinarith [sq_nonneg (n:ℝ)]
  have hstep (i : ι × Bool) : ‖R i v‖ ≤ (4*((n:ℝ)+1))*‖v‖ := by
    refine ((stationMomentGrade_bounds T R h).2.2 i (2*n) v hv).2.trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith only [hsqrt, Nat.cast_nonneg (α := ℝ) n]
  rw [stationMomentAxis_apply]
  calc
    _ ≤ ∑ i, ‖(a i : ℂ) • R i v‖ := norm_sum_le _ _
    _ ≤ ∑ i, |a i| * ((4*((n:ℝ)+1))*‖v‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hstep i) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem stationMomentAxis_core (T : Columns H (ι → ℕ))
    (R : ι × Bool → Module.End ℂ H.E)
    (h : StationMomentLadder (fun n => T.V n) R)
    (a : ι × Bool → ℝ) (G : Spectrum H) :
    let E := stationMomentCore (fun n => T.V n)
    (∀ v ∈ E, Graph G.operator v (stationMomentAxis R a v)) →
    IsGraphCore G.operator (E : Set H.E) := by
  let E := stationMomentCore (fun n => T.V n)
  obtain ⟨hmono, hcore, _⟩ := stationMomentGrade_bounds T R h
  have hd : Dense (E : Set H.E) := by
    apply T.total.mono
    exact Submodule.span_le.mpr (by
      intro v hv
      obtain ⟨n, z, rfl⟩ := Set.mem_iUnion.mp hv
      exact Submodule.subset_span ⟨(n,z), rfl⟩)
  have he (v : H.E) : v ∈ E ↔ ∃ n, v ∈ stationMomentGrade T (2*n) := by
    rw [hcore v]
    refine ⟨?_, fun ⟨n, hn⟩ => ⟨2*n, hn⟩⟩
    rintro ⟨n, hn⟩
    exact ⟨n, hmono (show n ≤ 2*n by omega) hn⟩
  change (∀ v ∈ E, Graph G.operator v (stationMomentAxis R a v)) →
    IsGraphCore G.operator (E : Set H.E)
  intro ha
  refine stationGradedCore (fun n => stationMomentGrade T (2*n)) E
    (stationMomentAxis R a) G hd he ha (C := 4 * ∑ i, |a i|) ?_
  intro n v hv
  refine ⟨hmono (show 2*n+1 ≤ 2*(n+1) by omega) (stationMomentAxis_mem_grade T R h a hv),
    stationMomentAxis_bound T R h a n v hv⟩

theorem stationMomentAxis_commute (T : Columns H (ι → ℕ))
    (R : ι × Bool → Module.End ℂ H.E)
    (h : StationMomentLadder (fun n => T.V n) R)
    (M : Matrix (ι × Bool) (ι × Bool) ℝ) (hM : Mᵀ = M) (a : ι × Bool → ℝ) :
    let E := stationMomentCore (fun n => T.V n)
    let K := (-4:ℝ) • (M * symplecticMatrix ι)
    let A := stationMomentRaw R M
    ∀ v ∈ E, stationMomentAxis R a v ∈ E ∧
      A (stationMomentAxis R a v) =
        stationMomentAxis R a (A v) - Complex.I • stationMomentAxis R (K *ᵥ a) v := by
  let E := stationMomentCore (fun n => T.V n)
  let C := M * symplecticMatrix ι
  let K := (-4:ℝ) • C
  let A := stationMomentRaw R M
  change ∀ v ∈ E, stationMomentAxis R a v ∈ E ∧
    A (stationMomentAxis R a v) =
      stationMomentAxis R a (A v) - Complex.I • stationMomentAxis R (K *ᵥ a) v
  obtain ⟨_, hcore, hstep⟩ := stationMomentGrade_bounds T R h
  have hinv (i : ι × Bool) (u : H.E) (hu : u ∈ E) : R i u ∈ E := by
    obtain ⟨m, hm⟩ := (hcore u).mp hu
    exact (hcore _).mpr ⟨m+1, (hstep i m u hm).1⟩
  intro v hv
  have hb (j : ι × Bool) : A (R j v) - R j (A v) =
      (4*Complex.I) • (∑ i, (C i j : ℂ) • R i v) :=
    (stationMomentBracket h hinv M M hM hM v hv).1 j
  have hcollect :
      (∑ j, (a j : ℂ) • ((4*Complex.I) • (∑ i, (C i j : ℂ) • R i v))) =
        (-Complex.I) • stationMomentAxis R (K *ᵥ a) v := by
    calc
      _ = ∑ i, ∑ j, ((4*Complex.I) * (C i j : ℂ) * (a j : ℂ)) • R i v := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        congr 1
        ring
      _ = _ := by
        simp only [stationMomentAxis_apply, K, Matrix.mulVec_apply_eq_sum, Matrix.smul_apply,
          smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.ofReal_ofNat, Finset.sum_smul, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        congr 1
        ring
  refine ⟨?_, ?_⟩
  · rw [stationMomentAxis_apply]
    exact E.sum_mem fun i _ => E.smul_mem _ (hinv i v hv)
  · have hd : A (stationMomentAxis R a v) - stationMomentAxis R a (A v) =
        (-Complex.I) • stationMomentAxis R (K *ᵥ a) v := by
      calc
        _ = ∑ j, (a j : ℂ) • (A (R j v) - R j (A v)) := by
          simp only [stationMomentAxis_apply, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
        _ = _ := by simp only [hb, hcollect]
    exact (sub_eq_iff_eq_add.mp hd).trans (by rw [neg_smul, sub_eq_add_neg, add_comm])

end QG.Scalar.Measurements.Stations
