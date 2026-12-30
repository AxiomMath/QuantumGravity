import QG.Scalar.Laboratory.Newton.Probes.NewtonHitPartition
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSlice

/-! Finite operator-norm approximations to spectral rays across a clipped creation. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Removal

open private thresholdKernel from QG.Scalar.Laboratory.Newton.Probes.NewtonHitSlice

set_option autoImplicit false

private theorem hit_constant_threshold_kernel {V : Set Space3} {h : Space3 → ℝ}
    {f : Amp} (hs : ∀ᵐ p ∂volume, p ∉ V → f p = 0) {a : ℝ} (ha : ∀ p ∈ V, h p = a)
    (t : ℝ) : thresholdKernel h f (fun _ : Fin 1 => f) (fun _ => a) t =ᵐ[dm 1] 0 := by
  let p (x : Modes 1) := x.1 0
  have hp : Measure.QuasiMeasurePreserving p (dm 1) volume :=
    (volume_preserving_funUnique (Fin 1) Space3).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure (Spins 1))))
  filter_upwards [hp.ae hs] with x hx
  by_cases hV : x.1 0 ∈ V
  · simp only [thresholdKernel, Fin.sum_univ_one, ha _ hV, sub_self, Pi.zero_apply]
  · have hZero : relativeEntry_countProbe f 0 x = 0 := by
      simp only [relativeEntry_countProbe, show f (x.1 0) = 0 from hx hV, Pi.zero_apply, map_zero, mul_zero]
    simp only [thresholdKernel, hZero, Fin.sum_univ_one, ite_self, sub_zero, Pi.zero_apply]

/-- Lower spectral rays on the output of a clipped creation can be moved
to its input up to uniformly small operator-norm error. Every creation in
the finite sum has its amplitude supported in the original band. -/
theorem newton_hit_raise {V : Set Space3} (A : ShellObservable ℝ) (h : Space3 → ℝ) (hh : Measurable h)
    (hA : ∀ n (p : Shell 1) (q : Shell n), A.value (1+n) (Fin.append p q) = h (p 0) + A.value n q)
    (hV : (∃ a, ∀ k ∈ V, h k = a) ∨ ∀ t : ℝ, ∀ᵐ k ∂volume, k ∈ V → h k ≠ t)
    (n : ℕ) {f : Amp} (hf : Amplitude f) (hs : ∀ᵐ p ∂volume, p ∉ V → f p = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (u : Fin d → Amp) (hu : ∀ i, Amplitude (u i)) (a : Fin d → ℝ),
      (∀ i, ∀ᵐ p ∂volume, p ∉ V → u i p = 0) ∧ ∀ s : ℝ,
        let M := fun t => (A.spectral completedSectors).P (Iic t)
        ‖M s * (newtonHitLower n hf).adjoint - ∑ i, (newtonHitLower n (hu i)).adjoint * M (s - a i)‖ ≤ ε := by
  let C : ℝ := ∑ k ∈ Finset.range n, Real.sqrt ((k : ℝ) + 1)
  let δ := ε / (C+1)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hDen : 0 < C+1 := by positivity
  have hδ : 0 < δ := div_pos hε hDen
  have hBudget : C * δ ≤ ε := by
    change C * (ε / (C+1)) ≤ ε
    rw [← mul_div_assoc, div_le_iff₀ hDen]
    nlinarith only [hε]
  obtain ⟨d,u,hu,hsu,a,hApprox⟩ :
      ∃ (d : ℕ) (u : Fin d → Amp), (∀ i, Amplitude (u i)) ∧
        (∀ i, ∀ᵐ k ∂volume, k ∉ V → u i k = 0) ∧ ∃ a : Fin d → ℝ,
        ∀ t, MemLp (thresholdKernel h f u a t) 2 (dm 1) ∧
          (∫ x, ‖thresholdKernel h f u a t x‖ ^ 2 ∂dm 1) ≤ δ ^ 2 := by
    rcases hV with ⟨a,ha⟩ | hNoAtom
    · refine ⟨1, fun _ => f, fun _ => hf, fun _ => hs, fun _ => a, ?_⟩
      intro t
      have hZero := hit_constant_threshold_kernel hs ha t
      refine ⟨(MemLp.zero' : MemLp (0 : Modes 1 → ℂ) 2 (dm 1)).ae_eq hZero.symm, ?_⟩
      calc
        _ = ∫ x : Modes 1, ‖(0 : ℂ)‖ ^ 2 ∂dm 1 := by
          exact integral_congr_ae (hZero.mono fun _ hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)
        _ ≤ δ ^ 2 := by simpa using sq_nonneg δ
    · exact newton_hit_threshold_partition h hh f hf hs hNoAtom δ hδ
  refine ⟨d,u,hu,a,hsu,?_⟩
  intro s M
  let D := newtonHitLower n hf * M s - ∑ i, M (s-a i) * newtonHitLower n (hu i)
  have hLow : ‖D‖ ≤ C * δ := newton_hit_threshold_lower A h hA hh f hf u hu a δ hδ.le hApprox n s
  have hAdj (t : ℝ) : (M t).adjoint = M t :=
    ((A.spectral completedSectors).symm _ measurableSet_Iic).adjoint_eq
  have hMul (X Y : Op completedHilbert) : (X * Y).adjoint = Y.adjoint * X.adjoint :=
    ContinuousLinearMap.adjoint_comp X Y
  calc
    _ = ‖D.adjoint‖ := by
      simp only [D, map_sub, map_sum, hMul, hAdj]
    _ = ‖D‖ := ContinuousLinearMap.adjoint.norm_map D
    _ ≤ ε := hLow.trans hBudget

end QG.Scalar.Laboratory
