import QG.Approximation.Symbols.Shrink
import QG.Approximation.Symbols.ChannelOps

/-! Fourier additions scaled in the real test spaces. One parameter choice works simultaneously for all entries of the finite lists. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Geometry

variable {X : Type} {g s K : ℕ} {R : ℝ}

def dilateTest (K : ℕ) (R : ℝ) : Test →L[ℝ] Test :=
  synthesize.comp ((dilateSpectrum K R).comp analyze)

theorem dilateTest_apply (hR : 0 < R) (f : Test) (k : Space3) :
    analyze (dilateTest K R f) k = (R⁻¹^K) • analyze f (R⁻¹ • k) := by
  have h : Reality (dilateSpectrum K R (analyze f)) := by
    intro x
    rw [dilateSpectrum_apply hR,dilateSpectrum_apply hR,smul_neg,
      Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal,analyze_reality]
  change analyze (synthesize (dilateSpectrum K R (analyze f))) k = _
  rw [analyze_synthesize h,dilateSpectrum_apply hR]

theorem dilateTest_deriv (K : ℕ) (R : ℝ) (j : Axis) (f : Test) :
    testD j (dilateTest K R f) = R • dilateTest K R (testD j f) := by
  by_cases hr : 0 < R
  · apply analyze_injective
    ext k
    rw [analyze_deriv,dilateTest_apply hr,map_smul analyze R,smul_apply,dilateTest_apply hr,
      analyze_deriv,real_inner_smul_left]
    simp only [Complex.real_smul]
    push_cast
    have hr' : (R:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  simp [dilateTest,dilateSpectrum,hr]

def dilateTT (K : ℕ) (R : ℝ) (q : TT) : TT :=
  ⟨fun i j => dilateTest K R (q.val i j), Submodule.subset_span (by
    refine ⟨fun i j => congrArg _ ((tt_spec q).1 i j),fun x => ?_,fun j x => ?_⟩
    · rw [← sum_apply,← map_sum,tt_trace,map_zero]
      rfl
    have he : ∑ i, testD i (dilateTest K R (q.val i j)) = 0 := by
      simp_rw [dilateTest_deriv]
      rw [← Finset.smul_sum,← map_sum,tt_div,map_zero,smul_zero]
    exact (sum_apply _ _ x).symm.trans (congrArg (fun f : Test => f x) he))⟩

def enlarged (q : Columns g s) (K : ℕ) (R : ℝ) : Columns g s :=
  (fun i => dilateTT K R (q.1 i),fun i => dilateTest K R (q.2 i))

theorem enlarged_apply (hR : 0 < R) (q : Columns g s) (j : SourceTensor) (i : Slot g s) (k : Space3) :
    unshaped (enlarged q K R) j i k = (R⁻¹^K) • unshaped q j i (R⁻¹ • k) := by
  funext r t
  cases j <;> cases i <;> simp [unshaped,channel,Slot.source,enlarged,dilateTT,
    tensorSlot,scalarSlot,dilateTest_apply hR]

theorem dilateTest_limit (f : X → Test) :
    Tendsto (fun u : ℕ × X × ℝ => dilateTest u.1 u.2.2 (f u.2.1)) (highFrequency X)
      (𝓝 0) := by
  have h := (synthesize.continuous.tendsto 0).comp (dilateSpectrum_limit (analyze ∘ f))
  rw [map_zero] at h
  exact h

theorem dilateTT_limit (f : X → TT) :
    Tendsto (fun u : ℕ × X × ℝ => dilateTT u.1 u.2.2 (f u.2.1)) (highFrequency X)
      (𝓝 0) := by
  rw [tendsto_subtype_rng]
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    dilateTest_limit (fun x => (f x).val i j)

theorem enlarged_limit (g s : ℕ) :
    Tendsto (fun u : ℕ × Columns g s × ℝ => enlarged u.2.1 u.1 u.2.2)
      (highFrequency (Columns g s)) (𝓝 0) :=
  (tendsto_pi_nhds.mpr fun i => dilateTT_limit (fun x : Columns g s => x.1 i)).prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => dilateTest_limit (fun x : Columns g s => x.2 i))

end QG.Approximation
