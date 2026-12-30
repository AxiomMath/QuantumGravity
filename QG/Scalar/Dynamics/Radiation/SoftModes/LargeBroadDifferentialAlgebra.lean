import QG.Scalar.Dynamics.Radiation.SoftModes.BroadDifferential

/-! Algebra of smooth amplitude curves and symmetric real differentials. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weightAmp_real_smul ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private pairAmp_im_real_smul_right from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadHessian

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace BroadSmoothCurve

variable {I : Set ℝ} {p q : ℝ → Amp}

theorem add (hp : BroadSmoothCurve I p) (hq : BroadSmoothCurve I q) :
    BroadSmoothCurve I (fun s => p s + q s) := by
  refine ⟨fun s hs => amplitude_add (hp.valid s hs) (hq.valid s hs), ?_, ?_, ?_⟩
  · intro s hs m
    rw [weighted_amp_add]
    exact amplitude_add (hp.weighted s hs m) (hq.weighted s hs m)
  · exact (hp.continuous.add hq.continuous).congr fun s hs =>
      ampLp_add (hp.valid s hs) (hq.valid s hs)
  · intro m
    refine ((hp.continuousWeighted m).add (hq.continuousWeighted m)).congr fun s hs => ?_
    rw [weighted_amp_add, ampLp_add (hp.weighted s hs m) (hq.weighted s hs m), Pi.add_apply]

theorem smul (hp : BroadSmoothCurve I p) {a : ℝ → ℝ} (ha : ContinuousOn a I) :
    BroadSmoothCurve I (fun s => a s • p s) := by
  refine ⟨fun s hs => line_valid (hp.valid s hs) (a s), ?_, ?_, ?_⟩
  · intro s hs m
    rw [weightAmp_real_smul]
    exact line_valid (hp.weighted s hs m) (a s)
  · exact (ha.smul hp.continuous).congr fun s hs => ampLp_real_smul (hp.valid s hs) _
  · intro m
    refine (ha.smul (hp.continuousWeighted m)).congr fun s hs => ?_
    rw [weightAmp_real_smul, ampLp_real_smul (hp.weighted s hs m), Pi.smul_apply']

end BroadSmoothCurve

namespace BroadDifferential

variable {I : Set ℝ} {R S : ℝ → ValidAmp → Amp}

theorem zero (I : Set ℝ) : BroadDifferential I (fun _ _ => 0) := by
  have hWeight (m : ℕ) : weightAmp (labelWeight m) 0 = 0 := by
    funext k
    exact smul_zero _
  refine ⟨?_, fun _ _ _ _ => by simp [pairAmp]⟩
  intro x hx
  refine ⟨fun _ _ => zero_amplitude, ?_, ?_, ?_⟩
  · intro s hs m
    rw [hWeight]
    exact zero_amplitude
  · simp only [ampLp_zero]
    exact continuousOn_const
  · intro m
    simp only [hWeight, ampLp_zero]
    exact continuousOn_const

theorem add (hR : BroadDifferential I R) (hS : BroadDifferential I S) :
    BroadDifferential I (fun s x => R s x + S s x) := by
  refine ⟨fun x hx => (hR.curve x hx).add (hS.curve x hx), ?_⟩
  intro s hs x z
  have hRValid (u : ValidAmp) : Amplitude (R s u) :=
    (hR.curve (fun _ => u) continuousOn_const).valid s hs
  have hSValid (u : ValidAmp) : Amplitude (S s u) :=
    (hS.curve (fun _ => u) continuousOn_const).valid s hs
  rw [pair_add_right (hRValid x) (hSValid x) z.2,
    pair_add_right (hRValid z) (hSValid z) x.2, Complex.add_im, Complex.add_im,
    hR.symmetry s hs x z, hS.symmetry s hs x z]

theorem smul (hR : BroadDifferential I R) {a : ℝ → ℝ} (ha : ContinuousOn a I) :
    BroadDifferential I (fun s x => a s • R s x) := by
  refine ⟨fun x hx => (hR.curve x hx).smul ha, ?_⟩
  intro s hs x z
  rw [pairAmp_im_real_smul_right, pairAmp_im_real_smul_right, hR.symmetry s hs x z]

theorem sum (J : Finset ℕ) {R : ℕ → ℝ → ValidAmp → Amp}
    (h : ∀ i ∈ J, BroadDifferential I (R i)) :
    BroadDifferential I (fun s x => ∑ i ∈ J, R i s x) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using BroadDifferential.zero I
  | insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end BroadDifferential

/-- Both insertions in a product of Stone lines form a symmetric differential. -/
theorem BroadSmoothCurve.product {I : Set ℝ} {p q : ℝ → Amp}
    (hp : BroadSmoothCurve I p) (hq : BroadSmoothCurve I q) :
    BroadDifferential I (fun s => broadProductDirection (p s) (q s)) := by
  constructor
  · intro x hx
    have hPair {y : ℝ → Amp} (hy : BroadSmoothCurve I y) :
        ContinuousOn (fun s => 2 * (pairAmp (x s).1 (y s)).im) I := by
      have hInner : ContinuousOn (fun s => (⟪ampLp (x s).1, ampLp (y s)⟫_ℂ).im) I :=
        Complex.continuous_im.comp_continuousOn (hx.inner hy.continuous)
      have hTwo : ContinuousOn (fun _ : ℝ => (2 : ℝ)) I := continuousOn_const
      refine (hTwo.mul hInner).congr fun s hs => ?_
      simp only [Pi.mul_apply, ampLp_inner (x s).2 (hy.valid s hs)]
    exact (hq.smul (hPair hp)).add (hp.smul (hPair hq))
  · intro s hs x z
    have hPair (x z : ValidAmp) :
        (pairAmp z.1 (broadProductDirection (p s) (q s) x)).im =
          (2 * (pairAmp x.1 (p s)).im) * (pairAmp z.1 (q s)).im +
          (2 * (pairAmp x.1 (q s)).im) * (pairAmp z.1 (p s)).im := by
      rw [broadProductDirection, pair_add_right (line_valid (hq.valid s hs) _)
        (line_valid (hp.valid s hs) _) z.2, Complex.add_im,
        pairAmp_im_real_smul_right, pairAmp_im_real_smul_right]
    rw [hPair, hPair]
    ring

end QG.Scalar.Dynamics.Radiation
