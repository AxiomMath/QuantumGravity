import QG.Scalar.Laboratory.Paths.PathComovingGram
import QG.Scalar.Laboratory.Resets.ResetScaledCylinder
import QG.Scalar.Laboratory.Resets.CylinderEnergyLimit

/-! The actual projected cut phase in comoving coordinates. -/

noncomputable section
open Filter MeasureTheory Submodule Set
open scoped Topology
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Recognition
open private resetGaussianCoeff resetGaussianCoeff_symm from QG.Scalar.Laboratory.Resets.FiniteResetPhase
open private cylinder_congr from QG.Scalar.Laboratory.Resets.CylinderNumberLimit
open private form_diag_eq_real from QG.Scalar.Laboratory.Resets.CylinderEnergyLimit
open private cubicEntry from QG.Scalar.Laboratory.Resets.FiniteResetShear
open private pathLabel scaledAmplitude scaledAmplitude_valid from QG.Scalar.Laboratory.Paths.PathCCR
open private pathShift_mem resetWhiteDirection from QG.Scalar.Laboratory.Resets.PathResetGauge
open private resetP_shift from QG.Scalar.Laboratory.Resets.PathResetFrame

/-- Physical dilation of the one comoving white basis used for the reset. -/
def resetPhysicalBasis {L : ℝ} (hL : 0 < L) (b : WhiteBasis) : WhiteBasis :=
  whiteBasisMove b (resetDilateIso hL)

private theorem resetPhysicalCoeff_eq {c : Constants} (A : Shear c) {L : ℝ} (hL : 0 < L)
    (b : WhiteBasis) (m i j k : ℕ) :
    resetGaussianCoeff A (resetPhysicalBasis hL b) m i j k =
      resetMask (comovingResetCoeff A hL b) m i j k := by
  simp only [resetGaussianCoeff, finiteResetCubicEntry, cubicEntry, resetPhysicalBasis,
    whiteBasisMove_apply, resetDilateIso_apply, resetMask, comovingResetCoeff]

/-- The actual cut gauge using the dilation of the chosen white prefix. -/
def pathSelectedGauge {c : Constants} {H : Hilbert} (S : Sectors H)
    (A : Shear c) {L : ℝ} (hL : 0 < L) (b : WhiteBasis) (m : ℕ) (t : ℝ) :
    Unitary H H :=
  let e := resetPhysicalBasis hL b
  resetGauge A e m S (finiteResetCubic_convergence A e m) t

private theorem resetPhysicalShift_mem {L : ℝ} (hL : 0 < L) (b : WhiteBasis) (m : ℕ)
    {f : Amp} (hf : Amplitude f) (hs : shift f ∈ span ℝ (b '' Iio m)) :
    shift (dilate L f) ∈ span ℝ (resetPhysicalBasis hL b '' Iio m) := by
  rw [resetDilate_shift hL hf]
  have hu : resetDilateIso hL (shift f) ∈
      (span ℝ (b '' Iio m)).map (resetDilateIso hL).toLinearEquiv.toLinearMap :=
    ⟨shift f,hs,rfl⟩
  rw [Submodule.map_span, ← Set.image_comp] at hu
  exact hu

/-- The chosen finite-head gauge represents the entire stored field plane.
It uses the same physical basis as the cubic coefficient arrays. -/
theorem pathSelectedGauge_cut {c : Constants} {x : Realized c}
    {l : Layout} {r L : ℝ} (w : Field x) (R : Reset l r c) (hL : 0 < L)
    (A : Shear c) (S : Sectors x.H) (e b : WhiteBasis) (m : ℕ)
    (hc : x.θ.boundary = A.boundary S e)
    (hspan : ∀ j : Paths.Slot, shift (amplitude c.hbar (R.q j)) ∈ span ℝ (b '' Iio m)) :
    let g := pathSelectedGauge S A hL b m (-1 / c.hbar)
    ∀ a d : Paths.Slot → ℝ, ∀ v : x.H.E,
      let f := dilate L (amplitude c.hbar (pathLabel R a d))
      displacement w R L a d (x.J v) = x.J (g (S.displacement f (g.symm v))) := by
  intro g a d v f
  have hM : shift f ∈ span ℝ (resetPhysicalBasis hL b '' Iio m) := by
    apply (span_le.mpr ?_) (pathShift_mem R hL a d)
    rintro _ ⟨j, rfl⟩
    cases j with
    | inl j => exact resetPhysicalShift_mem hL b m (amplitude_valid c.quantum _) (hspan j)
    | inr j =>
      apply resetPhysicalShift_mem hL b m (amplitude_valid c.quantum _)
      rw [show shift (amplitude c.hbar (legLoad l r j)) = 0 from
        resetP_shift (c := c) (l := l) (r := r) j]
      exact zero_mem _
  have hf : Amplitude f := scaledAmplitude_valid hL _
  change w.W f (x.J v) = _
  rw [Fields.field_action x A S e hc w hf, A.W_independent S e (resetPhysicalBasis hL b)]
  apply congrArg x.J
  dsimp only [g, pathSelectedGauge]
  rw [resetGauge_inverse, neg_div, neg_neg]
  simpa only [neg_div] using
    (resetGauge_conjugation A (resetPhysicalBasis hL b) m S
      (finiteResetCubic_convergence A (resetPhysicalBasis hL b) m) hf hM v).symm

/-- Conjugating the physical phase by dilation gives precisely the masked
comoving cubic on every vector, in the strong operator limit. -/
theorem pathSelectedGauge_comoving {c : Constants} {H : Hilbert}
    (S : Sectors H) (A : Shear c) {L : ℝ} (hL : 0 < L) (b : WhiteBasis)
    (m : ℕ) (t : ℝ) (v : H.E) :
    let T := comovingResetCoeff A hL b
    let B (n : ℕ) (i j k : Fin n) := resetMask T m i.val j.val k.val
    Tendsto (fun n => S.cylinder b (wickCubic_measurable (B n)) t v) atTop
      (𝓝 ((S.scaling L).symm (pathSelectedGauge S A hL b m t (S.scaling L v)))) := by
  intro T B
  let e := resetPhysicalBasis hL b
  have hp (n : ℕ) : finiteResetCubic A e (n := n) m = wickCubic (B n) := by
    funext x
    rw [finiteResetCubic_eq_wick]
    apply congrArg (fun Q => wickCubic Q x)
    funext i j k
    exact resetPhysicalCoeff_eq A hL b m i.val j.val k.val
  have h := resetGauge_tendsto A e m S (finiteResetCubic_convergence A e m) t (S.scaling L v)
  apply (((S.scaling L).symm.continuous.tendsto _).comp h).congr
  intro n
  change (S.scaling L).symm
    (S.cylinder e (finiteResetCubic_measurable A e (n := n) m) t (S.scaling L v)) = _
  rw [cylinder_congr S e (finiteResetCubic_measurable A e (n := n) m)
    (wickCubic_measurable (B n)) (hp n) t]
  exact (LinearIsometryEquiv.symm_apply_eq _).mpr
    (resetDilate_cylinder S b hL (wickCubic_measurable (B n)) t v).symm

open scoped InnerProductSpace

/-- The concrete prefix Gram controls the comoving free-energy form of
the physical cut gauge, on the original ordinary vacuum. -/
theorem pathSelectedGauge_comovingVacuum {c : Constants} {l : Layout} {r : ℝ}
    (R : Reset l r c) :
    ∃ (b : WhiteBasis) (m : ℕ) (C₀ B : ℝ), 0 < C₀ ∧ 0 ≤ B ∧
      (∀ i : Paths.Slot,
        let V := span ℝ (b '' Iio m)
        shift (amplitude c.hbar (R.q i)) ∈ V ∧
        resetMomentum (amplitude c.hbar (R.q i)) ∈ V ∧
        resetMomentum (amplitude c.hbar (legLoad l r i)) ∈ V) ∧
      ∀ {H : Hilbert} (S : Sectors H) (A : Shear c) {L : ℝ} (hL : 0 < L) (t : ℝ),
        let v := (S.scaling L).symm (pathSelectedGauge S A hL b m t (S.scaling L S.vac))
        ∃ Q : ℝ, 0 ≤ Q ∧ Q ≤ B * (t ^ 2 * resetRowCost C₀ L) ∧
          (S.fock c.hbar).energy.form v v (Q : ℂ) := by
  obtain ⟨b,m,C₀,_,hC₀,_,hR,hmode,B,hB,hGram⟩ := pathReset_comovingGram R
  refine ⟨b,m,C₀,B,hC₀,hB,hR, ?_⟩
  intro H S A L hL t
  let Z (n : ℕ) (i j k : Fin n) := resetMask (comovingResetCoeff A hL b) m i.val j.val k.val
  have hC : 0 ≤ B * (t ^ 2 * resetRowCost C₀ L) := by
    unfold resetRowCost
    positivity
  have hF (n : ℕ) : CubicSymmetric (Z n) := by
    let e := resetPhysicalBasis hL b
    have h := resetGaussianCoeff_symm A e m
    rw [show Z n = fun i j k => resetGaussianCoeff A e m i.val j.val k.val from
      funext fun i => funext fun j => funext fun k =>
        (resetPhysicalCoeff_eq A hL b m i.val j.val k.val).symm]
    exact ⟨fun i j k => h.1 i.val j.val k.val, fun i j k => h.2 i.val j.val k.val⟩
  have hForm (n : ℕ) := fockCubicPhase_energy_form S b c.quantum.le (hmode n) (Z n) (hF n) t
  exact firstNumberForm_le_of_tendsto hC (pathSelectedGauge_comoving S A hL b m t S.vac)
    (fun n => by rw [form_diag_eq_real (hForm n)]; exact hForm n) (hGram A hL t)

end QG.Scalar.Laboratory
