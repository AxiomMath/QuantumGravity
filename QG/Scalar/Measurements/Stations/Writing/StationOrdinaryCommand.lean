import QG.Scalar.Measurements.Stations.Writing.StationBandCommand
import QG.Scalar.Measurements.Stations.Writing.StationCopyBattery

/-! Masked interaction-picture commands on the full laboratory and any spectator. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Shares QG.Boson QG.Witness
open scoped Classical ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.StationFlags (AxisIndex)
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open private splitLeft_strong from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedWeylDensity

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The pulse drives both the scalar offset and the returned matrix when its mask is enabled. -/
def stationOrdinaryCommand (lab : Apparatus x) (L a t : ℝ) (h : ℝ → ℝ)
    (A : Op lab.H) (R : ℝ → Unitary lab.H lab.H) (enabled : Prop) (s : ℝ) : Op lab.H :=
  if enabled then (-Complex.I * (h (s-t):ℂ)) •
    ((1 : Op lab.H) + pullOp (stationCopyBattery lab L a s) (pullOp (R s) A)) else 0

private theorem stationOrdinary_pull_adjoint {H : Hilbert} (U : Unitary H H) (A : Op H) :
    (pullOp U A).adjoint = pullOp U A.adjoint := by
  have hUnitary (W : Unitary H H) : (unitaryOp W).adjoint = unitaryOp W.symm :=
    W.adjoint_eq_symm
  simp only [pullOp, ← ContinuousLinearMap.star_eq_adjoint, star_mul]
  simp only [ContinuousLinearMap.star_eq_adjoint, hUnitary, LinearIsometryEquiv.symm_symm,
    mul_assoc]

/-- Adjoining a spectator preserves the skew generator and its active band tests. -/
theorem stationOrdinaryCommand_band (lab : Apparatus x) (L a t T : ℝ)
    {h : ℝ → ℝ} {σ B M D η : ℝ} {N : ℕ} (hp : pulse h σ)
    (hl : 0 < t-σ) (hr : t+σ < T) (hB : ∀ s, |h s| ≤ B)
    (A : Op lab.H) (hA : IsSelfAdjoint A) (hn : ‖A‖ ≤ 1)
    (R : ℝ → Unitary lab.H lab.H) (enabled : Prop)
    (hc : ∀ v, ContinuousOn (fun s => pullOp (R s) A v) (Set.Icc 0 T))
    {ι : Type} [Fintype ι] (f : ℝ → AxisIndex ι → Amp)
    (V : Submodule ℂ RealFrameAmbient)
    (hf : ∀ s ∈ Set.Icc (-σ) σ, StationBandFrame V N M η (f s))
    (ha : ∀ s, StationMatrixOn lab.split (f (s-t)) (pullOp (R s) A))
    (hd : ∀ s, s-t ∈ Set.Icc (-σ) σ →
        StationWeylCost (originalSectors x) lab.split (pullOp (R s) A) D)
    {H K Y : Hilbert} (P : Split lab.H H Y) (Q : Split x.H K Y)
    (hQ : ∀ X, Q.left.pull X = P.left.pull (lab.split.left.pull X)) :
    StationBandCommand x Q V N M η
      (fun s => P.left.pull (stationOrdinaryCommand lab L a t h A R enabled s)) (B*2) (B*D) := by
  have hB₀ : 0 ≤ B := (abs_nonneg (h 0)).trans (hB 0)
  have hCentre : t-t ∈ Icc (-σ) σ := by
    rw [sub_self]
    exact ⟨neg_nonpos.mpr hp.1.le, hp.1.le⟩
  have hD : 0 ≤ D := (hd t hCentre).1
  have hZeroCost : StationWeylCost (originalSectors x) Q (0 : Op Y) (B*D) := by
    have hZero : StationWeylCost (originalSectors x) Q (0 : Op Y) 0 := by
      simpa only [zero_smul, norm_zero, zero_mul] using
        (StationWeylCost.one (originalSectors x) Q).smul (0 : ℂ)
    exact hZero.mono (mul_nonneg hB₀ hD)
  by_cases hEnabled : enabled
  · simp only [stationOrdinaryCommand, ite_eq_left hEnabled]
    let z (s : ℝ) := -Complex.I * (h (s-t):ℂ)
    let C (s : ℝ) := pullOp (R s) A
    let W (s : ℝ) := stationCopyBattery lab L a s
    let F (s : ℝ) : Op lab.H := z s • ((1 : Op lab.H) + pullOp (W s) (C s))
    change StationBandCommand x Q V N M η (fun s => P.left.pull (F s)) (B*2) (B*D)
    have hC (s : ℝ) : ‖C s‖ ≤ 1 := (stationPullNorm (R s) A).trans hn
    have hz (s : ℝ) : ‖z s‖ ≤ B := by
      simpa [z, Real.norm_eq_abs] using hB (s-t)
    have hBound (s : ℝ) : ‖F s‖ ≤ B*2 := by
      have hOne : ‖(1 : Op lab.H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hSum : ‖(1 : Op lab.H) + pullOp (W s) (C s)‖ ≤ 2 :=
        (norm_add_le _ _).trans
          ((add_le_add hOne ((stationPullNorm (W s) (C s)).trans (hC s))).trans (by norm_num))
      change ‖z s • ((1 : Op lab.H) + pullOp (W s) (C s))‖ ≤ B*2
      rw [norm_smul]
      exact mul_le_mul (hz s) hSum (norm_nonneg _) hB₀
    have hAdj (s : ℝ) : (F s).adjoint = -F s := by
      have hzAdj : conj (z s) = -z s := by
        simp only [z, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, neg_mul]
      have hSelf : (1 + pullOp (W s) (C s)).adjoint = 1 + pullOp (W s) (C s) := by
        rw [map_add, ContinuousLinearMap.adjoint_one, stationOrdinary_pull_adjoint]
        rw [show (C s).adjoint = C s from
          (stationOrdinary_pull_adjoint (R s) A).trans (congrArg _ hA.star_eq)]
      change (z s • ((1 : Op lab.H) + pullOp (W s) (C s))).adjoint = _
      rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
        Complex.star_def, hzAdj, hSelf, neg_smul]
    have hStrong (v : lab.H.E) : Continuous (fun s => F s v) :=
      stationCopyBattery_drive lab L a t T hp hl hr C hC hc v
    have hLocal (s : ℝ) (hs : s-t ∈ Icc (-σ) σ) :
        StationMatrixOn Q (f (s-t)) (P.left.pull (F s)) ∧
          StationWeylCost (originalSectors x) Q (P.left.pull (F s)) (B*D) := by
      obtain ⟨_, hMatrix, hCost⟩ := stationCopyControl (ha s) (hC s) (hd s hs) (W s)
        (Oscillator.waitUnitary c.hbar lab.A (L*(s-a))) (stationCopyBattery_op lab L a s)
        (z s) P Q hQ
      exact ⟨hMatrix, hCost.mono (mul_le_mul_of_nonneg_right (hz s) hD)⟩
    have hOff (s : ℝ) (hs : s-t ∉ Icc (-σ) σ) : P.left.pull (F s) = 0 := by
      have hOutside : s-t ∉ tsupport h := fun hmem => hs (hp.2.2.1 hmem)
      have hZero : h (s-t) = 0 := (notMem_tsupport_iff_eventuallyEq.mp hOutside).eq_of_nhds
      simp [F, z, hZero]
    refine ⟨?_, ?_, fun s => (pullNorm P.left.toOperation _).trans (hBound s), ?_, ?_⟩
    · intro s
      rw [← pullAdjoint P.left.toOperation, hAdj, map_neg]
    · intro v
      exact continuous_iff_continuousAt.mpr fun s =>
        splitLeft_strong P (T := F s) hBound (fun u => (hStrong u).continuousAt) v
    · intro s
      by_cases hs : s-t ∈ Icc (-σ) σ
      · exact (hLocal s hs).2
      · rw [hOff s hs]
        exact hZeroCost
    · intro s
      by_cases hs : s-t ∈ Icc (-σ) σ
      · exact Or.inr ⟨ι, inferInstance, f (s-t), hf _ hs, (hLocal s hs).1⟩
      · exact Or.inl (hOff s hs)
  · simp only [stationOrdinaryCommand, ite_eq_right hEnabled, map_zero]
    refine ⟨fun _ => by simp, fun _ => continuous_const, ?_, fun _ => hZeroCost, fun _ => Or.inl rfl⟩
    intro s
    rw [norm_zero]
    exact mul_nonneg hB₀ (by norm_num)

end QG.Scalar.Measurements.Stations
