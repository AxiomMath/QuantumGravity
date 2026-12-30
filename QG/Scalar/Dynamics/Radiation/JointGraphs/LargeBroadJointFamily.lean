import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellIdentity

noncomputable section

open Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open QG.Canonical.RadialDelay (Windows)
open private broad_regular_add from QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadSecondContinuous

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

theorem BroadRegular.sum {H : Hilbert} {J : Spectrum H} {I : Set ℝ} {k : ℕ}
    {ι : Type*} (S : Finset ι) {T : ι → ℝ → Module.End ℂ (movingEnergyCore J)}
    (hT : ∀ i ∈ S, BroadRegular J I k (T i)) :
    BroadRegular J I k (fun s => ∑ i ∈ S, T i s) := by
  refine ⟨fun v => ?_, fun m => ?_⟩
  · simpa only [LinearMap.sum_apply, Submodule.coe_sum] using
      continuousOn_finsetSum S (fun i hi => (hT i hi).1 v)
  · choose! C hC hBounds using fun i hi => (hT i hi).2 m
    exact ⟨∑ i ∈ S, C i, Finset.sum_nonneg hC, fun s hs =>
      movingCoreBound_sum S (fun i => T i s) C (fun i hi => hBounds i hi s hs)⟩

variable {N : ℕ} {c : Constants}

/-- The retained shell sums form one continuous symmetric family on the
joint core and realize the physical quadratic at every date of the segment. -/
theorem broad_joint_family (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {δ a l t : ℝ} (hδ : 0 < δ) (ha : 0 < a) (j : ℕ) (b : Bool) (hl : 1 ≤ l)
    {y g : ℝ → Amp} {α : ℝ → ℝ} (hc : BroadColourCentre C w δ a j b l t y g α) :
    let J := completedSectors.jointEnergy c.hbar 1
    ∃ A : ℝ → Module.End ℂ (movingEnergyCore J),
      BroadRegular J (uIcc 0 t) 3 A ∧
        ∀ s ∈ uIcc 0 t, BroadJointSum C w δ a j b hl (hc.regular s) (A s) ∧
          BroadQuadraticLift C w δ a j b l (y s) (g s) (α s) (A s) ∧
          LinearMap.IsSymmetric (A s) := by
  intro J
  let I := uIcc 0 t
  have hI : IsCompact I := isCompact_uIcc
  have hy : ∀ s ∈ I, SmoothEnergy (y s) := fun s hs => (hc.symbol s hs).1
  have hLabel : ContinuousOn (fun s => ampLp (broadLabel c l y s)) I :=
    fun s hs => (hc.derivative s hs).continuousAt.continuousWithinAt
  have hl₀ : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hl).ne'
  have hContinuous : ContinuousOn (fun s => ampLp (toAmp c (y s))) I := by
    have hScaled : ContinuousOn (fun s => (l : ℂ)⁻¹ • ampLp (broadLabel c l y s)) I :=
      hLabel.const_smul (l : ℂ)⁻¹
    refine hScaled.congr fun s _ => ?_
    change ampLp (toAmp c (y s)) = (l : ℂ)⁻¹ • ampLp (l • toAmp c (y s))
    rw [← Complex.coe_smul, ampLp_smul _ (hc.regular s),
      smul_smul, inv_mul_cancel₀ hl₀, one_smul]
  obtain ⟨_, _, retained, hRetained, _, _⟩ := hc.symbol 0 left_mem_uIcc
  let near := (retained.filter fun i => r (w.d + i) < l ^ (102 / 100 : ℝ)).filter
    fun i => l ^ (98 / 100 : ℝ) ≤ r (w.d + i)
  let far := retained.filter fun i => l ^ (102 / 100 : ℝ) ≤ r (w.d + i)
  choose T hT hTReg using fun i =>
    broad_near_joint_family C w hδ ha j i hl hI hy hc.regular hContinuous
  choose Q hQ hQReg using fun i =>
    broad_kernel_family C w hl i hI hy hc.regular hContinuous
  let A (s : ℝ) : Module.End ℂ (movingEnergyCore J) := (∑ i ∈ near, T i s) + ∑ i ∈ far, Q i s
  refine ⟨A, broad_regular_add (BroadRegular.sum near (fun i _ => hTReg i))
    (BroadRegular.sum far (fun i _ => hQReg i)), ?_⟩
  intro s hs
  have hSum : BroadJointSum C w δ a j b hl (hc.regular s) (A s) :=
    ⟨retained, hRetained, fun i => T i s, fun i => Q i s,
      fun i _ => hT i s hs, fun i _ => hQ i s hs, rfl⟩
  obtain ⟨hsmooth, _, hSymbol⟩ := hc.symbol s hs
  have hLift := hSum.lift hsmooth hSymbol
  refine ⟨hSum, hLift, ?_⟩
  obtain ⟨_, _, _, hQuadratic, hRestrict⟩ := hLift
  exact BroadRestriction.symmetric (c := c) hRestrict hQuadratic.symmetric

end QG.Scalar.Dynamics.Radiation
