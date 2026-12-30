import QG.Scalar.Dynamics.Radiation.Profiles.BroadReference

/-! The reference compression and the cubic limit have the same interior output. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel QG.Boson QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges)
open private idealColourCut_row_price idealColourCut_row_unique
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutNorm

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- Below the transfer margin, the output projection removes both reference cuts. -/
theorem broad_reference_output {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) {D : ℝ} (hD : 0 ≤ D) (i : ℕ)
    (v : (idealColourEnergyPower completedSectors c).domain)
    {B : ℝ} (hB : B + 2*w.C₁/idealColourCutRadius w i ≤ D) :
    let X : Op completedHilbert := (base c).F.energy.P (Iic B)
    X (broadReference C w hD i v.val) = X (newtonCubicShell C w i v) := by
  intro X
  obtain ⟨V, hV, hLimit⟩ := newton_cubic_reference C w
  obtain ⟨_, _, hRows⟩ := idealColourCut_row_price C (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 w completedSectors
  let E : Spectrum completedHilbert := (base c).F.energy
  let Q := E.P (Iic D)
  let d (k : ℕ) : ℝ := (2*w.C₁+1)*((k : ℝ)+1)
  let T (k : ℕ) := idealColourCutShell w completedSectors i (V k i)
  let W := E.P (Iic (B + 2*w.C₁/idealColourCutRadius w i))
  have hC₁ : 0 ≤ 2*w.C₁ := by linarith [w.energy, c.quantum]
  have hWidth : 0 ≤ 2*w.C₁/idealColourCutRadius w i :=
    div_nonneg hC₁ (zero_le_one.trans (idealColourCut_radius_one w i))
  have hXQ : X.comp Q = X :=
    (wickVertexDyadic_windowAbsorb E ((le_add_of_nonneg_right hWidth).trans hB)).2
  have hQW : Q.comp W = W := (wickVertexDyadic_windowAbsorb E hB).1
  have hXAdj : X.adjoint = X := E.symm _ measurableSet_Iic
  have hQAdj : Q.adjoint = Q := E.symm _ measurableSet_Iic
  have hTop : Tendsto d atTop atTop :=
    tendsto_atTop_mono (fun k => by
      dsimp only [d]
      nlinarith [mul_nonneg hC₁ (Nat.cast_nonneg (α := ℝ) k)]) tendsto_natCast_atTop_atTop
  have hStable : ∀ᶠ k in atTop, X (broadReference C w hD i v.val) = X (T k v.val) := by
    filter_upwards [hTop.eventually (eventually_ge_atTop D)] with k hk
    have hCompat : Q.comp ((T k).comp Q) = broadReference C w hD i :=
      idealColourCut_reference_compatibility C (ramp c) (profile c)
        w completedSectors i hk (broadReferenceRow C w hD i) (V k i)
        (broad_reference_row C w hD i) (hV k i)
    obtain ⟨U, hU, _, hTransfer⟩ := hRows i (d k) (hD.trans hk) _ _
      (idealColourCut_reference_bounded w (d k) i) (idealColourCut_reference_cutoff w (d k) i)
    rw [idealColourCut_row_unique hU (hV k i)] at hTransfer
    have hTransferX : W.comp ((T k).comp X) = (T k).comp X := hTransfer B
    have hWide : Q.comp ((T k).comp X) = (T k).comp X := by
      rw [← hTransferX, ← ContinuousLinearMap.comp_assoc, hQW]
    have hTAdj : (T k).adjoint = T k := by
      apply wickVertexDyadic_projectedShell_selfAdjoint
      change star (V k i + star (V k i)) = V k i + star (V k i)
      rw [star_add, star_star, add_comm]
    have hLeft : X.comp ((T k).comp Q) = X.comp (T k) := by
      have h := congrArg (fun A : Op completedHilbert => A.adjoint) hWide
      simpa only [ContinuousLinearMap.adjoint_comp, hXAdj, hQAdj, hTAdj,
        ContinuousLinearMap.comp_assoc] using h
    have hEq : X.comp (broadReference C w hD i) = X.comp (T k) := by
      rw [← hCompat, ← ContinuousLinearMap.comp_assoc X Q, hXQ, hLeft]
    exact DFunLike.congr_fun hEq v.val
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hStable)
    ((X.continuous.tendsto _).comp (hLimit i v))

end QG.Scalar.Dynamics.Radiation
