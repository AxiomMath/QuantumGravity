import QG.Scalar.Measurements.Stations.Pulses.StationQuadratic
import QG.Spectral.Core

/-! The graph test against product vectors determines the strong left derivative. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.ScalarModel
open scoped InnerProductSpace
open QG.Recognition QG.Spectral QG.Witness

theorem stationMomentAmplify {H K Y : Hilbert} (J : Split H K Y)
    {G : Spectrum H} {U : ℝ → Unitary H H} (hU : Stone G U)
    {D : Set H.E} (hD : IsGraphCore G.operator D)
    (v w : Y.E)
    (h : ∀ x ∈ D, ∀ y, Graph G.operator x y → ∀ u,
      ⟪J.pair y u,v⟫_ℂ = ⟪J.pair x u,w⟫_ℂ) :
    HasDerivAt (fun t => J.left.pull (unitaryOp (U t)) v) (Complex.I • w) 0 := by
  obtain ⟨A, hWave, hPair⟩ := stationSpectrumOnLeft J G
  have hSelf : IsSelfAdjoint G.operator := G.real id measurable_id
  have hSlice (z q : Y.E)
      (hz : ∀ x ∈ D, ∀ y, Graph G.operator x y → ∀ u,
        ⟪J.pair y u,z⟫_ℂ = ⟪J.pair x u,q⟫_ℂ) (u : K.E) :
      Graph G.operator ((pairWith J u).adjoint z) ((pairWith J u).adjoint q) := by
    apply (hD.test hSelf _ _).mpr
    intro x hx y hxy
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    exact (inner_conj_symm _ _).symm.trans
      ((congrArg (star : ℂ → ℂ) (hz x hx y hxy u).symm).trans (inner_conj_symm _ _))
  -- Solve the lifted resolvent equation and compare its slices with the tested slices.
  let q := w - Complex.I • v
  let z := A.bounded (inverseShift id) q
  let r := q + Complex.I • z
  have hz : Graph A.operator z r := (inverseAtI A).graph q
  have hTest (x : H.E) (_ : x ∈ D) (y : H.E) (hxy : Graph G.operator x y) (u : K.E) :
      ⟪J.pair y u,z⟫_ℂ = ⟪J.pair x u,r⟫_ℂ :=
    symmetricPair (realSymmetric A (f := id) measurable_id) (hPair x u y hxy) hz
  have hv : v = z := by
    apply eqByTotal (pairTotal J)
    rintro ⟨x, u⟩
    let T := (pairWith J u).adjoint
    have hvSlice : G.bounded (inverseShift id) (T q) = T v := by
      simpa only [q, map_sub, map_smul] using (inverseAtI G _ _).mp (hSlice v w h u)
    have hzSlice : G.bounded (inverseShift id) (T q) = T z := by
      simpa only [r, map_add, map_smul, add_sub_cancel_right] using
        (inverseAtI G _ _).mp (hSlice z r hTest u)
    change ⟪pairWith J u x,v⟫_ℂ = ⟪pairWith J u x,z⟫_ℂ
    simp only [← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun a => ⟪x,a⟫_ℂ) (hvSlice.symm.trans hzSlice)
  have hr : r = w := calc
    r = w - Complex.I • v + Complex.I • z := rfl
    _ = w := by rw [← hv, sub_add_cancel]
  have hvw : Graph A.operator v w := by simpa only [← hv, hr] using hz
  let V (t : ℝ) := unitaryPhase A (waveBB t) (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hd := derivGraph A (U := V) (fun _ _ => rfl) v w hvw
  have hOp (t : ℝ) : unitaryOp (U t) = G.bounded (wave t) := ContinuousLinearMap.ext (hU.1 t)
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change J.left.pull (unitaryOp (U t)) v = A.bounded (wave t) v
  rw [hWave, hOp]

end QG.Scalar.Measurements.Stations
