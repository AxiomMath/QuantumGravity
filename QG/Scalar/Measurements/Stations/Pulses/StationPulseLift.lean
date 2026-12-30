import QG.Scalar.Measurements.Stations.Pulses.StationPulseBattery
import QG.Scalar.Measurements.Stations.Pulses.StationMomentAmplify
import QG.Scalar.Measurements.Stations.Pulses.StationMomentPull

/-! The installed battery evolution with a quadratic pulled back along a prefix. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.ScalarModel QG.Recognition QG.Spectral QG.Canonical.StationFlags
open scoped Classical InnerProductSpace Matrix
open QG.Witness (pairWith)

theorem stationPulseLift {c : Constants} {x : Realized c} (lab : Apparatus x)
    {K W Y : Hilbert} (J : Split lab.H K Y) (Q : Split x.H W Y)
    (hQ : ∀ O, Q.left.pull O = J.left.pull (lab.split.left.pull O))
    {κ : Type} [Fintype κ] (D : Submodule ℂ x.H.E)
    (S : AxisIndex κ → Module.End ℂ x.H.E) (hs : ∀ i z, z ∈ D → S i z ∈ D)
    (M : Matrix (AxisIndex κ) (AxisIndex κ) ℝ) (hm : Mᵀ = M)
    {G : Spectrum x.H} {U : ℝ → Unitary x.H x.H} (hU : Stone G U)
    (hD : IsGraphCore G.operator (D : Set x.H.E))
    (hG : ∀ z ∈ D, Graph G.operator z (stationMomentRaw S M z)) (L δ : ℝ) :
    ∃ (A : Spectrum Y) (T : ℝ → Unitary Y Y), Stone A T ∧
      (∀ (a t s : ℝ) (O : Op lab.H),
        J.left.pull (pullOp (stationCopyBattery lab L a (t+s))
          (pullOp (stationPrefixIdleLift lab.split (U (-s))).symm O)) =
        pullOp (T s) (J.left.pull (pullOp (stationCopyBattery lab L a t) O))) ∧
      ∀ {Z : Hilbert} {ι : Type} [Fintype ι] (E : Submodule ℂ Z.E)
        (R : AxisIndex ι → Module.End ℂ Z.E), (∀ i v, v ∈ E → R i v ∈ E) →
      ∀ (V : Unitary Z Y) (P : Matrix (AxisIndex ι) (AxisIndex κ) ℝ),
        (∀ i v, v ∈ E → ∀ z ∈ D, ∀ u,
          ⟪Q.pair (S i z) u,V v⟫_ℂ =
          ⟪Q.pair z u,V (stationMomentAxis R (P.col i) v)⟫_ℂ) →
      ∀ e : ℝ, (∀ v ∈ E, ∀ t, J.left.pull (unitaryOp (stationCopyBattery lab L 0 t))
        (V v) = cis (-t*e) • V v) →
      ∀ v ∈ E, Graph A.operator (V v) (V (stationMomentShift R (P*M*Pᵀ) (e+δ) v)) := by
  obtain ⟨A, T, hT, _, hOp, hGraph⟩ := stationPulseBattery lab J hU L δ
  refine ⟨A, T, hT, hOp, ?_⟩
  intro Z ι inst E R hr V P hAxis e hEnergy v hv
  let N := P * M * Pᵀ
  have hTest (z : x.H.E) (hz : z ∈ D) (y : x.H.E) (hy : Graph G.operator z y) (u : W.E) :
      ⟪Q.pair y u,V v⟫_ℂ = ⟪Q.pair z u,V (stationMomentRaw R N v)⟫_ℂ := by
    rw [← graphUnique (hG z hz) hy]
    let slice : Z.E →ₗ[ℂ] x.H.E :=
      ((pairWith Q u).adjoint.comp V.toLinearIsometry.toContinuousLinearMap).toLinearMap
    have hSlice (i : AxisIndex κ) (a : Z.E) (ha : a ∈ E) (b : x.H.E) (hb : b ∈ D) :
        ⟪S i b,slice a⟫_ℂ = ⟪b,slice (stationMomentAxis R (P.col i) a)⟫_ℂ := by
      change ⟪S i b,(pairWith Q u).adjoint (V a)⟫_ℂ =
        ⟪b,(pairWith Q u).adjoint (V (stationMomentAxis R (P.col i) a))⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
      exact hAxis i a ha b hb u
    have hWeak := (stationMomentPull E D R S hr hs slice P hSlice M hm 0 v hv).2.1 z hz
    simp only [stationMomentShift, Complex.ofReal_zero, zero_smul, sub_zero] at hWeak
    change ⟪stationMomentRaw S M z,(pairWith Q u).adjoint (V v)⟫_ℂ =
      ⟪z,(pairWith Q u).adjoint (V (stationMomentRaw R N v))⟫_ℂ at hWeak
    rwa [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right] at hWeak
  have hDeriv := stationMomentAmplify Q hU hD (V v) (V (stationMomentRaw R N v)) hTest
  have hLift : HasDerivAt (fun t => J.left.pull (lab.split.left.pull (unitaryOp (U t))) (V v))
      (Complex.I • V (stationMomentRaw R N v)) 0 := by
    simpa only [hQ] using hDeriv
  have hShifted := hGraph (V v) (V (stationMomentRaw R N v)) hLift e (hEnergy v hv)
  simpa only [stationMomentShift, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, map_sub, map_smul] using hShifted

end QG.Scalar.Measurements.Stations
