import QG.Scalar.Measurements.Stations.Pulses.StationMomentDynamics
import QG.Scalar.Measurements.Stations.Pulses.StationMomentControl
import QG.Scalar.Measurements.Stations.Pulses.StationPulseBattery

/-! Transport the weak output tests by one centred relative quadratic. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationFlags QG.Spectral QG.Recognition
open QG.Scalar.Barriers (norm_cis hasDerivAt_cis)
open scoped Classical InnerProductSpace Matrix Matrix.Norms.L2Operator

open private stationMomentAxis_mem_grade from QG.Scalar.Measurements.Stations.Pulses.StationMomentAxis
open private pulseBattery_phase from QG.Scalar.Measurements.Stations.Pulses.StationPulseBattery

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {ι : Type} [Fintype ι] {H : Hilbert}

/-- Arbitrary real directions have a self-adjoint generator on the
number core, also in the presence of an infinite spectator. -/
theorem stationMomentAxisStone (T : Columns H (ι → ℕ))
    (R : AxisIndex ι → Module.End ℂ H.E) (h : StationMomentLadder (fun n => T.V n) R)
    (hs : ∀ i v, v ∈ stationMomentCore (fun n => T.V n) →
      ∀ z ∈ stationMomentCore (fun n => T.V n), ⟪R i v,z⟫_ℂ = ⟪v,R i z⟫_ℂ)
    (a : AxisIndex ι → ℝ) :
    let E := stationMomentCore (fun n => T.V n)
    ∃ (G : Spectrum H) (U : ℝ → Unitary H H), Stone G U ∧
      IsGraphCore G.operator (E : Set H.E) ∧
      ∀ v ∈ E, Graph G.operator v (stationMomentAxis R a v) := by
  intro E
  let D := fun n => stationMomentGrade T (2*n)
  obtain ⟨hm,hd,_,_⟩ := stationMomentGrowth T R h hs 0 Matrix.transpose_zero
  obtain ⟨mono,hcore,_⟩ := stationMomentGrade_bounds T R h
  have he (v : H.E) : v ∈ E ↔ ∃ n, v ∈ D n := by
    rw [hcore]
    exact ⟨fun ⟨n,hn⟩ => ⟨n,mono (show n ≤ 2*n by omega) hn⟩,fun ⟨n,hn⟩ => ⟨2*n,hn⟩⟩
  have symm (n : ℕ) (v : H.E) (hv : v ∈ D n) (z : H.E) (hz : z ∈ D n) :
      ⟪stationMomentAxis R a v,z⟫_ℂ = ⟪v,stationMomentAxis R a z⟫_ℂ := by
    have hp := fun i => hs i v ((he v).mpr ⟨n,hv⟩) z ((he z).mpr ⟨n,hz⟩)
    simp only [stationMomentAxis,LinearMap.sum_apply,LinearMap.smul_apply,sum_inner,
      inner_sum,inner_smul_left,inner_smul_right,Complex.conj_ofReal,hp]
  obtain ⟨G,U,hU,hG⟩ := stationGradedStone D (stationMomentAxis R a) hm hd
    (C := 4 * ∑ i, |a i|) (fun n v hv =>
      ⟨mono (show 2*n+1 ≤ 2*(n+1) by omega) (stationMomentAxis_mem_grade T R h a hv),
       stationMomentAxis_bound T R h a n v hv⟩) symm
  have ha (v : H.E) (hv : v ∈ E) : Graph G.operator v (stationMomentAxis R a v) := by
    obtain ⟨n,hn⟩ := (he v).mp hv
    exact hG n v hn
  exact ⟨G,U,hU,stationMomentAxis_core T R h a G ha,ha⟩

private theorem momentCorrection_move {G : Spectrum H} {U : ℝ → Unitary H H}
    (hU : Stone G U) {z y : H.E} (hz : Graph G.operator z y) (μ : ℝ) :
    ‖cis μ • U (-1) z - z‖ ≤ ‖y - (μ:ℂ) • z‖ := by
  let f := fun t : ℝ => cis (μ*t) • U (-t) z
  let f' := fun t : ℝ => cis (μ*t) • (-Complex.I) • U (-t) (y - (μ:ℂ) • z)
  have hd (t : ℝ) : HasDerivAt f (f' t) t := by
    have h := (stoneAlong hU hz (-t)).2.scomp t (hasDerivAt_id' t).neg
    refine ((hasDerivAt_cis μ t).smul h).congr_deriv ?_
    simp only [f',Function.comp_apply,neg_smul,one_smul,map_sub,map_smul]
    module
  have hZero : U 0 z = z := by
    rw [show U 0 z = G.bounded (wave 0) z from hU.1 _ _, waveZero, boundedOne]
  have bound := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := ‖y - (μ:ℂ) • z‖)
    (f := f) (f' := f') (fun t _ => (hd t).hasDerivWithinAt)
    (fun t _ => by simp only [f',norm_smul,norm_cis,norm_neg,Complex.norm_I,
      LinearIsometryEquiv.norm_map,one_mul,le_refl])
  simpa only [f,mul_one,mul_zero,neg_zero,hZero,show cis 0 = 1 by simp [cis],one_smul] using bound

/-- A phase common to the entire occupied space removes the scalar trace.
A weak test with direction exp(K)b then becomes the same test with direction b.
All tests use the same correcting unitary. -/
theorem stationMomentCorrection {a : ℕ} (ha : 14 ≤ a) :
    ∃ C ≥ (1:ℝ), ∀ {ι : Type} [Fintype ι] {H : Hilbert} (T : Columns H (ι → ℕ))
      (K M : Matrix (AxisIndex ι) (AxisIndex ι) ℝ), Mᵀ = M →
    (-4:ℝ) • (M * symplecticMatrix ι) = -K →
    ∀ (q : ι → Option Bit),
    let E := stationMomentCore (fun n => T.V n)
    ∃ (R : AxisIndex ι → Module.End ℂ H.E) (U : Unitary H H),
      StationMomentLadder (fun n => T.V n) R ∧
      (∀ {σ : Type} [Fintype σ] (b : σ → ι → Option Bit),
        Function.Injective b → (∀ t i, (q i).isSome = (b t i).isSome) →
        ∀ v : σ → T.rem.E, let z := stationMomentBare (fun n => T.V n) a b v
          ‖U z-z‖ ≤ C * stationHilbertSchmidt M * ‖z‖) ∧
      ∀ (p : AxisIndex ι → ℝ) (x y : H.E),
        (∀ u ∈ E, ⟪x,u⟫_ℂ = ⟪y,stationMomentAxis R (NormedSpace.exp K *ᵥ p) u⟫_ℂ) →
        ∀ u ∈ E, ⟪x,U u⟫_ℂ = ⟪y,U (stationMomentAxis R p u)⟫_ℂ := by
  obtain ⟨C,hC,h⟩ := stationMomentControl ha
  refine ⟨C,hC,?_⟩
  intro ι _ H T K M hM hGen q E
  obtain ⟨R,hR,hSym,hBare⟩ := h T.V T.orthogonal
  have hs := fun i v hv => (hSym i v hv).2
  obtain ⟨G,V,hV,_,hGraph,hMove⟩ := stationMomentDynamics T R hR hs M hM
  let μ := (M * stationMomentWeight a q).trace
  let U := (V (-1)).trans (pulseBattery_phase H μ)
  refine ⟨R,U,hR,?_,?_⟩
  · intro σ _ b hb hq v z
    have hControl := (hBare q b hb hq v).step M μ hM
    have hBound : ‖stationMomentRaw R M z - (μ:ℂ) • z‖ ≤ C * stationHilbertSchmidt M * ‖z‖ := by
      simpa only [stationMomentShift,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
        stationMomentCost,μ,sub_self,abs_zero,add_zero,mul_right_comm] using hControl.base.2
    exact (momentCorrection_move hV (hGraph z (stationMomentBare_core _ _ _ _)) μ).trans hBound
  · intro p x y hxy u hu
    let d := NormedSpace.exp K *ᵥ p
    obtain ⟨X,W,hW,_,hX⟩ := stationMomentAxisStone T R hR hs p
    obtain ⟨Y,Z,hZ,hCore,hY⟩ := stationMomentAxisStone T R hR hs d
    have ht : Graph Y.operator y x := by
      apply (hCore.test (Y.real id measurable_id) y x).mpr
      intro v hv z hz
      rw [← graphUnique (hY v hv) hz]
      exact hxy v hv
    have hDirection := hMove p (-1) hW hZ hX
    rw [hGen,neg_one_smul,neg_neg] at hDirection
    have hg := (hDirection hY).1 _ _ (hX u hu)
    change ⟪x,cis μ • V (-1) u⟫_ℂ = ⟪y,cis μ • V (-1) (stationMomentAxis R p u)⟫_ℂ
    rw [inner_smul_right,inner_smul_right,symmetricPair (realSymmetric Y (f := id) measurable_id) ht hg]

end QG.Scalar.Measurements.Stations
