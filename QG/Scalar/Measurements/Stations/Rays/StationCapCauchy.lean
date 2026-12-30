import QG.Scalar.Measurements.Stations.Cells.StationColumnCauchy
import QG.Scalar.Measurements.Stations.Rays.StationMatchedCap

/-! Prescribe position and physical momentum at the equator on every harmonic. -/

noncomputable section

open Metric Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open private stationPolarMode stationPolarMode_notOrdinary stationPolarMode_injective
  from QG.Scalar.Measurements.Stations.Ward.StationModePairs

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

/-- Assemble the complete pair before assigning the ordinary modes. -/
def stationCapProfileOf (Y : Profile) (Z : StationPolarIndex → Fin 2 → ℝ → ℝ) : Profile :=
  Function.extend stationPolarMode (fun q => Z q.1 q.2) Y

theorem stationCapProfileOf_scalar (Y : Profile) (Z : StationPolarIndex → Fin 2 → ℝ → ℝ)
    (j : ModeIndex) (hj : j.type = .odd ∨ j.degree < 2) :
    stationCapProfileOf Y Z j = Y j := by
  apply Function.extend_apply'
  rintro ⟨⟨m,i⟩,rfl⟩
  exact stationPolarMode_notOrdinary m i hj

theorem stationCapProfileOf_polar (Y : Profile) (Z : StationPolarIndex → Fin 2 → ℝ → ℝ)
    (m : StationPolarIndex) (i : Fin 2) :
    stationCapProfileOf Y Z (seedMasterHighPair m.1.property m.2 i) = Z m i :=
  stationPolarMode_injective.extend_apply (fun q => Z q.1 q.2) Y (m,i)

/-- Smooth data can be nonzero at the outer rim. The vanishing neighborhood of
the axis is chosen separately for each harmonic. -/
def StationSmoothCut (f π : Profile) : Prop :=
  ∀ j, ContDiff ℝ ∞ (f j) ∧ ContDiff ℝ ∞ (π j) ∧
    ∃ δ > (0:ℝ), ∀ x < δ, f j x = 0 ∧ π j x = 0

/-- Produce the physical scalar and coupled waves on the given marked
cone from arbitrary smooth positions and canonical momenta off the axis. -/
theorem StationRankBox.forward (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {f π : Profile} (h : StationSmoothCut f π) :
    ∃ W : Profile, ∃ Y : StationCapField C W,
      (∀ j, j.type = .odd ∨ j.degree < 2 → ∀ x ∈ Ioc 0 b,
        Y.scalar j (0,x) = f j x ∧ stationWaveTime (Y.scalar j) 1 (0,x) = π j x) ∧
      ∀ m : StationPolarIndex, ∀ i, ∀ x ∈ Ioc 0 b,
        let j := seedMasterHighPair m.1.property m.2 i
        Y.polar m (0,x) i = f j x ∧ Y.polarMomentum m x i = π j x := by
  classical
  have hb := C.P.radius_pos
  obtain ⟨Ω,ho,hΩ,hQ,hu,hv⟩ := R.patch hb hθ
  let V := stationScalarPotential C.P (D.bondi θ b) (fun q => R.u (θ,q)) (fun q => R.v (θ,q))
  have scalar (j : ModeIndex) (hj : j.type = .odd ∨ j.degree < 2) :
      ∃ Y : QuotientPoint → ℝ, StationWaveField b 0 0 (V j) Y (fun _ r => Y (b-r,r)) ∧
        ∀ x ∈ Ioc 0 b, Y (0,x) = f j x ∧ stationWaveTime Y 1 (0,x) = π j x := by
    obtain ⟨hf,hπ,hs⟩ := h j
    unfold V stationScalarPotential
    split
    · refine stationCapForward j.degree hb ho hΩ
        ((contDiffOn_const (c := QG.ScalarModel.Null.angular j) |>.mul hu).add hv) ?_ hf hπ hs
      intro q _ _ hx
      simp only [stationWavePotential,QG.ScalarModel.Null.angular,id_eq]
      field_simp [hx.ne']
      ring
    · rename_i hOdd
      obtain ⟨O,hO,hOpen,q,hq,he⟩ :=
        C.chart.lowSmooth hχ C.hz C.L C.inside ho hΩ hQ hu j (hj.resolve_left hOdd)
      exact stationCapForward (order true j) hb hO hOpen hq he hf hπ hs
  have polar (m : StationPolarIndex) :
      let j := seedMasterHighPair m.1.property m.2
      let L := stationPolarConnection C.P (D.bondi θ b) m.eigen
      let Z := stationPolarPotential C.P (D.bondi θ b) m.eigen
      ∃ Y : QuotientPoint → Duo, StationPolarField b L Z Y ∧
        ∀ x ∈ Ioc 0 b, Y (0,x) = (fun i => f (j i) x) ∧
          facePolarMomentum (L (0,x)) (Y (0,x)) (fderiv ℝ Y (0,x) (1,0)) =
            (fun i => π (j i) x) := by
    intro j L Z
    obtain ⟨O,hO,hOpen,A,Q,hA,hZ,he⟩ := C.chart.polarSmooth hχ C.hz ho hΩ hQ hu m.six
    have ha : 2 < m.eigen := (by norm_num : (2:ℝ) < 6).trans_le m.six
    have hL (q : QuotientPoint) (ht : 0 ≤ q.1) (hc : q.1+q.2 ≤ b) (hx : 0 < q.2) :
        (L q)ᵀ = -L q := (C.chart.polarSymmetry hχ C.hz ha ht hc hx).2.1
    refine stationColumnCauchy hb m.1.property hO hOpen hA hZ he hL
      (f := fun x i => f (j i) x) (π := fun x i => π (j i) x)
      (contDiff_pi.mpr fun i => (h (j i)).1) (contDiff_pi.mpr fun i => (h (j i)).2.1) ?_
    obtain ⟨d₀,hd₀,h₀⟩ := (h (j 0)).2.2
    obtain ⟨d₁,hd₁,h₁⟩ := (h (j 1)).2.2
    refine ⟨min d₀ d₁,lt_min hd₀ hd₁,?_⟩
    intro x hx
    have hs (i : Fin 2) : f (j i) x = 0 ∧ π (j i) x = 0 := by
      fin_cases i
      · exact h₀ x (hx.trans_le (min_le_left ..))
      · exact h₁ x (hx.trans_le (min_le_right ..))
    exact ⟨funext fun i => (hs i).1,funext fun i => (hs i).2⟩
  choose! Y hY hOrd using scalar
  choose Z hZ hPair using polar
  let cap (s : ℝ) := (b-C.X s,C.X s)
  let W := stationCapProfileOf (fun j s => Y j (cap s)) (fun m i s => Z m (cap s) i)
  refine ⟨W,⟨Y,Z,?_,?_⟩,hOrd,?_⟩
  · intro j hj
    refine ⟨hY j hj,fun s _ => ?_⟩
    rw [show W j = _ from stationCapProfileOf_scalar _ _ j hj]
  · intro m
    refine ⟨hZ m,fun i s _ => ?_⟩
    rw [show W _ = _ from stationCapProfileOf_polar _ _ m i]
  · intro m i x hx
    exact ⟨congrFun (hPair m x hx).1 i,congrFun (hPair m x hx).2 i⟩

end QG.Scalar.Measurements.Stations
