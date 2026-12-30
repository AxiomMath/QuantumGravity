import QG.Scalar.Measurements.Stations.Ward.StationWardPolar
import QG.Scalar.Measurements.Stations.Rays.StationScalarPairing
import QG.Scalar.Measurements.Stations.Waves.StationWaveAdvancedFlux

/-! The signed equatorial pairing for the prescribed physical Ward density. -/

noncomputable section

open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped InnerProductSpace ContDiff Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open Barriers (modes)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {u v : QuotientPoint → ℝ} {H : Amp → FaceAffineL2 (B.D θ).B}

/-- Scalar and polar solutions with one prescribed trace on the physical cap. -/
structure StationCapField (C : StationRankCone D B θ u v H) (G : Profile) where
  scalar : ModeIndex → QuotientPoint → ℝ
  polar : StationPolarIndex → QuotientPoint → Duo
  ordinary : ∀ j : ModeIndex, j.type = .odd ∨ j.degree < 2 →
    StationWaveField b 0 0 (stationScalarPotential C.P (D.bondi θ b) u v j)
      (scalar j) (fun _ r => scalar j (b-r,r)) ∧
    ∀ s ∈ Ioo 0 (C.P.realize hχ C.hz).B, scalar j (b-C.X s,C.X s) = G j s
  coupled : ∀ m : StationPolarIndex,
    StationPolarField b (stationPolarConnection C.P (D.bondi θ b) m.eigen)
      (stationPolarPotential C.P (D.bondi θ b) m.eigen) (polar m) ∧
    ∀ i, ∀ s ∈ Ioo 0 (C.P.realize hχ C.hz).B,
      polar m (b-C.X s,C.X s) i = G (seedMasterHighPair m.1.property m.2 i) s

variable {C : StationRankCone D B θ u v H} {G W : Profile}

/-- Vanishing of the test at the outer corner. -/
def StationCapField.zeroRim (T : StationCapField C G) : Prop :=
  (∀ j : ModeIndex, j.type = .odd ∨ j.degree < 2 → T.scalar j (0,b) = 0) ∧
  ∀ m, T.polar m (0,b) = 0

/-- Equatorial symplectic form, using both components of each included polar pair. -/
def StationCapField.form (Y : StationCapField C W) (T : StationCapField C G)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex) : ℝ :=
  (∑ j ∈ S, stationWaveAdvancedForm 0 b (Y.scalar j) (T.scalar j)) +
    ∑ m ∈ P, stationPolarAdvancedForm b (stationPolarConnection C.P (D.bondi θ b) m.eigen)
      (Y.polar m) (T.polar m)

/-- The physical response is chosen once per annular input. For every smooth finite
test the initial form is minus twice the affine density pairing. -/
theorem StationRankCone.greenForms (C : StationRankCone D B θ u v H) (f : Amp)
    (hf : Annular f) :
    let E := C.P.realize hχ C.hz
    let hb := E.regular.2.2.2.2.2.2.1
    ∃ w : Label, amplitude c.hbar w = f ∧
      ∃ J R A, Green c E.g E.field E.slab J R true ∧ Green c E.g E.field E.slab J A false ∧
        A-R = faceWardVariation E w ∧ ∃ V : SeedMasterMove C.P hχ C.hz (A-R),
        ∃ Y : StationCapField C (V.read modes),
          ∀ (G : Profile) (s : Finset ModeIndex) (hG : smoothList G (Ioo 0 E.B)),
            Function.support G ⊆ ↑s →
            ∀ (S : Finset ModeIndex) (P : Finset StationPolarIndex),
              (∀ j ∈ S, j.type = .odd ∨ j.degree < 2) →
              (∀ g : ModeIndex → ℝ, Function.support g ⊆ ↑s →
                ∑ j ∈ s, g j = (∑ j ∈ S, g j) +
                  ∑ m ∈ P, ∑ i, g (seedMasterHighPair m.1.property m.2 i)) →
              ∀ T : StationCapField C G, T.zeroRim →
                Y.form T S P =
                  -2 * ⟪facePosition hb (faceEnergyDomain_smooth (positive := true) hb hG),
                    C.U f⟫_ℝ := by
  classical
  intro E hb
  obtain ⟨w,hw,J,R,A,hR,hA,hV,V,hWard⟩ := C.ward f hf
  choose! Y hScalar hTrace hFirst using
    C.chart.scalarPairing hχ C.hz C.L C.inside C.strict C.cone C.cap hR hA V modes
  choose Z hPolar hCap hSecond using C.polarRead hR hA V
  let X : StationCapField C (V.read modes) :=
    ⟨Y,Z,fun j hj => ⟨hScalar j hj,hTrace j hj⟩,fun m => ⟨hPolar m,hCap m⟩⟩
  refine ⟨w,hw,J,R,A,hR,hA,hV,V,X,?_⟩
  intro G s hG hs S P ho hSplit T hT
  let g (j : ModeIndex) := ∫ t in (0:ℝ)..E.B, G j t * deriv (V.read modes j) t
  have hg : Function.support g ⊆ ↑s := by
    intro j hj
    by_contra h
    have h0 : G j = 0 := Function.notMem_support.mp (fun h' => h (hs h'))
    exact hj (by simp [g,h0])
  rw [← hWard G s hG hs,hSplit g hg,mul_add,Finset.mul_sum,Finset.mul_sum]
  unfold StationCapField.form
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hReg,hEq⟩ := T.ordinary j (ho j hj)
    rw [stationWaveAdvancedForm,sub_zero]
    exact hFirst j (ho j hj) (G j) (T.scalar j) hReg (hT.1 j (ho j hj)) hEq
  · refine Finset.sum_congr rfl fun m _ => ?_
    obtain ⟨hReg,hEq⟩ := T.coupled m
    exact hSecond m (fun i => G (seedMasterHighPair m.1.property m.2 i)) (T.polar m)
      hReg (hT.2 m) hEq

/-- In particular take just the ordinary modes and the high pairs meeting the list. -/
theorem StationRankCone.greenPairing (C : StationRankCone D B θ u v H) (f : Amp)
    (hf : Annular f) :
    let E := C.P.realize hχ C.hz
    let hb := E.regular.2.2.2.2.2.2.1
    ∃ w : Label, amplitude c.hbar w = f ∧
      ∃ J R A, Green c E.g E.field E.slab J R true ∧ Green c E.g E.field E.slab J A false ∧
        A-R = faceWardVariation E w ∧ ∃ V : SeedMasterMove C.P hχ C.hz (A-R),
        ∃ Y : StationCapField C (V.read modes),
          ∀ (G : Profile) (s : Finset ModeIndex) (hG : smoothList G (Ioo 0 E.B)),
            Function.support G ⊆ ↑s →
            ∃ (S : Finset ModeIndex) (P : Finset StationPolarIndex),
              (∀ j ∈ S, j.type = .odd ∨ j.degree < 2) ∧ S ⊆ s ∧
              (∀ m ∈ P, ∃ i, seedMasterHighPair m.1.property m.2 i ∈ s) ∧
              ∀ T : StationCapField C G, T.zeroRim →
                Y.form T S P =
                  -2 * ⟪facePosition hb (faceEnergyDomain_smooth (positive := true) hb hG),
                    C.U f⟫_ℝ := by
  intro E hb
  obtain ⟨w,hw,J,R,A,hR,hA,hV,V,Y,read⟩ := C.greenForms f hf
  refine ⟨w,hw,J,R,A,hR,hA,hV,V,Y,?_⟩
  intro G s hG hs
  obtain ⟨S,P,ho,hS,hP,hSplit⟩ := stationModePairs s
  exact ⟨S,P,ho,fun _ hj => hS _ hj,hP,read G s hG hs S P ho hSplit⟩

end QG.Scalar.Measurements.Stations
