import QG.Scalar.Fields.Flight.Optics.FlightConeTransport
import QG.Scalar.Measurements.NullFaces.Curvature.StationMarkedRead
import QG.Scalar.Measurements.Stations.Optics.StationOpticalTranslate

/-! The prescribed density on a marked face is also its density in the wide chart. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open QG.Scalar.Laboratory QG.Scalar.Fields
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Barriers (modes)
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

private theorem stationMarked_integral {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (he : b = d)
    (T : Amp → FaceAffineL2 b) (U : Amp → FaceAffineL2 d) (hu : HEq T U) (f : Amp) (Y Z : Profile)
    (h : ∀ j, EqOn (Y j) (Z j) (Ioo 0 b))
    (hT : ∀ (G : Profile) (s : Finset ModeIndex) (hG : smoothList G (Ioo 0 b)),
      Function.support G ⊆ ↑s →
      (∑ j ∈ s, ∫ t in (0:ℝ)..b, G j t * deriv (Y j) t) =
        ⟪facePosition hb (faceEnergyDomain_smooth (positive := true) hb hG),T f⟫_ℝ) :
    ∀ (G : Profile) (s : Finset ModeIndex) (hG : smoothList G (Ioo 0 d)),
      Function.support G ⊆ ↑s →
      (∑ j ∈ s, ∫ t in (0:ℝ)..d, G j t * deriv (Z j) t) =
        ⟪facePosition hd (faceEnergyDomain_smooth (positive := true) hd hG),U f⟫_ℝ := by
  subst d
  cases (eq_of_heq hu)
  intro G s hG hs
  refine Eq.trans ?_ (hT G s hG hs)
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_of_le hb.le,intervalIntegral.integral_of_le hb.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have he : Y j =ᶠ[𝓝 t] Z j := (isOpen_Ioo.eventually_mem ht).mono fun _ hu => h j hu
  exact congrArg (G j t * ·) he.deriv_eq.symm

private theorem stationMarked_energy {c : Constants} {b d : ℝ}
    (hb : 0 < b) (hd : 0 < d) (he : b = d) (T : Amp → FaceAffineL2 b) :
    ∃ U : Amp → FaceAffineL2 d, HEq T U ∧
      ∀ (I : Band) (M : ℝ), FlightConeEnergy c I M hd U ↔ FlightConeEnergy c I M hb T := by
  subst d
  exact ⟨T,HEq.rfl,fun _ _ => Iff.rfl⟩

private theorem stationMarked_raw {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {z : Label} {τ b C : ℝ} {χ : Test} {θ : Param}
    (P E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (hq : ∀ r ∈ Ioc 0 P.rim, P.q =ᶠ[𝓝 (0,r)] E.q) :
    let D := P.realize hχ hz
    let D' := E.realize hχ hz
    Strict D C true → ∀ T : Amp → FaceAffineL2 D.B, FlightWardRead P hχ hz T →
    EqOn D.affine D'.affine (Icc 0 D.rim) ∧ Strict D' C true ∧
      D.B = D'.B ∧ ∃ U : Amp → FaceAffineL2 D'.B, HEq T U ∧
        FlightWardRead E hχ hz U ∧ ∀ (I : Band) (M : ℝ),
          FlightConeEnergy c I M D'.regular.2.2.2.2.2.2.1 U ↔
            FlightConeEnergy c I M D.regular.2.2.2.2.2.2.1 T := by
  intro D D' hS T hWard
  obtain ⟨clock,hB,hS',same⟩ := stationMarkedRead P E hχ hz hq hS
  have h₁ : 0 < D.B := D.regular.2.2.2.2.2.2.1
  have h₂ : 0 < D'.B := D'.regular.2.2.2.2.2.2.1
  obtain ⟨U,hU,hCompare⟩ := stationMarked_energy (c := c) h₁ h₂ hB T
  have hReadU : FlightWardRead E hχ hz U := by
    intro f hf
    obtain ⟨w,hw,J,R,S,hR,hA,hMove,V,hRead⟩ := hWard f hf
    obtain ⟨W⟩ := E.signedGreen_masterMove hχ hz hR hA
    have hVal := stationMarked_integral h₁ h₂ hB T U hU f (V.read modes) (W.read modes)
      (same hR hA V W modes) hRead
    exact ⟨w,hw,J,R,S,hR,hA,hMove,W,hVal⟩
  exact ⟨clock,hS',hB,U,hU,hReadU,hCompare⟩

/-- Keep the original annular direction, label, two Green solutions and
density. Any positive comparison on this optical realization applies
to the prescribed diamond with the same band and constant. -/
theorem StationOpticalSlice.marked {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {z : Label} {τ ε b C : ℝ} {χ : Test} {θ : Param}
    {F : QuotientPoint → QuotientPoint}
    (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    (hχ : Completion χ) (hz : Seed c χ θ z)
    (D : Diamond e b z) (hS : Strict D C true) (hb : 2*b < ε)
    (hArc : ∀ r ∈ Icc 0 D.rim, D.q (0,r) ∈ Icc 0 (2*b) ×ˢ Icc 0 b)
    (E : SeedDiamondRawInputs e z τ b) (hE : E.q = A.raw b)
    {T : Amp → FaceAffineL2 D.B} (hT : FlightWardOn D hχ θ τ T) :
    let D' := E.realize hχ hz
    EqOn D.affine D'.affine (Icc 0 D.rim) ∧ Strict D' C true ∧
      D.B = D'.B ∧ ∃ U : Amp → FaceAffineL2 D'.B, HEq T U ∧
        FlightWardRead E hχ hz U ∧ ∀ (I : Band) (M : ℝ),
          FlightConeEnergy c I M D'.regular.2.2.2.2.2.2.1 U ↔
            FlightConeEnergy c I M D.regular.2.2.2.2.2.2.1 T := by
  rcases hT with ⟨P,hSeed,rfl,hWard⟩
  apply stationMarked_raw P E hχ hz _ hS T hWard
  intro r hr
  filter_upwards [A.translate hχ hz P hb hArc b r hr] with p hp
  rw [hE]
  rw [sub_self,add_zero] at hp
  exact hp

end QG.Scalar.Measurements.Stations
