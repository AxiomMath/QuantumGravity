import QG.Scalar.Measurements.Stations.Rays.StationPolarPairing
import QG.Scalar.Measurements.Stations.Ward.StationModePairs
import QG.Scalar.Measurements.Stations.Optics.StationRankCone

/-! Canonical pairing with the signed displacement in a coupled high mode. -/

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

/-- A classical polar solution, including the regular zero at the axis. -/
structure StationPolarField (b : ℝ) (A Z : QuotientPoint → Block2)
    (Y : QuotientPoint → Duo) : Prop where
  axis : ∀ s ∈ Icc 0 b, ContDiffAt ℝ 1 Y (s,0) ∧ Y (s,0) = 0
  wave : ∀ p : QuotientPoint, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
    ContDiffAt ℝ 2 Y p ∧ stationPolarOperator A Z Y p = 0

def StationPolarIndex.eigen (m : StationPolarIndex) : ℝ :=
  (m.1.val:ℝ)*(m.1.val+1)

theorem StationPolarIndex.six (m : StationPolarIndex) : 6 ≤ m.eigen := by
  have h : (2:ℝ) ≤ m.1.val := by exact_mod_cast m.1.property
  unfold StationPolarIndex.eigen
  nlinarith

/-- Canonical form of the pair at the equator. The test is the last argument. -/
def stationPolarAdvancedForm (b : ℝ) (A : QuotientPoint → Block2)
    (Y T : QuotientPoint → Duo) : ℝ :=
  let dt := fun (f : QuotientPoint → Duo) (z : QuotientPoint) => fderiv ℝ f z (1,0)
  ∫ r in (0:ℝ)..b, T (0,r) ⬝ᵥ facePolarMomentum (A (0,r)) (Y (0,r)) (dt Y (0,r)) -
    facePolarMomentum (A (0,r)) (T (0,r)) (dt T (0,r)) ⬝ᵥ Y (0,r)

/-- Each physical tensor-scalar displacement gives one field for all test profiles. -/
theorem StationRankCone.polarRead (C : StationRankCone D B θ u v H) :
    let E := C.P.realize hχ C.hz
    ∀ {J R A : Source}, Green c E.g E.field E.slab J R true →
      Green c E.g E.field E.slab J A false →
      ∀ (V : SeedMasterMove C.P hχ C.hz (A-R)) (m : StationPolarIndex),
        let j := seedMasterHighPair m.1.property m.2
        let L := stationPolarConnection C.P (D.bondi θ b) m.eigen
        let Z := stationPolarPotential C.P (D.bondi θ b) m.eigen
        ∃ Y : QuotientPoint → Duo, StationPolarField b L Z Y ∧
          (∀ i, ∀ s ∈ Ioo 0 E.B, Y (b-C.X s,C.X s) i = V.read modes (j i) s) ∧
          ∀ (G : Fin 2 → ℝ → ℝ) (T : QuotientPoint → Duo),
            StationPolarField b L Z T → T (0,b) = 0 →
            (∀ i, ∀ s ∈ Ioo 0 E.B, T (b-C.X s,C.X s) i = G i s) →
            stationPolarAdvancedForm b L Y T =
              -2 * ∑ i, ∫ s in (0:ℝ)..E.B, G i s * deriv (V.read modes (j i)) s := by
  intro E J R A hR hA V m j L Z
  obtain ⟨read,Y,axis,wave⟩ := C.chart.polarWave hχ C.hz hR hA V true modes m.1.property m.2
  have hY : StationPolarField b L Z Y := by
    refine ⟨axis,?_⟩
    intro p ht hd hr
    obtain ⟨_,h₁,h₂,_⟩ := wave p ht hd hr
    exact ⟨h₁,h₂⟩
  have cap (i : Fin 2) (s : ℝ) (hs : s ∈ Ioo 0 E.B) :
      Y (b-C.X s,C.X s) i = V.read modes (j i) s := by
    obtain ⟨hX,r,hr,he,hq⟩ := C.cap s hs
    have h := (wave (b-C.X s,C.X s) (sub_nonneg.mpr hX.2.le) (by simp) hX.1).1.eq_of_nhds
    rw [h,Function.comp_apply,hq]
    exact he ▸ (read i r (Ioo_subset_Ioc_self hr)).symm
  refine ⟨Y,hY,cap,?_⟩
  intro G T hT hr hg
  exact C.chart.polarPairing hχ C.hz C.cone m.six hT.axis axis hr hg cap hT.wave hY.wave

end QG.Scalar.Measurements.Stations
