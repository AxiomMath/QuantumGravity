import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCompareMoves
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphZero
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterSynthesisWave
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardCarrier
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardSwitch
import QG.Scalar.Measurements.NullFaces.Charts.FaceWardCurvedRim

/-! Realization of the tilted master data by a compact Ward source from the
local spacetime equations. The auxiliary homogeneous field drops out of
the physical reads for every choice of the two regular displacements. -/

noncomputable section

open Filter MeasureTheory Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b C : ℝ} {χ : Test} {θ : Param} {positive : Bool}
  {P : SeedDiamondRawInputs e z τ b} {hχ : Completion χ} {hz : Seed c χ θ z}
  {D : Diamond e b z} {a : QuotientPoint} {v w : Source}

/-- All normalized fields of a compact signed Green pair vanish as germs
at the rim, for the curved and the vacuum low modes as well. -/
theorem seedMaster_wave_rim
    (hS : Strict (P.realize hχ hz) C positive) (hv : positive = false → z = 0 ∧ θ.1 = 0) :
    let d := P.realize hχ hz
    ∀ {J R A : Source}, completeIn d J → Green c d.g d.field d.slab J R true →
      Green c d.g d.field d.slab J A false → ∀ (V : SeedMasterMove P hχ hz (A-R))
        (H : Harmonics) (j : ModeIndex), V.wave positive H j =ᶠ[𝓝 (0,P.rim)] 0 := by
  intro d J R A hJ hR hA V H
  obtain ⟨_,_,_,_,hZero⟩ := faceWard_seedGreenDifference_rim P hχ hz hJ hR hA
  refine seedMasterMove_wave_zero_of_germ hS hv V H ⟨P.rim_pos,le_rfl⟩ ?_
  intro n
  have hr : P.q (0,P.rim) = (0,b) := d.ends.2.2.2
  simpa only [radialMap,hr] using hZero n

/-- The slope bound precedes the finite data and the two signed Green
families. The source works for every regular Bondi move of its response. -/
theorem seedMaster_graphResponse (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let d := P.realize hχ hz
    Strict d C positive → (positive = false → z = 0 ∧ θ.1 = 0) → StationConeControl d →
    ∃ t > 0, ∀ s ∈ Ioc 0 t, ∀ O ⊆ Ioo 0 (s*P.rim) ×ˢ Ioo 0 P.rim,
      SeedMasterAnnularChart P hχ hz positive s O →
      (∀ p ∈ O, ∀ n : Space3, ‖n‖ = 1 → radialMap P.q p n ∈ d.domain) →
      ∀ {Y : ModeIndex → QuotientPoint → ℝ} (U : SeedMasterAmplitudeFamily P hχ hz positive s Y)
        (H : Harmonics), (∀ j, Y j =ᶠ[𝓝 (0,P.rim)] 0) →
      (∀ r ∈ Ioo 0 P.rim, ∀ n : Space3, ‖n‖ = 1 →
        let V := U.physical H
        ∀ᶠ q in 𝓝 (radialMap P.q (s*(P.rim-r),r) n),
          HasDerivAt (fun a : ℝ => fieldEq c (d.g + a • V.1) (d.field + a • V.2) q) 0 0) →
      ∀ E : StationEquatorFamily d, ∃ J : StationCompactSource d,
        ∀ V : SeedMasterMove P hχ hz (E.A J.slab-E.R J.slab),
        ∀ j, ∀ r ∈ Ioc 0 P.rim, V.wave positive H j =ᶠ[𝓝 (s*(P.rim-r),r)] Y j := by
  intro d hS hv hc
  obtain ⟨t,ht,hG⟩ := seedMaster_graphZero P hχ hz hS hv
  obtain ⟨u,hu,hSwitch⟩ := seedMaster_wardSwitch P hχ hz hc
  refine ⟨min (t/2) u,lt_min (half_pos ht) hu,?_⟩
  intro s hs O hStrip A hD Y U H hRim hEuler E
  have hs' : s ∈ Ioo 0 t := ⟨hs.1,(hs.2.trans (min_le_left _ _)).trans_lt (half_lt_self ht)⟩
  have hSub : seedMasterRayImage P O ⊆ d.domain := by
    rintro _ ⟨p,hp,n,hn,rfl⟩
    exact hD p hp n hn
  obtain ⟨v,hm,hc,hψ,hL,he⟩ := U.compactVariation H A
  obtain ⟨J,B,K,hK,hKO,hReg,hEq,hPast,hZero,hTilt⟩ :=
    hSwitch s ⟨hs.1,hs.2.trans (min_le_right _ _)⟩ O A.isOpen A.patch hStrip hSub
      (U.physical H) v hm hc hψ hL he hEuler E
  obtain ⟨S,R',A',_,hR',hA',rfl⟩ := seedMaster_wardCarrier_green hK
    (seedMasterRayImage_open P hχ hz A.isOpen A.patch) hKO hSub B hReg hEq hPast
  obtain ⟨W⟩ := P.signedGreen_masterMove hχ hz hR' hA'
  have hCut (j : ModeIndex) (r : ℝ) (hr : r ∈ Ioc 0 P.rim) : W.wave positive H j (0,r) = 0 :=
    (seedMasterMove_wave_zero_of_germ hS hv W H hr (fun n =>
      hZero r hr n.val (mem_sphere_zero_iff_norm.mp n.property)) j).eq_of_nhds
  have hW := (hG hR' hA' W H hCut).2 s hs'
  obtain ⟨hR,hA,_⟩ := E.green J.slab
  refine ⟨J,?_⟩
  intro V j r hr
  rcases hr.2.eq_or_lt with rfl | hlt
  · rw [sub_self,mul_zero]
    exact (seedMaster_wave_rim hS hv J.property hR hA V H j).trans (hRim j).symm
  have h : r ∈ Ioo 0 P.rim := ⟨hr.1,hlt⟩
  let p : QuotientPoint := (s*(P.rim-r),r)
  have hp : p ∈ O := (A.graph r h).1
  have hF (hf : positive = false) : P.fields.φ =ᶠ[𝓝 p] 0 :=
    (A.isOpen.eventually_mem hp).mono fun q hq => (A.flat hf q hq).2.2.2
  have hC (ht : positive = true) : ∃ L : SeedMasterLowChart P, p ∈ L.positive := by
    obtain ⟨L,hL⟩ := A.curved ht
    exact ⟨L,hL hp⟩
  have hV : seedMasterRegularSphere d (U.physical H) p := by
    intro n
    obtain ⟨hm,hf,_⟩ := (U.regular H A h (mem_sphere_zero_iff_norm.mp n.property)).self_of_nhds
    exact ⟨hm.of_le (by simp),hf.of_le (by simp)⟩
  have hRead := seedMaster_compareMoves P hχ hz positive H (A.patch hp) hF hC hR hA hR' hA'
    V W (U.bondi H) hV (fun n => hTilt r h n.val (mem_sphere_zero_iff_norm.mp n.property)) j
  refine hRead.trans ?_
  simpa only [add_zero] using (U.wave H A j r h).add (hW j r h)

end QG.Scalar.Measurements.Stations
