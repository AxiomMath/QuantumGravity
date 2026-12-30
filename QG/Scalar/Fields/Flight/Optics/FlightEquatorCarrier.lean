import QG.Scalar.Measurements.Stations.Variation.StationEnergyFamily
import QG.Scalar.Measurements.Stations.Rays.StationIncidentSource
import QG.Scalar.Measurements.Stations.Optics.StripPairing
import QG.Scalar.Fields.Peierls.WaitLegendreCarrier

/-! A common compact carrier for the four equatorial Legendre slots. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open private negDirection boundaryLegendreDirection_neg from QG.Scalar.Measurements.NullFaces.Flux.FaceEquatorialMasterGreen
open private strip_dates green_eqOn carrier_translate from QG.Scalar.Measurements.Stations.Optics.StripGreen

set_option autoImplicit false

/-- The actual advanced-minus-retarded second slot has continuous
equatorial entries with one compact spatial carrier. -/
theorem flight_equator_carrier {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b τ : ℝ} {D : Canonical.Null.Diamond e b z}
    (hτ : 0 < τ) (hSlab : D.slab = Ioo (-τ) τ) (hd : Canonical.Regular e (stripHistory z τ))
    (W : StationEnergyFamily D true) (J : StationCompactSource D) :
    let U := fun y : Space3 => boundaryLegendreDirection c D.g D.field (W.A J.slab-W.R J.slab) (0,y)
    (∀ i j, Continuous (fun y => (U y).metric i j)) ∧
      (∀ i j, Continuous (fun y => (U y).momentum i j)) ∧
      Continuous (fun y => (U y).phi) ∧ Continuous (fun y => (U y).pi) ∧
      ∃ K : Set Space3, IsCompact K ∧ ∀ y ∉ K, U y = ⟨0,0,0,0⟩ := by
  intro U
  let R := W.R J.slab
  let A := W.A J.slab
  obtain ⟨hR, hA, hRC, hAC⟩ := W.green J.slab
  let d := stripHistory z τ
  let I := ScalarModel.interior d 1
  let g := Canonical.waitMetric e d 1
  let φ := Canonical.waitScalar e d 1
  let T := faceTimeTranslate (-τ)
  let V := faceTranslateSource (-τ)
  have hI : (fun t : ℝ => t + -τ) ⁻¹' D.slab = I := by
    rw [hSlab, (strip_dates z hτ).1]
  have h0 : τ ∈ I := by
    rw [← hI, hSlab]
    change τ + -τ ∈ Ioo (-τ) τ
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hg, hφ⟩ := stripHistory_fields D hτ hd
  have hGreen {X : Source} {f : Bool} (h : Green c D.g D.field D.slab J.slab.val X f) :
      Green c g φ I (V J.slab.val) (V X) f := by
    have ht := faceGreen_translate h (-τ)
    rw [hI] at ht
    exact green_eqOn isOpen_Ioo hg.symm hφ.symm ht
  have hCarry {X : Source} (h : stripCarrier D.slab X) : WaitSpatialCarrier d 1 (V X) := by
    intro l u hsub
    change Icc l u ⊆ I at hsub
    rw [← hI] at hsub
    exact carrier_translate (-τ) h hsub
  obtain ⟨hm, hp, hq, hπ, K, hK, hZero⟩ := wait_causalDifferenceLegendre_compact e hd
    (show 1 < d.length by simp [d, stripHistory]) (hGreen hR) (hGreen hA) (hCarry hRC) (hCarry hAC) h0
  let L (y : Space3) := boundaryLegendreDirection c g φ (V R - V A) (τ,y)
  have hU : U = fun y => negDirection (L y) := by
    funext y
    have hOpen : IsOpen (Prod.fst ⁻¹' I : Set Four) := isOpen_Ioo.preimage continuous_fst
    have hNear := hOpen.mem_nhds (show (τ,y) ∈ (Prod.fst ⁻¹' I : Set Four) from h0)
    have hgerm : g =ᶠ[𝓝 (τ,y)] D.g ∘ T := mem_of_superset hNear fun _ h => hg h
    have hφgerm : φ =ᶠ[𝓝 (τ,y)] D.field ∘ T := mem_of_superset hNear fun _ h => hφ h
    have hLeg : L y = boundaryLegendreDirection c D.g D.field (R-A) (0,y) := by
      have hdate : T (τ,y) = (0,y) := by ext <;> simp [T]
      rw [← hdate]
      exact legendre_shift c (R-A) hgerm hφgerm
    change boundaryLegendreDirection c D.g D.field (A-R) (0,y) = _
    rw [show A-R = -(R-A) by abel, boundaryLegendreDirection_neg, hLeg]
  rw [hU]
  refine ⟨fun i j => ?_, fun i j => ?_, ?_, ?_, K, hK, fun y hy => ?_⟩
  · change Continuous (fun y : Space3 => -(L y).metric i j)
    exact (hm i j).continuous.neg
  · change Continuous (fun y : Space3 => -(L y).momentum i j)
    exact (hp i j).continuous.neg
  · exact hq.continuous.neg
  · exact hπ.continuous.neg
  · change negDirection (L y) = _
    simp [negDirection, show L y = ⟨0,0,0,0⟩ from hZero y hy]

end QG.Scalar.Fields
