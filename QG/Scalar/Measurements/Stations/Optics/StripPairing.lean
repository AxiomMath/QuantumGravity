import QG.Scalar.Measurements.Stations.Optics.TranslatedLegendre
import QG.Scalar.Fields.Peierls.WaitCausalLegendreConservation

/-! The full signed Legendre identity at the original equator. -/

noncomputable section
open Filter Set MeasureTheory QG.ScalarModel
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Fields
open QG.Geometry.Hamiltonian (pairing)
open private faceTimeTranslate_smooth from QG.Scalar.Measurements.NullFaces.Operators.FaceGreenTranslation
open private fieldEq_germ from QG.Scalar.Integration.Charts.Proper
open private boundaryLegendreDirection_neg pairing_neg_right
  from QG.Scalar.Measurements.NullFaces.Flux.FaceEquatorialMasterGreen
open private strip_dates strip_complete green_eqOn carrier_translate
  from QG.Scalar.Measurements.Stations.Optics.StripGreen

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z} {K R A : Source}

/-- No date ordering of the compact source relative to zero is needed.
The same R and A are used for all homogeneous spacetime variations. -/
theorem strip_legendre (hτ : 0 < τ) (hSlab : D.slab = Ioo (-τ) τ)
    (hd : Canonical.Regular e (stripHistory z τ)) (hK : CompleteSource D.g D.field D.slab K)
    (hR : Green c D.g D.field D.slab K R true)
    (hA : Green c D.g D.field D.slab K A false)
    (hRC : stripCarrier D.slab R) (hAC : stripCarrier D.slab A)
    (W : Source)
    (hW : ∀ n : ℕ, ContDiffOn ℝ n W.1 (Prod.fst ⁻¹' D.slab) ∧
      ContDiffOn ℝ n W.2 (Prod.fst ⁻¹' D.slab))
    (hEq : ∀ p : Four, p.1 ∈ D.slab → (W.1 p).IsSymm ∧
      HasDerivAt (fun s : ℝ => fieldEq c (D.g + s • W.1) (D.field + s • W.2) p) 0 0) :
    sourcePair D.g K W = fullCanonicalForm
      (fun y => boundaryLegendreDirection c D.g D.field W (0,y))
      (fun y => boundaryLegendreDirection c D.g D.field (A - R) (0,y)) := by
  let d := stripHistory z τ
  let I := ScalarModel.interior d 1
  let g := Canonical.waitMetric e d 1
  let φ := Canonical.waitScalar e d 1
  let T := faceTimeTranslate (-τ)
  let V := faceTranslateSource (-τ)
  have hI : (fun t : ℝ => t + -τ) ⁻¹' D.slab = I := by
    rw [hSlab,(strip_dates z hτ).1]
  have h0 : τ ∈ I := by
    rw [← hI,hSlab]
    change τ + -τ ∈ Ioo (-τ) τ
    exact ⟨by linarith,by linarith⟩
  have hT (p : Four) (hp : p.1 ∈ I) : (T p).1 ∈ D.slab := by
    rw [← hI] at hp
    exact hp
  obtain ⟨hg,hφ⟩ := stripHistory_fields D hτ hd
  have hloc (p : Four) (hp : p.1 ∈ I) :
      g =ᶠ[𝓝 p] D.g ∘ T ∧ φ =ᶠ[𝓝 p] D.field ∘ T := by
    have ho : IsOpen I := isOpen_Ioo
    have hn := (ho.preimage (continuous_fst : Continuous (Prod.fst : Four → ℝ))).mem_nhds hp
    exact ⟨mem_of_superset hn fun _ h => hg h,mem_of_superset hn fun _ h => hφ h⟩
  have hGreen {X : Source} {f : Bool} (h : Green c D.g D.field D.slab K X f) :
      Green c g φ I (V K) (V X) f := by
    have ht := faceGreen_translate h (-τ)
    rw [hI] at ht
    exact green_eqOn isOpen_Ioo hg.symm hφ.symm ht
  have hCarry {X : Source} (h : stripCarrier D.slab X) : WaitSpatialCarrier d 1 (V X) := by
    intro l u hsub
    change Icc l u ⊆ I at hsub
    rw [← hI] at hsub
    exact carrier_translate (-τ) h hsub
  have hW' (n : ℕ) : ContDiffOn ℝ n (V W).1 (Prod.fst ⁻¹' I) ∧
      ContDiffOn ℝ n (V W).2 (Prod.fst ⁻¹' I) :=
    ⟨(hW n).1.comp (faceTimeTranslate_smooth (-τ) n).contDiffOn hT,
     (hW n).2.comp (faceTimeTranslate_smooth (-τ) n).contDiffOn hT⟩
  have hEq' (p : Four) (hp : p.1 ∈ I) : ((V W).1 p).IsSymm ∧
      HasDerivAt (fun s : ℝ => fieldEq c (g + s • (V W).1) (φ + s • (V W).2) p) 0 0 := by
    obtain ⟨hs,he⟩ := hEq _ (hT p hp)
    obtain ⟨hgm,hφm⟩ := hloc p hp
    refine ⟨hs, ?_⟩
    convert he using 1
    funext s
    exact (fieldEq_germ c (hgm.add (EventuallyEq.rfl (f := s • (V W).1)))
      (hφm.add (EventuallyEq.rfl (f := s • (V W).2)))).trans
      (faceFieldEq_translate c (-τ) (D.g + s • W.1) (D.field + s • W.2) p)
  have H := wait_causalDifferenceLegendre_allSlices e hd
    (show 1 < d.length by simp [d,stripHistory]) (strip_complete D hτ hSlab hd hK)
    (hGreen hR) (hGreen hA) (hCarry hRC) (hCarry hAC) hW' hEq' τ h0
  have hPair : sourcePair g (V K) (V W) = sourcePair D.g K W :=
    sourcePair_shift (a := -τ) hK (by rw [hI]; exact hg) W
  have hLeg (X : Source) (y : Space3) :
      boundaryLegendreDirection c g φ (V X) (τ,y) =
      boundaryLegendreDirection c D.g D.field X (0,y) := by
    obtain ⟨h₁,h₂⟩ := hloc (τ,y) h0
    have hdate : faceTimeTranslate (-τ) (τ,y) = (0,y) := by ext <;> simp
    rw [← hdate]
    exact legendre_shift c X h₁ h₂
  rw [← hPair,H,fullCanonicalForm,← integral_neg]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  change -pairing (boundaryLegendreDirection c g φ (V W) (τ,y))
    (boundaryLegendreDirection c g φ (V (R-A)) (τ,y)) =
      pairing (boundaryLegendreDirection c D.g D.field W (0,y))
        (boundaryLegendreDirection c D.g D.field (A-R) (0,y))
  rw [hLeg,hLeg,show A - R = -(R - A) by abel,boundaryLegendreDirection_neg,pairing_neg_right]

end QG.Scalar.Measurements.Stations
