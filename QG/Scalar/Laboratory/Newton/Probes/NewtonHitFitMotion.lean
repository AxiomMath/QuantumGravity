import QG.Scalar.Laboratory.Newton.Probes.NewtonHitCentres
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFitted
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitMotion

/-! A common position floor on the fitted labels of the two arcs. `sp:II:dy:selected`,
`sp:II:dy:local-test` and `sp:II:dy:subtract`. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Canonical.RadialDelay (Bump Windows)
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000

variable {c : Constants} {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
    {D : Bool → NewtonLocalGroup c}
    {visible : ℕ} {K : Bool → ℕ → ℕ → Op completedHilbert} {C : ℝ}

/-- At every nonzero energy target choose the annular pairing first.
Its fixed margin detects the exact comoving drift for all later
bounds on the fitted mean, weight and energy. -/
theorem newton_hit_fitted (rot : NewtonLocalRotation Z D)
    (g : Bump) (s : Schedule) (stage : ℕ → ℕ) (A : Shear c) (hC : 0 ≤ C)
    (hidden : ∀ i, Hidden c visible (K i) C)
    (acts : ∀ i l, visible ≤ l → ∀ n, ActsOnHidden c (outerHiddenBand_measurable c l) n (K i n l)) :
    ∃ space₀ : ℕ → ℝ, ∀ space : ℕ → ℝ, space₀ ≤ space → ∀ first,
      NewtonHitFitted s visible first stage K (nearTest c g space) D A := by
  obtain ⟨G,hG,annular,centres⟩ := newton_hit_centres A
  obtain ⟨M,hM,modes,units⟩ := newton_hit_units c hG annular
  obtain ⟨P,hP,detect⟩ := newton_hit_detectors_of_modes c hM modes
  obtain ⟨floor,good⟩ := newton_hit_profile rot g s stage hidden acts hP
  refine ⟨floor,?_⟩
  intro space hSpace first y hy hyPos
  obtain ⟨w,hw,pair,δ,hδ,η,hη,margin⟩ := centres y hy hyPos
  obtain ⟨e,he,d,hd,unit⟩ := units w hw pair
  refine ⟨η,hη,?_⟩
  intro U b R hU hb hR
  have hm := mass_pos c
  have find := detect e he _ (mul_pos hd hδ) (b/(8*c.mass)) (8*U/c.mass) R
    (by positivity) (by positivity) (zero_lt_one.trans_le hR) 8
  have follow := newton_hit_follow (fun j p hp => ((hP j).2 p hp).1)
    (good space hSpace) hC hidden (nearTest_position c g space first) hU hb hU hR
  filter_upwards [find,follow] with L hit turn
  intro hL f hf hfE close F hF hwF hFE h65 ha hLo hHi v hv hvN hvG
  have overlap : d * δ ≤ |(pairAmp (dilate L F) (dilate L e)).re| := by
    rw [unit hL F]
    exact mul_le_mul_of_nonneg_left (margin hL hf hfE hFE close) hd.le
  apply turn hF hwF h65 ha hLo hHi v hvN hvG
  intro j lower upper
  obtain ⟨p,hp,input⟩ := hit j lower upper F hF
    ((newton_hit_label_norm hF (hwF 65)).trans h65) overlap
  exact ⟨p,hp,input v hv hvN⟩

end QG.Scalar.Laboratory
