import QG.Scalar.Scattering.Radial.SoftRadialPrice
import QG.Scalar.Scattering.Radial.SoftRadialPermutation
import QG.Scalar.Scattering.Radial.FastRadialUniform

/-! The first signed limit on an arbitrary marked band. The incoming
principal value acts on a smooth pair. Its error is small uniformly
on the full ordered test ball, including after Bose averaging. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel hiding transform
open Canonical.ActiveBands Canonical.RadialForms Canonical.LogMass

open private ordered_cartesian_labTimed from QG.Scalar.Scattering.Radial.FastRadialRescale
open private fastTimed_norm_labTimed from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm

variable {c : Constants} {x : Realized c} {U V : Set (Shell 2)} {F : Set (Sector 2)}
  {r R w : ℝ} {a t : ℕ → ℝ}

set_option maxHeartbeats 600000 in
/-- After extracting the signed stationary term, only the outgoing
principal-value residual requires a strong dual comparison. -/
theorem softRadial_incident (p : Packets x) (A : CollisionData) (hA : A.Rs ≤ 1/2)
    (d : Canonical.ActiveBands.Data) (o : Bool) (n : ℕ) (ϑ : Cutoff) (hw : WidthValid (some w))
    (h : Hard U V) (hF : SmoothPackets c F U) (hr : 0 < r) (R : ℝ)
    (ha : Tendsto a atTop (𝓝[>] 0)) (out : Bool)
    (ht : Tendsto (fun m => a m * t m) atTop (times out)) {ε : ℝ} (hε : 0 < ε) :
    let K := weightedMark A c o (d.angular n)
    let Q := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    let z := if out then Complex.I else -Complex.I
    ∀ᶠ m in atTop, ∀ u ∈ F, ∀ v : Sector 3, (∀ k ∉ Q, ∀ j, v k j = 0) →
      Ordered (cartesian c v) → normSector (cartesian c v) ≤ 1 →
      let X := rescalePacket (a m) (symmetrize u)
      let Y := softPacket (a m) v
      let T := labTimedSector (t m) X
      let E := timedActiveRadialResidual ϑ (some w) (t m) z Y
      readable p K X Y ∧ readable p K T E ∧
        ‖active p ϑ (some w) K T (labTimedSector (t m) (symmetrize Y)) +
          z/2 * entry p K X Y - entry p K T E / 4‖ < ε * a m ^ 3 := by
  intro K Q z
  have hz : conj z = -z := by cases out <;> simp [z]
  have hperm : SoftOutputPermutation K := fun hp hq => softWeightedMark_perm A c o _ hp hq
  obtain ⟨δ,hδ,hP,_,_⟩ := h.2.2
  have hlegs := fun k hk => (hP k hk).1
  obtain ⟨_,_,hU⟩ := softAngularInput_smooth h.1 hF
  obtain ⟨_,_,hTimed⟩ := fastTimed_uniform_norm p h.1 hδ hlegs hF
  obtain ⟨L,hL,hprice⟩ := softRadial_price p A hA d o n (softInput_enclosure h) hr R
  let η := ε / (L+1)
  have hη : 0 < η := by unfold η; positivity
  have ha' : ∀ᶠ m in atTop, 0 < a m := ha.eventually self_mem_nhdsWithin
  have hlim := timedActiveRadialResidual_uniform p ϑ hw le_rfl h.1 hδ hlegs hF a t ha' out ht η hη
  filter_upwards [ha',ha.eventually hprice,hlim] with m hm hb he u hu v hv hv₀ hv₁ X Y T E
  obtain ⟨hX,hT⟩ := hTimed _ hm u hu
  have hT' := (hT (t m)).1
  have hY := ordered_softPacket c hm v hv₀
  have hS := ordered_cartesian_labTimed c (t m) hY
  have hw' : 0 < w ∧ w ≤ 1 := hw
  have h₀ := (hb (hU _ hu).2.2 hv hw'.2 (.refl hw'.1.le X) (.refl hw'.1.le Y) hX.1 hY.1).1
  have h₁ := (hb (hU _ hu).2.2 hv hw'.2 (.lab hw'.1.le (t m) X) (.residual ϑ hw'.1 (t m) z Y)
    hT'.1 (fastTimed_residual_memLp c ϑ hw (by decide) hY (t m) z)).1
  have h₂ := hb (hU _ hu).2.2 hv hw'.2 (.residual ϑ hw'.1 (t m) z X) (.lab hw'.1.le (t m) Y)
    (fastTimed_residual_memLp c ϑ hw le_rfl hX (t m) z) hS.1
  have h₃ := (hb (hU _ hu).2.2 hv hw'.2 (.lab hw'.1.le (t m) X) (.timed ϑ hw'.1 (t m) Y)
    hT'.1 (occupationRadialTransform_memLp_norm c ϑ hw (n := 1) hS).1).1
  have h₄ := (hb (hU _ hu).2.2 hv hw'.2 (.timed ϑ hw'.1 (t m) X) (.lab hw'.1.le (t m) Y)
    (occupationRadialTransform_memLp_norm c ϑ hw (n := 0) hT').1 hS.1).1
  refine ⟨h₀,h₁,?_⟩
  let Z := timedActiveRadialResidual ϑ (some w) (t m) z X
  let S := labTimedSector (t m) Y
  have hY₂ : normSector (cartesian c S) ≤ 2 := by
    rw [fastTimed_norm_labTimed, normSector_softPacket c hm]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) hv₁).trans (by
      apply Real.sqrt_le_iff.mpr
      norm_num)
  have he' : normSector (cartesian c Z) ≤ η := (he _ hu).le
  have hbound : ‖entry p K Z S‖ ≤ ε * a m ^ 3 * 2 := by
    refine h₂.2.trans ?_
    calc
      _ ≤ (L+1) * a m^3 * η * 2 := by
        gcongr
        · exact Real.sqrt_nonneg _
        · exact Real.sqrt_nonneg _
        · exact le_add_of_nonneg_right zero_le_one
      _ = _ := by unfold η; field_simp
  rw [hperm.active p ϑ hw T hY (t m) h₃ h₄,
    timed_activeRadial_entry_split p le_rfl (by decide) ϑ (some w) K X Y (t m) z hz h₀ h₁ h₂.1]
  change ‖-(z/2) * entry p K X Y + (entry p K T E - entry p K Z S)/4 +
    z/2 * entry p K X Y - entry p K T E/4‖ < _
  rw [show -(z/2) * entry p K X Y + (entry p K T E - entry p K Z S)/4 +
    z/2 * entry p K X Y - entry p K T E/4 = -(entry p K Z S)/4 by ring, norm_div,norm_neg]
  norm_num
  linarith [show 0 < ε * a m ^ 3 by positivity]

end QG.Scalar.Scattering
