import QG.Scalar.Scattering.Clustering.FastConversionSpecies
import QG.Scalar.Scattering.Radial.SoftRadialSource

/-! Locality of the two active radial entries on spatial-total fibres. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel hiding transform
open Canonical.LogMass

open private fastConversion_transform_congr from QG.Scalar.Scattering.Clustering.FastConversionSpecies

private theorem softSlice_ordered_indicator {c : Constants} {A : Set (Shell 2)}
    {f : Sector 2} (hA : MeasurableSet A) (hf : Ordered (cartesian c f)) :
    Ordered (cartesian c (A.indicator f)) := by
  let D : Set (Shell 2) := (fun q : Shell 2 => c.hbar • q) ⁻¹' A
  have hD : MeasurableSet D := hA.preimage (measurable_const_smul c.hbar)
  have he : cartesian c (A.indicator f) = D.indicator (cartesian c f) := by
    funext q i
    by_cases hq : c.hbar • q ∈ A <;> simp [D, cartesian, hq]
  rw [he]
  refine ⟨fun i => ?_, ?_⟩
  · convert (hf.1 i).indicator hD.nullMeasurableSet using 1
    funext q
    by_cases hq : q ∈ D <;> simp [hq]
  · filter_upwards [hf.2] with q hq i j
    by_cases hmem : q ∈ D
    · simpa only [indicator_of_mem hmem] using hq i j
    · simp [indicator_of_notMem hmem, Screen]

private theorem softSlice_transform_fibre (ϑ : Cutoff) (w : Option ℝ)
    {q : Shell 2} (hq : massShell q) {f g : Sector 2}
    (h : ∀ z, (total z).2 = (total q).2 → f z = g z) :
    transform ϑ w f q = transform ϑ w g q := by
  have hshape := total_restShape q (future_total_of_massShell hq)
  have hIntegrand (i : Spins 2) (y : ℝ) :
      radialIntegrand ϑ w f q i y = radialIntegrand ϑ w g q i y := by
    have hz : (total (shellAt (restShape q) (massAt ϑ y)
        (momentumAt ϑ (total q).2 y))).2 = (total q).2 := by
      rw [total_shellAt_momentumAt ϑ _ hshape]
      rfl
    simp only [radialIntegrand, restWave, h _ hz]
  have hTruncated (ε : ℝ) (i : Spins 2) :
      truncated ϑ w ε f q i = truncated ϑ w ε g q i := by
    simp only [truncated, hIntegrand]
  funext i
  simp only [transform, hTruncated]

private theorem softSlice_transform_fibre_zero (ϑ : Cutoff) {w : ℝ} (hw : 0 < w)
    {q : Shell 2} {f : Sector 2} (h : ∀ z, (total z).2 = (total q).2 → f z = 0) :
    transform ϑ (some w) f q = 0 := by
  funext i
  by_contra hi
  obtain ⟨z, j, hj, _, hz⟩ := softRadialSource ϑ hw (p := q) (i := i) hi
  exact hj (by simp [h z hz.2.2.1.symm])

/-- Both principal-value orders may be restricted to the portions of the input
supports that meet the opposite support at the same spatial total. -/
theorem softSlice_local {c : Constants} {x : Realized c} (p : Packets x)
    (ϑ : Canonical.LogMass.Cutoff) {w : ℝ} (hw : WidthValid (some w)) (K : KernelRS 2 2)
    {P Q E F : Set (Shell 2)} (hE : MeasurableSet E) (hF : MeasurableSet F) {u v : Sector 2}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (hs : ∀ᵐ q ∂volume, u q ≠ 0 → q ∈ P) (ht : ∀ᵐ q ∂volume, v q ≠ 0 → q ∈ Q)
    (h : ∀ q ∈ P, ∀ z ∈ Q, (total q).2 = (total z).2 → q ∈ E ∧ z ∈ F) :
    Canonical.RadialForms.active p ϑ (some w) K u v =
      Canonical.RadialForms.active p ϑ (some w) K (E.indicator u) (F.indicator v) := by
  let U := P.indicator u
  let V := Q.indicator v
  let T := transform ϑ (some w) (n := 2)
  have huU : u =ᵐ[volume] U := hs.mono fun q hq => by
    by_cases hqP : q ∈ P
    · simp [U, hqP]
    · simp [U, hqP, not_ne_iff.mp (mt hq hqP)]
  have hvV : v =ᵐ[volume] V := ht.mono fun q hq => by
    by_cases hqQ : q ∈ Q
    · simp [V, hqQ]
    · simp [V, hqQ, not_ne_iff.mp (mt hq hqQ)]
  have hIndCongr (A : Set (Shell 2)) {f g : Sector 2} (he : f =ᵐ[volume] g) :
      A.indicator f =ᵐ[volume] A.indicator g := he.mono fun q hq => by
    by_cases hqA : q ∈ A <;> simp [hqA, hq]
  have hLaw := p.coarea 2 2 (by decide) (by decide)
  obtain ⟨hL, hR⟩ := ae_shell_projections hLaw (local_marginals hLaw)
  have hEntryCongr {f f' g g' : Sector 2} (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') :
      Canonical.RadialForms.entry p K f g = Canonical.RadialForms.entry p K f' g' := by
    apply integral_congr_ae
    filter_upwards [hL.ae hf, hR.ae hg] with z hzf hzg
    simp only [contraction, hzf, hzg]
  have hActiveCongr {f f' g g' : Sector 2} (hf : Ordered (cartesian c f))
      (hg : Ordered (cartesian c g)) (hef : f =ᵐ[volume] f') (heg : g =ᵐ[volume] g') :
      Canonical.RadialForms.active p ϑ (some w) K f g =
        Canonical.RadialForms.active p ϑ (some w) K f' g' := by
    unfold Canonical.RadialForms.active
    rw [hEntryCongr hef (fastConversion_transform_congr ϑ hw hg heg),
      hEntryCongr (fastConversion_transform_congr ϑ hw hf hef) heg]
  rw [hActiveCongr hu hv huU hvV, hActiveCongr (softSlice_ordered_indicator hE hu)
    (softSlice_ordered_indicator hF hv) (hIndCongr E huU) (hIndCongr F hvV)]

  have hCut {A B : Set (Shell 2)} {f : Sector 2} {q : Shell 2} (hq : massShell q)
      (hAB : ∀ z ∈ A, (total z).2 = (total q).2 → z ∈ B) :
      B.indicator (A.indicator f) q = A.indicator f q ∧
        T (B.indicator (A.indicator f)) q = T (A.indicator f) q := by
    have he (z) (hz : (total z).2 = (total q).2) :
        B.indicator (A.indicator f) z = A.indicator f z := by
      by_cases hA : z ∈ A
      · exact indicator_of_mem (hAB z hA hz) _
      · simp [indicator_apply, hA]
    exact ⟨he q rfl, softSlice_transform_fibre ϑ _ hq he⟩
  have hZero {A B : Set (Shell 2)} {q : Shell 2} (f : Sector 2)
      (hEmpty : ¬ ∃ z ∈ A, (total z).2 = (total q).2) :
      A.indicator f q = 0 ∧ T (A.indicator f) q = 0 ∧
        B.indicator (A.indicator f) q = 0 ∧ T (B.indicator (A.indicator f)) q = 0 := by
    have h₁ (z) (hz : (total z).2 = (total q).2) : A.indicator f z = 0 :=
      indicator_of_notMem (fun hA => hEmpty ⟨z, hA, hz⟩) _
    have h₂ (z) (hz : (total z).2 = (total q).2) : B.indicator (A.indicator f) z = 0 := by
      by_cases hzB : z ∈ B
      · exact (indicator_of_mem hzB _).trans (h₁ z hz)
      · exact indicator_of_notMem hzB _
    exact ⟨h₁ q rfl, softSlice_transform_fibre_zero ϑ hw.1 h₁,
      h₂ q rfl, softSlice_transform_fibre_zero ϑ hw.1 h₂⟩

  have hLocal : ∀ᵐ z ∂p.measure 2 2,
      contraction K U (T V) z = contraction K (E.indicator U) (T (F.indicator V)) z ∧
      contraction K (T U) V z = contraction K (T (E.indicator U)) (F.indicator V) z := by
    filter_upwards [hLaw.1] with z hz
    have hTotal : (total z.1).2 = (total z.2).2 := congrArg Prod.snd hz.2.2
    by_cases hP : ∃ q ∈ P, (total q).2 = (total z.1).2
    · by_cases hQ : ∃ q ∈ Q, (total q).2 = (total z.2).2
      · obtain ⟨q₀, hq₀, hqTotal⟩ := hP
        obtain ⟨z₀, hz₀, hzTotal⟩ := hQ
        obtain ⟨heU, heTU⟩ := hCut (f := u) hz.1 fun q hq hq' =>
          (h q hq z₀ hz₀ (hq'.trans (hTotal.trans hzTotal.symm))).1
        obtain ⟨heV, heTV⟩ := hCut (f := v) hz.2.1 fun k hk hk' =>
          (h q₀ hq₀ k hk (hqTotal.trans (hTotal.trans hk'.symm))).2
        simp only [contraction, U, V, heU, heTU, heV, heTV, and_self]
      · obtain ⟨hV, hTV, hFV, hTFV⟩ := hZero (B := F) v hQ
        simp [contraction, V, hV, hTV, hFV, hTFV]
    · obtain ⟨hU, hTU, hEU, hTEU⟩ := hZero (B := E) u hP
      simp [contraction, U, hU, hTU, hEU, hTEU]
  unfold Canonical.RadialForms.active Canonical.RadialForms.entry
  rw [integral_congr_ae (hLocal.mono fun _ hz => hz.1),
    integral_congr_ae (hLocal.mono fun _ hz => hz.2)]

end QG.Scalar.Scattering
