import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBandFloor
import QG.Scalar.Integration.LocalTests.RegisteredNearbyBand
import QG.Scalar.Integration.LocalTests.RegisteredVisibleEvent

/-! Transfer the hit limit on the band to the physical test with spectators. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel Witness Boson Recognition Fields Scattering QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Bump)
open Records (swapLegs)
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private bandInclusion from QG.Scalar.Integration.LocalTests.RegisteredNearbyBand
open private split left right from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Band occupation acts on the inside factor as the total number there. -/
theorem newton_hit_count_join {c : Constants} {V : Set Space3} (hV : MeasurableSet V)
    {u w : completedHilbert.E} (hu : InRegion (base c) Vᶜ u) (hw : InRegion (base c) V w)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ((relativeEntry_countBandNumber V hV).spectral completedSectors).P A (join hV hu hw) =
      join hV hu (inRegion_project hw ShellObservable.number hA) := by
  let C := relativeEntry_countBandNumber V hV
  have hw' : InRegion (base c) (Vᶜ)ᶜ w := by simpa only [compl_compl] using hw
  have hInside (n : ℕ) (k : Shell n) (hk : ∀ i, k i ∈ V) : C.value n k = (n:ℝ) := by
    simp [C, relativeEntry_countBandNumber, hk]
  have hSplit {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (k : Shell n)
      (hLeft : ∀ j, k (e (Sum.inl j)) ∈ (Vᶜ)ᶜ) (hRight : ∀ j, k (e (Sum.inr j)) ∈ Vᶜ) :
      C.value n k = C.value a (k ∘ e ∘ Sum.inl) := by
    have hIn (j : Fin a) : k (e (Sum.inl j)) ∈ V := by simpa only [compl_compl] using hLeft j
    have h := hInside a (k ∘ e ∘ Sum.inl) hIn
    rw [h]
    change (∑ j : Fin n, if k j ∈ V then (1:ℝ) else 0) = (a:ℝ)
    rw [← Equiv.sum_comp e (fun j : Fin n => if k j ∈ V then (1:ℝ) else 0), Fintype.sum_sum_type]
    simp [hIn]
    exact fun {j} => hRight j
  have hEvent : (C.spectral completedSectors).P A w =
      (ShellObservable.number.spectral completedSectors).P A w := by
    apply completedSectors.ext
    intro n
    filter_upwards [C.spectral_event completedSectors A hA n w,
      ShellObservable.number.spectral_event completedSectors A hA n w, hw n] with k hc hn hSupport
    funext σ
    rw [hc, hn]
    by_cases h : completedSectors.wave n w k σ = 0
    · split_ifs <;> simp only [h, Pi.zero_apply]
    · rw [hInside n k (hSupport σ h)]
      rfl
  have hSwap : join hV hu hw = join hV.compl hw' hu := by
    apply eq_of_coherent
    intro f hf
    rw [join_coherent hV hu hw hf, join_coherent hV.compl hw' hu hf, mul_comm]
  change (C.spectral completedSectors).P A (join hV hu hw) = _
  rw [hSwap, join_project_left hV.compl hw' hu C hA hSplit]
  apply eq_of_coherent
  intro f hf
  refine (join_coherent hV.compl (inRegion_project hw' C hA) hu hf).trans ?_
  refine (congrArg (fun z : (base c).H.E => ⟪(base c).F.expVec f, z⟫_ℂ *
    ⟪(base c).F.expVec f, u⟫_ℂ) hEvent).trans ?_
  exact (mul_comm _ _).trans (join_coherent hV hu (inRegion_project hw ShellObservable.number hA) hf).symm

/-- Strong convergence on the occupied band extends to arbitrary spectator
states with the same band count, using the uniform contraction bound. -/
theorem newton_hit_split (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    (g : Bump) (m : ℕ)
    (band : ∀ v : (bandSpace c V).E,
      (base c).F.number.P (Icc 16 (m:ℝ)) (bandInclusion c V v) = bandInclusion c V v →
      Tendsto (fun D : ℝ => nearbyBand c V g D v) atTop (𝓝 v))
    (v : completedHilbert.E)
    (hv : ((relativeEntry_countBandNumber V hV).spectral completedSectors).P (Icc 16 (m:ℝ)) v = v) :
    Tendsto (fun D : ℝ => nearbyLift c hV g D v) atTop (𝓝 v) := by
  let A : Set ℝ := Icc 16 (m:ℝ)
  let C := (relativeEntry_countBandNumber V hV).spectral completedSectors
  let P := C.P A
  let T (D : ℝ) := nearbyLift c hV g D
  have hT (D : ℝ) (z : completedHilbert.E) : ‖T D z‖ ≤ ‖z‖ := by
    have hNorm := (bandLift_norm_le hV (nearbyBand c V g D)).trans (nearbyBand_norm g D c V)
    exact ((T D).le_of_opNorm_le hNorm z).trans_eq (one_mul _)
  have hJoin {u w : completedHilbert.E} (hu : InRegion (base c) Vᶜ u)
      (hw : InRegion (base c) V w) :
      Tendsto (fun D => T D (P (join hV hu hw))) atTop (𝓝 (P (join hV hu hw))) := by
    let N : Spectrum completedHilbert := (base c).F.number
    let y := N.P A w
    have hy : InRegion (base c) V y := inRegion_project hw ShellObservable.number measurableSet_Icc
    let z : (bandSpace c V).E := right hV hy
    have hz : N.P A (bandInclusion c V z) = bandInclusion c V z := by
      change N.P A (N.P A w) = N.P A w
      have h := N.inter A A (measurableSet_Icc : MeasurableSet A) measurableSet_Icc
      rw [inter_self] at h
      exact (DFunLike.congr_fun h w).symm
    have hProject : P (join hV hu hw) = join hV hu hy :=
      newton_hit_count_join hV hu hw measurableSet_Icc
    rw [hProject]
    let J := split (x := base c) hV
    let L := pairWith (swapLegs J) (left hV hu)
    have hLim := (L.continuous.tendsto z).comp (band z hz)
    refine hLim.congr fun D => ?_
    exact (J.second (nearbyBand c V g D) (left hV hu) z).symm
  let S : Set completedHilbert.E :=
    {z | ∃ (u w : completedHilbert.E) (hu : InRegion (base c) Vᶜ u)
      (hw : InRegion (base c) V w), z = join hV hu hw}
  have hDense : Dense (Submodule.span ℂ S : Set completedHilbert.E) := join_dense (x := base c) hV
  have hSpan (z : completedHilbert.E) (hz : z ∈ Submodule.span ℂ S) :
      Tendsto (fun D => T D (P z)) atTop (𝓝 (P z)) := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨u, w, hu, hw, rfl⟩ := hz
        exact hJoin hu hw
    | zero => simpa only [map_zero] using (tendsto_const_nhds (x := (0 : completedHilbert.E)))
    | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
    | smul a x _ hx => simpa only [map_smul] using hx.const_smul a
  have hLim : Tendsto (fun D => T D (P v)) atTop (𝓝 (P v)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨w, hw, hNear⟩ := Metric.mem_closure_iff.mp (hDense v) (ε/3) (by positivity)
    rw [dist_eq_norm] at hNear
    have hP : ‖P v - P w‖ < ε/3 := by
      rw [← map_sub]
      exact ((fromSpectral C).contract measurableSet_Icc _).trans_lt hNear
    filter_upwards [Metric.tendsto_nhds.mp (hSpan w hw) (ε/3) (by positivity)] with D hD
    rw [dist_eq_norm] at hD ⊢
    calc
      _ ≤ ‖T D (P v) - T D (P w)‖ + ‖T D (P w) - P v‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖P v - P w‖ + (‖T D (P w) - P w‖ + ‖P w - P v‖) := by
        rw [← map_sub]
        exact add_le_add (hT D _) (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ < ε := by rw [norm_sub_rev (P w) (P v)]; linarith only [hP, hD]
  simpa only [show P v = v from hv] using hLim

end QG.Scalar.Laboratory
