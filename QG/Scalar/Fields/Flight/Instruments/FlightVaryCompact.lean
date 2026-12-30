import QG.Scalar.Fields.Flight.Instruments.FlightFittedLimit
import QG.Scalar.Measurements.Stations.Variation.StationVaryArray

/-! The dated synthesis estimate gives compact initial incident lists.
Only one common date is needed to compare a converging sequence
against a fixed representative on the limiting background. -/

noncomputable section

open Filter Set
open scoped Topology Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Witness QG.Scalar.Measurements.Stations
open Geometry.DifferenceProof (mapValid)
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

theorem flight_vary_compact {c : Constants} {x : Realized c} {w : Field x}
    {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p} {hτ : 0 < τ}
    (fit : StationFittedMarks w S B hτ) {F : Sectors x.H} (hF : x.F = F.fock c.hbar)
    {C : ℝ} (A : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse modes (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8) {N : ℕ} {M : ℝ} {ι : Type} [Fintype ι] :
    let P := B.prior hτ A I hI
    ∀ f : P.box → ι → Bool → Amp, StationVaryArray S P N M f →
      (∀ θ i j, Amplitude (f θ i j)) →
      ∃ D : Set Amp, IsCompact (ampLp '' D) ∧ (∀ g ∈ D, Amplitude g) ∧
        ∀ θ i j, f θ i j ∈ D := by
  intro P f hV hf
  let _ : CompactSpace P.box := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hc (i : ι) (j : Bool) : Continuous (fun θ => ampLp (f θ i j)) := by
    apply continuous_iff_seqContinuous.mpr
    intro θ β hθ
    let z (k : ι) (a : Bool) : ℝ := if k = i then if a = j then 1 else 0 else 0
    let U := fun (φ : P.box) => S [(P.z φ.val,0)]
    let g := (U β).direct (f β i j)
    have hg : Amplitude g := mapValid (U β).continuous.1 (hf β i j)
    have hd : (0:ℝ) ∈ Icc (-τ) τ := ⟨neg_nonpos.mpr hτ.le,hτ.le⟩
    have ht := flight_fitted_limit fit hF hθ tendsto_const_nhds (fun _ => hd) hd g hg
    have hβ : ampLp ((U β).inverse g) = ampLp (f β i j) :=
      ampLp_congr (mapValid (U β).continuous.2 hg) (hf β i j) ((U β).onto _ (hf β i j)).2
    have hInv : Tendsto (fun n => ampLp ((U (θ n)).inverse g)) atTop (𝓝 (ampLp (f β i j))) :=
      hβ ▸ (show Tendsto (fun n => ampLp ((U (θ n)).inverse g)) atTop
        (𝓝 (ampLp ((U β).inverse g))) from ht)
    have hClose (n : ℕ) : ‖ampLp ((U (θ n)).inverse g) - ampLp (f (θ n) i j)‖ ≤
        M * N * ‖β.val - (θ n).val‖ := by
      have h := hV β (θ n) (fun _ _ => 0) (fun _ _ => left_mem_Icc.mpr P.future.1.le) z
      have h₁ := mapValid (U (θ n)).continuous.2 hg
      rw [← ampLp_sub h₁ (hf _ i j),ampLp_norm (amplitude_sub h₁ (hf _ i j))]
      simpa [z,ite_smul,stationVaryReturn,g,U] using h
    have hZero : Tendsto (fun n => M * N * ‖β.val - (θ n).val‖) atTop (𝓝 0) := by
      have hv := (continuous_subtype_val.tendsto β).comp hθ
      simpa using ((tendsto_const_nhds (x := β.val)).sub hv).norm.const_mul (M * N)
    have hDiff := squeeze_zero_norm hClose hZero
    simpa only [Function.comp_def,sub_sub_cancel,sub_zero] using hInv.sub hDiff
  let D := ⋃ i, ⋃ j, range (fun θ => f θ i j)
  refine ⟨D,?_,?_,fun θ i j => mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,mem_range_self θ⟩⟩⟩
  · simp only [D,image_iUnion,← range_comp]
    exact isCompact_iUnion fun i => isCompact_iUnion fun j => isCompact_range (hc i j)
  · intro g hg
    obtain ⟨i,hi⟩ := mem_iUnion.mp hg
    obtain ⟨j,hj⟩ := mem_iUnion.mp hi
    obtain ⟨θ,rfl⟩ := hj
    exact hf θ i j

end QG.Scalar.Fields
