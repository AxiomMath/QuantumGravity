import QG.Boson.Motion.Continuity
import QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait

/-! Compactness of families of freely flown, added, and rescaled amplitudes
in the one-particle norm. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private ampLp_of_ae from QG.Boson.Motion.Continuity
open private flight_pair from QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem compactFlight_continuous {f : Amp} (hf : Amplitude f) :
    Continuous (fun t : ℝ => ampLp (freeFlight t f)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  apply ampLp_of_ae (fun s => freeFlight_valid s hf) (freeFlight_valid t hf)
  · intro s
    rw [flight_pair, flight_pair]
  · exact Eventually.of_forall fun k i => by
      have hc : Continuous (fun s : ℝ =>
          Complex.exp (-Complex.I * (s * ‖k‖ : ℝ)) * f k i) := by
        fun_prop
      exact hc.continuousAt.tendsto

private theorem compactFlight_dist (t : ℝ) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    dist (ampLp (freeFlight t f)) (ampLp (freeFlight t g)) = dist (ampLp f) (ampLp g) := by
  have hsub : freeFlight t (f - g) = freeFlight t f - freeFlight t g := by
    funext k i
    simp only [freeFlight, Pi.sub_apply, mul_sub]
  rw [dist_eq_norm, dist_eq_norm, ← ampLp_sub (freeFlight_valid t hf) (freeFlight_valid t hg),
    ← ampLp_sub hf hg, ← hsub, ampLp_norm (freeFlight_valid t (amplitude_sub hf hg)),
    ampLp_norm (amplitude_sub hf hg), normAmp, normAmp, flight_pair]

/-- Finite nets of valid amplitudes stay uniformly close under free flight.
The time orbits of the net centres are compact. -/
theorem broad_compact_flight {C : Set RealFrameAmbient} (hC : TotallyBounded C) (T : ℝ) :
    TotallyBounded {u : RealFrameAmbient | ∃ t ∈ Icc (-T) T, ∃ f : Amp,
      Amplitude f ∧ ampLp f ∈ C ∧ ampLp (freeFlight t f) = u} := by
  let A : Set RealFrameAmbient := {u | u ∈ C ∧ ∃ f : Amp, Amplitude f ∧ ampLp f = u}
  have hA : TotallyBounded A := hC.subset fun _ hu => hu.1
  let I := Icc (-T) T
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨S, hSA, hS, hCover⟩ := Metric.finite_approx_of_totallyBounded hA (ε/2) (half_pos hε)
  have hCentre (x : S) : ∃ g : Amp, Amplitude g ∧ ampLp g = x.val := (hSA x.property).2
  choose g hg hgEq using hCentre
  let orbit (x : S) (t : I) := ampLp (freeFlight (t : ℝ) (g x))
  let : Finite S := hS.to_subtype
  let U := ⋃ x : S, range (orbit x)
  have hU : IsCompact U :=
    isCompact_iUnion fun x => isCompact_range ((compactFlight_continuous (hg x)).comp continuous_subtype_val)
  obtain ⟨R, hR, hOrbitCover⟩ := Metric.totallyBounded_iff.mp hU.totallyBounded (ε/2) (half_pos hε)
  refine ⟨R, hR, ?_⟩
  rintro _ ⟨t, ht, f, hf, hfC, rfl⟩
  have hfA : ampLp f ∈ A := ⟨hfC, f, hf, rfl⟩
  obtain ⟨z, hz, hDist⟩ := mem_iUnion₂.mp (hCover hfA)
  let x : S := ⟨z, hz⟩
  let time : I := ⟨t, ht⟩
  have hNear : dist (ampLp (freeFlight t f)) (orbit x time) < ε/2 := by
    change dist (ampLp (freeFlight t f)) (ampLp (freeFlight t (g x))) < ε/2
    rw [compactFlight_dist t hf (hg x), hgEq x]
    exact Metric.mem_ball.mp hDist
  have hOrbit : orbit x time ∈ U := mem_iUnion.mpr ⟨x, mem_range_self time⟩
  obtain ⟨y, hy, hOrbitDist⟩ := mem_iUnion₂.mp (hOrbitCover hOrbit)
  refine mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball.mpr ?_⟩
  exact (dist_triangle _ (orbit x time) y).trans_lt
    ((add_lt_add hNear (Metric.mem_ball.mp hOrbitDist)).trans_eq (add_halves ε))

/-- Addition preserves total boundedness in the amplitude norm. -/
theorem broad_compact_add {C D : Set RealFrameAmbient}
    (hC : TotallyBounded C) (hD : TotallyBounded D) :
    TotallyBounded {u : RealFrameAmbient | ∃ f g : Amp, Amplitude f ∧ Amplitude g ∧
      ampLp f ∈ C ∧ ampLp g ∈ D ∧ ampLp (f + g) = u} := by
  let F : RealFrameAmbient × RealFrameAmbient → RealFrameAmbient := fun p => p.1 + p.2
  have hF : Continuous F := continuous_fst.add continuous_snd
  have hK : IsCompact (closure C ×ˢ closure D) :=
    (hC.closure.isCompact_of_isClosed isClosed_closure).prod
      (hD.closure.isCompact_of_isClosed isClosed_closure)
  refine (hK.image hF).totallyBounded.subset ?_
  rintro _ ⟨f, g, hf, hg, hfC, hgD, rfl⟩
  exact ⟨(ampLp f, ampLp g), ⟨subset_closure hfC, subset_closure hgD⟩, (ampLp_add hf hg).symm⟩

/-- Real multiples taken over a compact interval preserve total boundedness. -/
theorem broad_compact_smul {C : Set RealFrameAmbient} (hC : TotallyBounded C) (T : ℝ) :
    TotallyBounded {u : RealFrameAmbient | ∃ s ∈ Icc (-T) T, ∃ f : Amp,
      Amplitude f ∧ ampLp f ∈ C ∧ ampLp (s • f) = u} := by
  let F : ℝ × RealFrameAmbient → RealFrameAmbient := fun p => (p.1 : ℂ) • p.2
  have hF : Continuous F := (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd
  have hK : IsCompact (Icc (-T) T ×ˢ closure C) :=
    isCompact_Icc.prod (hC.closure.isCompact_of_isClosed isClosed_closure)
  refine (hK.image hF).totallyBounded.subset ?_
  rintro _ ⟨s, hs, f, hf, hfC, rfl⟩
  exact ⟨(s, ampLp f), ⟨hs, subset_closure hfC⟩, (ampLp_smul (s : ℂ) hf).symm⟩

end QG.Scalar.Dynamics.Radiation
