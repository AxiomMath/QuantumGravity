import QG.Scalar.Geometry.Radial.Mesh.RadialNativeMesh

/-! The positive dilation of a totally bounded amplitude family over a
compact interval remains totally bounded in the same one-particle norm. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private dilate_ampLp_dist from QG.Scalar.Geometry.Radial.Mesh.RadialNativeMesh

set_option autoImplicit false

private theorem broad_dilate_dist {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (l : Ioi (0:ℝ)) :
    dist (ampLp (dilate l f)) (ampLp (dilate l g)) = dist (ampLp f) (ampLp g) := by
  rw [dilate_ampLp_dist hg hf l, ← ampLp_norm (amplitude_sub hg hf),
    ampLp_sub hg hf, ← dist_eq_norm, dist_comm]

private theorem compact_dilation_orbits {ι : Type*} [Finite ι]
    {g : ι → Amp} (hg : ∀ i, Amplitude (g i)) {a b : ℝ} (ha : 0 < a) :
    IsCompact (⋃ i : ι, range fun l : Icc a b => ampLp (dilate (l : ℝ) (g i))) := by
  let I := Icc a b
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let positive (l : I) : Ioi (0:ℝ) := ⟨l, ha.trans_le l.property.1⟩
  have hPositive : Continuous positive := continuous_subtype_val.subtype_mk _
  let orbit (i : ι) (l : I) : RealFrameAmbient := ampLp (dilate (l : ℝ) (g i))
  have hOrbit (i : ι) : Continuous (orbit i) := by
    change Continuous ((fun l : Ioi (0:ℝ) => ampLp (dilate (l : ℝ) (g i))) ∘ positive)
    exact (Geometry.ampLp_dilate_continuous (hg i)).comp hPositive
  change IsCompact (⋃ i : ι, range (orbit i))
  exact isCompact_iUnion fun i => isCompact_range (hOrbit i)

/-- A finite net of undilated amplitudes and the compact dilation orbits
of its centres cover the full family at every prescribed scale. -/
theorem broad_compact_dilate {C : Set RealFrameAmbient} (hC : TotallyBounded C)
    {a b : ℝ} (ha : 0 < a) :
    TotallyBounded {u : RealFrameAmbient | ∃ l ∈ Icc a b, ∃ f : Amp,
      Amplitude f ∧ ampLp f ∈ C ∧ ampLp (dilate l f) = u} := by
  let A : Set RealFrameAmbient := {u | u ∈ C ∧ ∃ f : Amp, Amplitude f ∧ ampLp f = u}
  have hA : TotallyBounded A := hC.subset fun _ hu => hu.1
  let I := Icc a b
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨T, hTA, hT, hCover⟩ := Metric.finite_approx_of_totallyBounded hA (ε/2) (half_pos hε)
  have hCentre (x : T) : ∃ g : Amp, Amplitude g ∧ ampLp g = x.val := (hTA x.property).2
  choose g hg hgEq using hCentre
  let orbit (x : T) (l : I) := ampLp (dilate (l : ℝ) (g x))
  let : Finite T := hT.to_subtype
  let U := ⋃ x : T, range (orbit x)
  have hU : IsCompact U := compact_dilation_orbits hg ha
  obtain ⟨R, hR, hOrbitCover⟩ := Metric.totallyBounded_iff.mp hU.totallyBounded (ε/2) (half_pos hε)
  refine ⟨R, hR, ?_⟩
  rintro _ ⟨l, hl, f, hf, hfC, rfl⟩
  have hfA : ampLp f ∈ A := ⟨hfC, f, hf, rfl⟩
  obtain ⟨z, hz, hDist⟩ := mem_iUnion₂.mp (hCover hfA)
  let x : T := ⟨z, hz⟩
  let L : I := ⟨l, hl⟩
  have hNear : dist (ampLp (dilate l f)) (orbit x L) < ε/2 := by
    let l₀ : Ioi (0:ℝ) := ⟨l, ha.trans_le hl.1⟩
    change dist (ampLp (dilate l₀ f)) (ampLp (dilate l₀ (g x))) < ε/2
    rw [broad_dilate_dist hf (hg x) l₀, hgEq x]
    exact Metric.mem_ball.mp hDist
  have hOrbit : orbit x L ∈ U := mem_iUnion.mpr ⟨x, mem_range_self L⟩
  obtain ⟨y, hy, hOrbitDist⟩ := mem_iUnion₂.mp (hOrbitCover hOrbit)
  have hClose := Metric.mem_ball.mp hOrbitDist
  refine mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball.mpr ?_⟩
  exact (dist_triangle _ (orbit x L) y).trans_lt ((add_lt_add hNear hClose).trans_eq (add_halves ε))

end QG.Scalar.Dynamics.Radiation
