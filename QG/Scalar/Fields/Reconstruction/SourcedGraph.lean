import QG.Scalar.Fields.Reconstruction.SourcedVariation
import QG.Scalar.Geometry.Dirichlet.StationaryEnergy

/-! The same analytic stationary graph with the metric source as a parameter. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Canonical Canonical.BH.RegularFlow
open QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048

/-- A common local graph in the strong phase and metric source coordinates.
The radius controls the sum of the two physical sizes. -/
structure SourcedGraph {c : Constants} (B : StationaryEnergy c) (F : SourcedFieldInput → Load)
    (R : ℝ) where
  w : Phase × MetricSourceCoordinates → Auxiliary 2
  radius : ℝ
  positive : 0 < radius
  zero : w 0 = 0
  analytic : AnalyticOnNhd ℝ w (Metric.ball 0 radius)
  root : ∀ y s, SmoothEnergy y → xNorm 2 y + ‖s‖ < radius →
    F ((coordinates 2 y, s), w (coordinates 2 y, s)) = 0
  inRepresentation : ∀ y s, SmoothEnergy y → xNorm 2 y + ‖s‖ < radius →
    xNorm 2 y + ‖s‖ + ‖w (coordinates 2 y, s)‖ < R
  unsourced : ∀ y, SmoothEnergy y → xNorm 2 y < radius →
    w (coordinates 2 y, 0) = B.w (coordinates 2 y)
  shift : ∀ y s, SmoothEnergy y → xNorm 2 y + ‖s‖ < radius → ∀ x,
    w (coordinates 2 (DS.translate (-x) y), metricSourceShift x s) =
      auxShift x (w (coordinates 2 y, s))

private theorem unsourced_root {c : Constants} (B : StationaryEnergy c)
    {F : SourcedFieldInput → Load} {R : ℝ} (hF : RepresentsSourcedResidual c F R)
    {y : Amp} (hy : inBall B.radius y) (hS : SmoothEnergy y)
    (hR : xNorm 2 y + ‖B.w (coordinates 2 y)‖ < R) :
    F ((coordinates 2 y, 0), B.w (coordinates 2 y)) = 0 := by
  let q := B.w (coordinates 2 y)
  let G := F ((coordinates 2 y, 0), q)
  have hstat := (B.constrained y hy hS).1
  refine (stationaryCritical_iff_zero c y (realizeAux q) G ?_
    (Energy.regularPoint_of_stationary hstat hS) hS (fun f hf => (hstat.regular f hf).1)
    hstat.defined).2 hstat.critical
  intro b
  change F ((coordinates 2 y, 0), q) (includeAux 2 b) = _
  rw [hF y 0 q hS (by simpa only [norm_zero, add_zero] using hR) b,
    metricSourceValue_zero, metricSourceVariation_zero, add_zero]

/-- Solving the strong sourced residual gives the branch of the original
canonical lift and the exact simultaneous translation identity. -/
theorem sourcedGraph_of_represented {c : Constants} (B : StationaryEnergy c)
    (F : SourcedFieldInput → Load) (hA : AnalyticAt ℝ F 0) (h0 : F 0 = 0)
    (hD : ∀ z : Phase × MetricSourceCoordinates, ∀ a b : TestAux,
      fderiv ℝ F 0 (z, includeAux 2 a) (includeAux 2 b) =
        ∑ i : Orders 2, hilbertForm c (differentiate (List.ofFn i.2) a)
          (differentiate (List.ofFn i.2) b))
    {R : ℝ} (hR : 0 < R) (hF : RepresentsSourcedResidual c F R) :
    Nonempty (SourcedGraph B F R) := by
  obtain ⟨w, hw₀, hw', a, ha, d, hd, K, hK, hw⟩ := solve_near_vacuum c F hA h0 hD
  have hwB₀ := B.graph_analytic 0 (Metric.mem_ball_self B.positive)
  have hBnear : ∀ᶠ x in 𝓝 (0 : Phase), ‖B.w x‖ < min d (R / 2) :=
    hwB₀.continuousAt.norm.tendsto.eventually_lt_const
      (by simpa only [B.graph_zero, norm_zero] using lt_min hd (half_pos hR))
  have hwnear : ∀ᶠ z in 𝓝 (0 : Phase × MetricSourceCoordinates), ‖w z‖ < R / 2 :=
    hw'.continuousAt.norm.tendsto.eventually_lt_const
      (by simpa only [hw₀, norm_zero] using half_pos hR)
  obtain ⟨b, hb, hB⟩ := Metric.eventually_nhds_iff.mp hBnear
  obtain ⟨u, hu, hu'⟩ := Metric.eventually_nhds_iff.mp hwnear
  let ρ := min (min a b) (min u (min (R / 2) B.radius))
  have hρ : 0 < ρ := lt_min (lt_min ha hb) (lt_min hu (lt_min (half_pos hR) B.positive))
  have hρa : ρ ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hρb : ρ ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hρu : ρ ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have hρR : ρ ≤ R / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρB : ρ ≤ B.radius := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcoord {y : Amp} (hs : SmoothEnergy y) (s : MetricSourceCoordinates) :
      ‖(coordinates 2 y, s)‖ ≤ xNorm 2 y + ‖s‖ :=
    max_le ((coordinates_norm_le_xNorm (hs 2)).trans (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_left (xNorm_nonneg _ _))
  have hdata (y : Amp) (s : MetricSourceCoordinates) (hS : SmoothEnergy y)
      (hy : xNorm 2 y + ‖s‖ < ρ) :
      let z := (coordinates 2 y, s)
      ‖z‖ < a ∧ ‖w z‖ < d ∧ F (z, w z) = 0 ∧ xNorm 2 y + ‖s‖ + ‖w z‖ < R := by
    intro z
    have hz := (hcoord hS s).trans_lt hy
    have ha' := hz.trans_le hρa
    obtain ⟨_, hwd, _, he⟩ := hw z ha'
    have hwR : ‖w z‖ < R / 2 := hu' (y := z) (by rw [dist_zero_right]; exact hz.trans_le hρu)
    exact ⟨ha', hwd, (he _ hwd).mpr rfl,
      (add_lt_add (hy.trans_le hρR) hwR).trans_eq (add_halves R)⟩
  refine ⟨⟨w, ρ, hρ, hw₀, ?_, fun y s hS hy => (hdata y s hS hy).2.2.1,
    fun y s hS hy => (hdata y s hS hy).2.2.2, ?_, ?_⟩⟩
  · intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact (hw z (hz.trans_le hρa)).1
  · intro y hS hy
    have hz := (coordinates_norm_le_xNorm (hS 2)).trans_lt hy
    have hBw := hB (y := coordinates 2 y) (by
      rw [dist_zero_right]
      exact hz.trans_le hρb)
    have hBr : xNorm 2 y + ‖B.w (coordinates 2 y)‖ < R :=
      (add_lt_add (hy.trans_le hρR) (lt_min_iff.mp hBw).2).trans_eq (add_halves R)
    have hroot := unsourced_root B hF ⟨hS 2, hy.trans_le hρB⟩ hS hBr
    have hza := (hdata y 0 hS (by simpa only [norm_zero, add_zero] using hy)).1
    exact ((hw _ hza).2.2.2 _ (lt_min_iff.mp hBw).1 |>.mp hroot).symm
  · intro y s hS hy x
    obtain ⟨_, hdw, hz, hh⟩ := hdata y s hS hy
    have htranslated : xNorm 2 (DS.translate (-x) y) + ‖metricSourceShift x s‖ < ρ := by
      simpa only [xNorm_translate, metricSourceShift_norm] using hy
    have hta := (hdata _ _ (smoothEnergy_translate hS (-x)) htranslated).1
    have htd : ‖auxShift x (w (coordinates 2 y, s))‖ < d := by
      rwa [(auxShift x).norm_map]
    exact ((hw _ hta).2.2.2 _ htd |>.mp
      (representedSourced_zero_shift hF hS hh hz x)).symm

/-- Evaluating the translated source graph proves smoothness of every
auxiliary field. The source orbit condition is in its actual strong norm. -/
theorem SourcedGraph.smooth_realizeAux {c : Constants} {B : StationaryEnergy c}
    {F : SourcedFieldInput → Load} {R : ℝ} (G : SourcedGraph B F R)
    {y : Amp} {s : MetricSourceCoordinates} (hy : SmoothEnergy y)
    (hsmall : xNorm 2 y + ‖s‖ < G.radius)
    (hs : ∀ n : ℕ, ContDiff ℝ n (fun x : Space3 => metricSourceShift x s)) :
    ∀ f ∈ auxFields (realizeAux (G.w (coordinates 2 y, s))), ∀ n : ℕ, ContDiff ℝ n f := by
  let z (x : Space3) := (coordinates 2 (DS.translate (-x) y), metricSourceShift x s)
  have hz (n : ℕ) : ContDiff ℝ n z :=
    (contDiff_coordinates_translate_neg hy 2 n).prodMk (hs n)
  have hza (x : Space3) : z x ∈ Metric.ball 0 G.radius := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff,
      metricSourceShift_norm]
    have hsum : xNorm 2 (DS.translate (-x) y) + ‖s‖ < G.radius := by
      simpa only [xNorm_translate] using hsmall
    exact ⟨((coordinates_norm_le_xNorm ((smoothEnergy_translate hy (-x)) 2)).trans
      (le_add_of_nonneg_right (norm_nonneg _))).trans_lt hsum,
      (le_add_of_nonneg_left (xNorm_nonneg _ _)).trans_lt hsmall⟩
  have hW (n : ℕ) : ContDiff ℝ n (G.w ∘ z) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (G.analytic _ (hza x)).contDiffAt.comp x (hz n).contDiffAt
  have hslot (i : AuxiliarySlot) (n : ℕ) :
      ContDiff ℝ n (auxiliarySlot (realizeAux (G.w (coordinates 2 y, s))) i) := by
    let eval := scalarValue 0 ∘L slot i
    have hval (p : Auxiliary 2) : eval p = auxiliarySlot (realizeAux p) i 0 := by
      rw [auxiliarySlot_realizeAux]
      rfl
    have he : eval ∘ G.w ∘ z = auxiliarySlot (realizeAux (G.w (coordinates 2 y, s))) i := by
      ext x
      change eval (G.w (z x)) = _
      rw [hval, show G.w (z x) = _ from G.shift y s hy hsmall x,
        auxiliarySlot_realizeAux_shift, zero_add]
    rw [← he]
    exact eval.contDiff.comp (hW n)
  intro f hf n
  simp only [auxFields, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_ofFn] at hf
  rcases hf with ((rfl | rfl) | ⟨i,rfl⟩) | ⟨i,rfl⟩
  · exact hslot (false, none) n
  · exact hslot (true, none) n
  · exact hslot (false, some i) n
  · exact hslot (true, some i) n

end QG.Scalar.Fields
