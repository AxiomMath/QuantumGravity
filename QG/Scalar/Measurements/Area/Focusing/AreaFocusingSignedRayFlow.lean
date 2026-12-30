import QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedRaySpray
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingFiniteLocalFlow
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMatchedSky

/-! Signed affine flow and its local comparison with the given geodesic. -/

noncomputable section

open Filter Set Metric
open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields QG.Scalar.Geometry
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private geodesic_hasDerivAt_spray from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMatchedSky

/-- Joint local dependence, retaining the exact frozen amplitude and
the actual affine geodesic spray. -/
theorem signedGeodesicFlow_contDiffOn {V : Set (ℝ × Four)} (hV : IsOpen V)
    {n : ℕ} (hn : 1 ≤ n) {g : ℝ → Metric4}
    (hg : ∀ i j, ContDiffOn ℝ (n+1 : ℕ) (fun p : ℝ × Four => g p.1 p.2 i j) V)
    (hInv : ∀ p ∈ V, (g p.1 p.2).det ≠ 0)
    {z₀ : (ℝ × Four) × Four} (hz₀ : z₀.1 ∈ V) :
    ∃ r > (0 : ℝ), ∃ Φ : (((ℝ × Four) × Four) × ℝ) → ((ℝ × Four) × Four),
      ContDiffOn ℝ n Φ (ball z₀ r ×ˢ Ioo (-r) r) ∧
      (∀ z ∈ ball z₀ r, Φ (z,0) = z) ∧
      ∀ z ∈ ball z₀ r, ∀ t ∈ Ioo (-r) r,
        (Φ (z,t)).1.1 = z.1.1 ∧ (Φ (z,t)).1 ∈ V ∧
          HasDerivAt (fun s => Φ (z,s)) (signedGeodesicSpray g (Φ (z,t))) t := by
  obtain ⟨r,hr,Φ,hΦ,hInit,hODE⟩ := exists_contDiff_local_flow hn
    (hV.prod isOpen_univ) (signedGeodesicSpray_contDiffOn hV hg hInv)
    (show z₀ ∈ V ×ˢ univ from ⟨hz₀,mem_univ _⟩)
  refine ⟨r,hr,Φ,hΦ,hInit,fun z hz t ht => ?_⟩
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
  have hAmp (s : ℝ) (hs : s ∈ Ioo (-r) r) :
      HasDerivAt (fun q => (Φ (z,q)).1.1) 0 s := (hODE z hz s hs).2.fst.fst
  have he := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
    (fun s hs => (hAmp s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hAmp s hs).deriv) ht h0
  exact ⟨he.trans (congrArg (fun p : (ℝ × Four) × Four => p.1.1) (hInit z hz)),
    (hODE z hz t ht).1.1,(hODE z hz t ht).2⟩

/-- The phase-space lift of a given affine geodesic follows the same
frozen-amplitude spray at each interior affine parameter. -/
theorem signedGeodesic_hasDerivAt_spray {g : ℝ → Metric4} {u : ℝ → Four} {a b t : ℝ}
    (hu : geodesic (g a) u (Icc 0 b)) (ht : t ∈ Ioo 0 b) :
    HasDerivAt (fun s => ((a,u s),deriv u s))
      (signedGeodesicSpray g ((a,u t),deriv u t)) t := by
  have h := geodesic_hasDerivAt_spray hu ht
  exact ((hasDerivAt_const t a).prodMk h.fst).prodMk h.snd

/-- At each interior point of an existing ray, a joint local flow based at the actual
lifted ray agrees with it on an affine-time germ. -/
theorem signedGeodesicFlow_matches_interior {V : Set (ℝ × Four)} (hV : IsOpen V)
    {n : ℕ} (hn : 1 ≤ n) {g : ℝ → Metric4}
    (hg : ∀ i j, ContDiffOn ℝ (n+1 : ℕ) (fun p : ℝ × Four => g p.1 p.2 i j) V)
    (hInv : ∀ p ∈ V, (g p.1 p.2).det ≠ 0)
    {u : ℝ → Four} {a b t : ℝ} (hu : geodesic (g a) u (Icc 0 b))
    (ht : t ∈ Ioo 0 b) (hz : (a,u t) ∈ V) :
    let z := ((a,u t),deriv u t)
    ∃ r > (0 : ℝ), ∃ Φ : (((ℝ × Four) × Four) × ℝ) → ((ℝ × Four) × Four),
      ContDiffOn ℝ n Φ (ball z r ×ˢ Ioo (-r) r) ∧
      (fun s : ℝ => Φ (z,s)) =ᶠ[𝓝 0] fun s => ((a,u (t+s)),deriv u (t+s)) := by
  dsimp only
  let z := ((a,u t),deriv u t)
  obtain ⟨r,hr,Φ,hΦ,hInit,hODE⟩ := signedGeodesicFlow_contDiffOn hV hn hg hInv (z₀ := z) hz
  refine ⟨r,hr,Φ,hΦ,?_⟩
  let f := signedGeodesicSpray g
  have hAt : ContDiffAt ℝ 1 f z :=
    ((signedGeodesicSpray_contDiffOn hV (n := 1)
      (fun i j => (hg i j).of_le (by exact_mod_cast Nat.succ_le_succ hn)) hInv).contDiffAt
        ((hV.prod isOpen_univ).mem_nhds (show z ∈ V ×ˢ (univ : Set Four) from ⟨hz,mem_univ _⟩)))
  obtain ⟨K,W,hW,hLip⟩ := hAt.exists_lipschitzOnWith
  have hZ0 : Φ (z,0) = z := hInit _ (mem_ball_self hr)
  have hLeft0 : ContinuousAt (fun s : ℝ => Φ (z,s)) 0 :=
    (hODE _ (mem_ball_self hr) 0 ⟨neg_lt_zero.mpr hr,hr⟩).2.2.continuousAt
  have hRight0 : ContinuousAt (fun s : ℝ => ((a,u (t+s)),deriv u (t+s))) 0 := by
    have hs : ContinuousAt (fun s : ℝ => t+s) 0 := by fun_prop
    have he : ContinuousAt (fun s => ((a,u s),deriv u s)) (t+0) := by
      simpa only [add_zero] using (signedGeodesic_hasDerivAt_spray hu ht).continuousAt
    exact he.comp hs
  have hInterval : ∀ᶠ s : ℝ in 𝓝 0, t+s ∈ Ioo 0 b :=
    (show ContinuousAt (fun s : ℝ => t+s) 0 by fun_prop).preimage_mem_nhds (by simpa using isOpen_Ioo.mem_nhds ht)
  apply ODE_solution_unique_of_eventually (v := fun _ => f) (s := fun _ => W) (K := K)
  · exact Filter.Eventually.of_forall fun _ => hLip
  · filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr,hr⟩),
      hLeft0.preimage_mem_nhds (hZ0.symm ▸ hW)] with s hs hWs
    exact ⟨(hODE _ (mem_ball_self hr) s hs).2.2,hWs⟩
  · have hNear := hRight0.preimage_mem_nhds (show W ∈ 𝓝 ((a,u (t+0)),deriv u (t+0)) by simpa [z] using hW)
    filter_upwards [hInterval,hNear] with s hs hWs
    have h := (signedGeodesic_hasDerivAt_spray hu hs).comp_const_add t s
    exact ⟨h,hWs⟩
  · simpa [z] using hZ0

end QG.Scalar.Laboratory
