import QG.Scalar.Fields.Peierls.WaitBoundaryCurrent
import QG.Scalar.Fields.Peierls.WaitCausalFlux

/-! The covariant time flux integrated on a spatial slice. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM
open QG.Geometry.Hamiltonian (pairing)
open private parameterRate_contDiffAt from QG.Scalar.Fields.Peierls.WaitAffineCanonicalPotential
open private boundaryMetricPlane_X boundaryMetricPlane_Y from QG.Scalar.Fields.Peierls.WaitBoundaryCurrent
open private spatialDerivative integral_spatialDerivative from QG.Scalar.Fields.Peierls.WaitCausalFlux

private abbrev Plane := ℝ × ℝ
private abbrev Parameter := Plane × Four

private theorem affineMetric_symm {g m : Metric4} {p : Four}
    (hg : (g p).IsSymm) (hm : (m p).IsSymm) (s : ℝ) :
    (affineMetric g m s p).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  change g p j i + s * m p j i = g p i j + s * m p i j
  rw [hg.apply i j, hm.apply i j]

private theorem boundaryPlane_axis_smooth {O : Set Parameter} (hO : IsOpen O)
    {F : Parameter → ℝ} (hF : ContDiffOn ℝ ∞ F O)
    {p : Four} (hp : ((0,0),p) ∈ O) :
    ContDiffAt ℝ ∞ (fun q => deriv (fun s => F ((s,0),q)) 0) p ∧
      ContDiffAt ℝ ∞ (fun q => deriv (fun s => F ((0,s),q)) 0) p := by
  have hs := hF.contDiffAt (hO.mem_nhds hp)
  exact ⟨parameterRate_contDiffAt (hs.comp (0,p)
      ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffAt),
    parameterRate_contDiffAt (hs.comp (0,p)
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffAt)⟩

/-- Smooth positive ADM background data give a local boundary formula and
a smooth crossed shift density at every point of the same open region. -/
theorem einsteinScalarLagrangeCurrent_time_legendre {c : Constants}
    {g : Metric4} {φ : Function4} {u v : Source} {S : Set Four} (hS : IsOpen S)
    (hg : ContDiffOn ℝ ∞ g S) (hφ : ContDiffOn ℝ ∞ φ S)
    (hu : ContDiffOn ℝ ∞ u.1 S) (hψ : ContDiffOn ℝ ∞ u.2 S)
    (hv : ContDiffOn ℝ ∞ v.1 S) (hχ : ContDiffOn ℝ ∞ v.2 S)
    (hSymm : ∀ p ∈ S, (g p).IsSymm ∧ (u.1 p).IsSymm ∧ (v.1 p).IsSymm)
    (hADM : ∀ p ∈ S, (spatialBlock (g p)).PosDef ∧ 0 < blockLapseSq (g p)) :
    (∀ p ∈ S, einsteinScalarLagrangeCurrent c g φ u v 0 p =
      -(pairing (boundaryLegendreDirection c g φ u p) (boundaryLegendreDirection c g φ v p) +
        sliceDensityDivergence (boundaryCrossedShift c g u v) p)) ∧
      ∀ i, ContDiffOn ℝ ∞ (boundaryCrossedShift c g u v i) S := by
  let U : Set Parameter := Prod.snd ⁻¹' S
  let G := boundaryMetricPlane g u.1 v.1
  let Ψ := boundaryScalarPlane φ u.2 v.2
  have hU : IsOpen U := hS.preimage continuous_snd
  have hMap : MapsTo Prod.snd U S := fun _ h => h
  have hX : ContDiff ℝ ∞ (fun z : Parameter => z.1.1) := contDiff_fst.comp contDiff_fst
  have hY : ContDiff ℝ ∞ (fun z : Parameter => z.1.2) := contDiff_snd.comp contDiff_fst
  have liftR {b : Function4} (hb : ContDiffOn ℝ ∞ b S) :
      ContDiffOn ℝ ∞ (fun z : Parameter => b z.2) U :=
    hb.comp contDiff_snd.contDiffOn hMap
  have liftM {b : Metric4} (hb : ContDiffOn ℝ ∞ b S) (i j : Index) :
      ContDiffOn ℝ ∞ (fun z : Parameter => b z.2 i j) U := by
    apply liftR (b := fun q => b q i j)
    intro p hp
    exact ((contDiffAt_metric_iff.mp (hb.contDiffAt (hS.mem_nhds hp))) i j).contDiffWithinAt
  have hG (i j : Index) : ContDiffOn ℝ ∞ (fun z : Parameter => G z.1 z.2 i j) U := by
    change ContDiffOn ℝ ∞ (fun z : Parameter =>
      g z.2 i j + z.1.1 * u.1 z.2 i j + z.1.2 * v.1 z.2 i j) U
    exact ((liftM hg i j).add (hX.contDiffOn.mul (liftM hu i j))).add
      (hY.contDiffOn.mul (liftM hv i j))
  have hΨ : ContDiffOn ℝ ∞ (fun z : Parameter => Ψ z.1 z.2) U := by
    change ContDiffOn ℝ ∞ (fun z : Parameter => φ z.2 + z.1.1 * u.2 z.2 + z.1.2 * v.2 z.2) U
    exact ((liftR hφ).add (hX.contDiffOn.mul (liftR hψ))).add (hY.contDiffOn.mul (liftR hχ))
  have hSym (z : Parameter) (hz : z ∈ U) : (G z.1 z.2).IsSymm := by
    have hz' := hSymm z.2 hz
    exact affineMetric_symm (affineMetric_symm hz'.1 hz'.2.1 _) hz'.2.2 _
  have hZero (p : Four) : G (0,0) p = g p := by
    unfold G boundaryMetricPlane
    rw [affineMetric_zero, affineMetric_zero]
  have hData (p : Four) (hp : p ∈ S) : ∃ O : Set Parameter,
      IsOpen O ∧ ((0,0),p) ∈ O ∧ O ⊆ U ∧
      (∀ z ∈ O, (G z.1 z.2).IsSymm ∧ (spatialBlock (G z.1 z.2)).PosDef ∧
        0 < blockLapseSq (G z.1 z.2)) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun z : Parameter => spatialBlock (G z.1 z.2) i j) O) ∧
      ContDiffOn ℝ ∞ (fun z : Parameter => blockLapse (G z.1 z.2)) O ∧
      ∀ i, ContDiffOn ℝ ∞ (fun z : Parameter => shiftOf (G z.1 z.2) i) O := by
    have h0 := hADM p hp
    obtain ⟨O,hO,hpO,hOU,hAdm,hH,hN,hV⟩ :=
      exists_parameterADM_patch (z := ((0,0),p)) (G := fun z => G z.1 z.2) hU hp hG hSym
        (by simpa only [hZero] using h0.1) (by simpa only [hZero] using h0.2)
    refine ⟨O,hO,hpO,hOU,fun z hz => ⟨hSym z (hOU hz), (hAdm z hz).1, ?_⟩,hH,hN,hV⟩
    have H := (hAdm z hz).2.1
    by_contra! hh
    exact H.ne' (Real.sqrt_eq_zero_of_nonpos hh)
  constructor
  · intro p hp
    obtain ⟨O,hO,hpO,hOU,hAdm,hH,hN,hV⟩ := hData p hp
    have hNp : ∀ᶠ q in 𝓝 p, q ∈ S := hS.mem_nhds hp
    exact einsteinScalarLagrangeCurrent_time_legendre_patch (c := c) (g := g) (φ := φ)
      (u := u) (v := v) hO hpO
      ((hu.contDiffAt hNp).of_le (by simp)) ((hv.contDiffAt hNp).of_le (by simp))
      (hNp.mono fun q hq => (hSymm q hq).2.1) (hNp.mono fun q hq => (hSymm q hq).2.2)
      hAdm hH hN hV (hΨ.mono hOU)
  · intro i p hp
    obtain ⟨O,hO,hpO,_,hAdm,hH,hN,hV⟩ := hData p hp
    have hJets := boundaryJets_contDiffOn
      (h := fun a q => spatialBlock (G a q)) (N := fun a q => blockLapse (G a q))
      (V := fun a i q => shiftOf (G a q) i) c hO hH hN hV (fun z hz =>
        ⟨(hAdm z hz).2.1.det_pos, Real.sqrt_pos.2 (hAdm z hz).2.2⟩)
    have hR : ContDiffOn ℝ ∞ (fun z : Parameter => boundaryGeometricWeight (G z.1) z.2) O :=
      hJets.2.1
    have hRaxes := boundaryPlane_axis_smooth hO hR hpO
    have hVaxes := boundaryPlane_axis_smooth hO (hV i) hpO
    apply ContDiffAt.contDiffWithinAt
    unfold boundaryCrossedShift
    simpa only [G, boundaryMetricPlane_X, boundaryMetricPlane_Y] using
      (((hRaxes.2.mul hVaxes.1).sub (hRaxes.1.mul hVaxes.2)).div_const c.gamma)

/-- The crossed density vanishes wherever the second perturbation has a
zero metric value. -/
theorem boundaryCrossedShift_zero {c : Constants} {g : Metric4} {u v : Source} {p : Four}
    (hv : v.1 p = 0) (i : Axis) : boundaryCrossedShift c g u v i p = 0 := by
  have he (s : ℝ) : affineMetric g v.1 s p = g p := by
    simp [affineMetric,hv]
  simp only [boundaryCrossedShift, boundaryGeometricWeight, boundarySpatialVolume, he,
    deriv_const, zero_mul, mul_zero, sub_self, zero_div]

/-- On a spatial slice where the second perturbation is carried by a
compact set, the time flux is the negative integral of the canonical
pairing. The first perturbation can be spatially noncompact. -/
theorem integral_einsteinScalarLagrangeCurrent_time_legendre {c : Constants}
    {g : Metric4} {φ : Function4} {u v : Source} {I : Set ℝ} (hI : IsOpen I)
    {t : ℝ} (ht : t ∈ I) {K : Set Space3} (hK : IsCompact K)
    (hZ : ∀ y ∉ K, ZeroPerturbationGerm v (t,y))
    (hPoint : ∀ y, einsteinScalarLagrangeCurrent c g φ u v 0 (t,y) =
      -(pairing (boundaryLegendreDirection c g φ u (t,y)) (boundaryLegendreDirection c g φ v (t,y)) +
        sliceDensityDivergence (boundaryCrossedShift c g u v) (t,y)))
    (hJ : ∀ i, ContDiffOn ℝ 1 (boundaryCrossedShift c g u v i) (Prod.fst ⁻¹' I))
    (hcur : Continuous (fun y => einsteinScalarLagrangeCurrent c g φ u v 0 (t,y))) :
    (∫ y, einsteinScalarLagrangeCurrent c g φ u v 0 (t,y)) =
      -(∫ y, pairing (boundaryLegendreDirection c g φ u (t,y))
        (boundaryLegendreDirection c g φ v (t,y))) := by
  let j := boundaryCrossedShift c g u v
  let f (y : Space3) := einsteinScalarLagrangeCurrent c g φ u v 0 (t,y)
  let k (y : Space3) := pairing (boundaryLegendreDirection c g φ u (t,y))
    (boundaryLegendreDirection c g φ v (t,y))
  have hF : Integrable f := hcur.integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK fun y hy => einsteinScalarLagrangeCurrent_zero_of_germ
      (Or.inr (hZ y hy)) 0)
  have hJs (i : Axis) : ContDiff ℝ 1 (fun y => j i (t,y)) := contDiffOn_univ.mp
    ((hJ i).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => show (t,y).1 ∈ I from ht))
  have hJc (i : Axis) : HasCompactSupport (fun y => j i (t,y)) :=
    HasCompactSupport.intro hK fun y hy => boundaryCrossedShift_zero (hZ y hy).1.self_of_nhds i
  have he (y : Space3) : k y = -f y - ∑ i, partialD (fun r => j i (t,r)) i y := by
    have hpoint : f y = -(k y + sliceDensityDivergence j (t,y)) := hPoint y
    rw [hpoint]
    have hd (i : Axis) : d4 (j i) i.succ (t,y) = partialD (fun r => j i (t,r)) i y :=
      (spatialDerivative hI (hJ i) ht i y).symm
    simp only [sliceDensityDivergence, hd]
    ring
  have h := integral_timeBoundaryDensity_of_compactDivergence (B := fun y => -f y)
    (J := fun i y => -j i (t,y)) hF.neg (fun i => (hJs i).neg) (fun i => (hJc i).neg) (A := k)
    (fun y => by
      rw [he, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp [partialD])
  rw [integral_neg] at h
  change (∫ y, f y) = -(∫ y, k y)
  rw [h, neg_neg]

end QG.Scalar.Fields
