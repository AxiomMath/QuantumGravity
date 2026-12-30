import QG.Scalar.Measurements.Stations.Variation.StationChangeChart
import QG.Scalar.Measurements.Stations.Variation.StationChangeOriginal
import QG.Scalar.Measurements.Stations.Variation.StationChangeSlice
import QG.Scalar.Measurements.Stations.Variation.StationChangeJet

/-! Exact optical velocity of every physical Ward test on the common initial ball. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)
open Geometry.Dirichlet (StationaryEnergy)
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {τ b d ε : ℝ} {χ : Test} {hχ : Completion χ} {θ : Param}
  {F : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}
  {W : Label → ModeIndex → QuotientPoint → ℝ}

/-- Both spatial projections are evaluated on the free part of the very
same label. The radial variable is the original spatial radius. -/
theorem StationOpticalWard.changeRead
    (h : StationOpticalWard e hχ θ z τ d (-b) F u v W)
    (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hE : ∀ D : Canonical.Null.Diamond e d z,
      D.slab = Ioo (-τ) τ → Nonempty (StationEquatorFamily D))
    (hd : b < d) (hε : b < ε)
    (w : Label) (m : ModeIndex) (hm : m.type = .odd) :
    let K := fun r => singletonPsi e z (0,r)^2
    let M := stationChangeMixed modes m (stationChangeMetric c w)
    let T := stationChangeShear modes m (stationChangeMetric c w)
    let C := (Real.sqrt (angular m/(angular m-2)) * (angular m-2)) / Real.sqrt (c.gamma*c.hbar)
    ∀ r ∈ Ioo 0 b, DifferentiableAt ℝ (fun s => T s / (K s)^2) r ∧
      stationWaveTime (W w m) 1 (0,r) =
        -C * (M r / K r - r * K r * deriv (fun s => T s / (K s)^2) r) := by
  intro K M T C r hr
  obtain ⟨P,hz,Q,hQ,hW⟩ := h
  let D := P.realize hχ hz
  obtain ⟨H⟩ := hE D rfl
  let g := (faceWardVariation D w).1
  let Y := fun a => seedProjectedOddShear D modes m g a / a.2^2
  let p : QuotientPoint := (0,r)
  let a := Q p
  let L := fderiv ℝ Q p
  have hb := hr.1.trans hr.2
  have hDate : -b < p.1 := neg_lt_zero.mpr hb
  have hCut : p.1+p.2 < d := by simpa [p] using hr.2.trans hd
  have hPos : 0 < p.2 := hr.1
  have hCoord (y : QuotientPoint) (hy : -b ≤ y.1) (hy' : y.1+y.2 ≤ d) (hy'' : 0 < y.2) :
      P.q (Q y) = F y := (hW y hy hy' hy'').1
  have hPatch (s : ℝ) (hs : s ∈ Ioo 0 b) : Q (0,s) ∈ D.patch := by
    obtain ⟨_,ha,hp,_⟩ := hQ.interior (0,s) hDate.le
      (by simpa using (hs.2.trans hd).le) hs.1
    exact ⟨ha.1,ha.2,hp⟩
  have hSpatial (s : ℝ) (hs : s ∈ Ioo 0 b) :
      D.q (Q (0,s)) = (0,s) ∧ (Q (0,s)).2 = s * K s ∧
        fderiv ℝ D.q (Q (0,s)) (fderiv ℝ Q (0,s) (0,1)) = (0,1) := by
    have hcut : (0:ℝ)+s < d := by simpa using hs.2.trans hd
    obtain ⟨hF,hR⟩ := hQ.changeRadius hχ hz hCoord (p := (0,s)) hDate hcut hs.1
    have hFs := A.equator s ⟨(neg_lt_zero.mpr A.width).trans hs.1,hs.2.trans hε⟩
    refine ⟨hF.eq_of_nhds.trans hFs,?_,?_⟩
    · rw [hR.eq_of_nhds, stationOpticalRadius,hFs]
      exact mul_comm _ _
    have hdQ := (hQ.interior (0,s) hDate.le hcut.le hs.1).1.differentiableAt (by norm_num)
    have hD : DifferentiableAt ℝ P.q (Q (0,s)) :=
      ((D.chart.2.2.1 1).1.contDiffAt (D.chart.1.mem_nhds (hPatch s hs))).differentiableAt
        (by norm_num)
    have he := (stationChange_jet hχ hz P A (r := s) ⟨hs.1,hs.2.trans hε⟩).1
    rw [← hF.fderiv_eq, fderiv_comp _ hD hdQ, ContinuousLinearMap.comp_apply] at he
    exact he
  have hSlice (s : ℝ) (hs : s ∈ Ioo 0 b) :
      stationProbeMixed D modes m g (fderiv ℝ Q (0,s) (0,1)) (Q (0,s)) =
        s * M s / (Q (0,s)).2^2 ∧ Y (Q (0,s)) = T s / (K s)^2 := by
    obtain ⟨hq,hR,hder⟩ := hSpatial s hs
    obtain ⟨hM,hT⟩ := stationChange_slice D E hLift hRadius w modes m (hPatch s hs) hq hder
    refine ⟨hM,?_⟩
    change seedProjectedOddShear D modes m (faceWardVariation D w).1 (Q (0,s)) / _ = _
    rw [hT,hR,mul_pow,mul_div_mul_left _ _ (pow_ne_zero 2 hs.1.ne')]
  have hNear : W w m =ᶠ[𝓝 p] stationProbeCurl D modes m g ∘ Q := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hDate),
      (continuous_fst.add continuous_snd).continuousAt.eventually (gt_mem_nhds hCut),
      continuous_snd.continuousAt.eventually (lt_mem_nhds hPos)] with q ht hq hx
    exact (hW q ht.le hq.le hx).2 w m hm
  have hRad := (hQ.changeRadius hχ hz hCoord hDate hCut hPos).2
  have hZero : fderiv ℝ (fun q => (Q q).2) p (1,0) = 0 := by
    rw [hRad.fderiv_eq]
    exact (stationChange_jet hχ hz P A (r := r) ⟨hr.1,hr.2.trans hε⟩).2.2
  obtain ⟨ρ,hs,hx⟩ := hQ.changeDirections hDate.le hCut.le hPos hZero
  have hdQ : DifferentiableAt ℝ Q p :=
    (hQ.interior p hDate.le hCut.le hPos).1.differentiableAt (by norm_num)
  obtain ⟨hY,hVelocity⟩ := stationChange_original P hχ hz H w modes m hm
    (Q := Q) (hPatch r hr) hdQ hs hx hNear
  have hLine : HasDerivAt (fun s => T s / (K s)^2) (fderiv ℝ Y a (L (0,1))) r := by
    have hD : HasDerivAt (fun s => Q (0,s)) (L (0,1)) r :=
      hdQ.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r (0:ℝ)).prodMk (hasDerivAt_id' r))
    refine (hY.hasFDerivAt.comp_hasDerivAt r hD).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs'
    exact (hSlice s hs').2.symm
  have hK : 0 < K r := pow_pos (A.pos p (A.original p
    ⟨⟨neg_lt_zero.mpr A.width,A.width⟩,(neg_lt_zero.mpr A.width).trans hr.1,hr.2.trans hε⟩)).1 _
  refine ⟨hLine.differentiableAt,?_⟩
  have hM := (hSlice r hr).1
  have hA : a.2 = r * K r := (hSpatial r hr).2.1
  change stationWaveTime (W w m) 1 p = -(Real.sqrt (angular m / (angular m-2)) /
    Real.sqrt (c.gamma*c.hbar)) * (angular m-2) * a.2 *
    (stationProbeMixed D modes m g (L (0,1)) a - fderiv ℝ Y a (L (0,1))) at hVelocity
  change stationProbeMixed D modes m g (L (0,1)) a = r * M r / a.2^2 at hM
  rw [hLine.deriv, hVelocity, hM, hA]
  dsimp only [C]
  field_simp [hr.1.ne', hK.ne']

end QG.Scalar.Measurements.Stations
