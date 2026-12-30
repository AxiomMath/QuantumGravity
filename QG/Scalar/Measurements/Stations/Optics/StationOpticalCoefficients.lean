import QG.Scalar.Measurements.Stations.Optics.StationOpticalAxis
import QG.Scalar.Measurements.Stations.Optics.StationOpticalPotentials

/-! Smooth optical coefficients for a family of reflected singleton charts. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false

theorem stationOpticalCoefficients {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b : ℝ} {z : Param → Label} {D : ∀ y, Canonical.Null.Diamond e b (z y)}
    {O : Set Param} (ho : IsOpen O) {ε : ℝ} (hε : 0 < ε)
    (hS : ∀ y ∈ O, Nonempty (FacePastSphericalFields (D y)))
    {F : Param × QuotientPoint → QuotientPoint} :
    let I := Ioo (-ε) ε
    let U := O ×ˢ I ×ˢ I
    let ψ := fun p : Param × QuotientPoint => singletonPsi e (z p.1) (F p)
    let α := fun p : Param × QuotientPoint => singletonLapse e (z p.1) (F p)
    let v := fun y => seedUpper_speed (singletonPsi e (z y)) (singletonLapse e (z y))
      (singletonShift e (z y))
    let r := fun p => ψ p ^ 2 * (F p).2
    let E := fun p : Param × QuotientPoint => α p ^ 2 *
      (fderiv ℝ (fun q => F (p.1,q)) p.2 (1,1)).1 *
      (fderiv ℝ (fun q => F (p.1,q)) p.2 (1,-1)).1
    ContDiffOn ℝ ∞ F U → ContDiffOn ℝ ∞ ψ U → ContDiffOn ℝ ∞ α U →
    (∀ p ∈ U, (F p).1 ∈ (D p.1).slab) →
    (∀ p ∈ U, F (p.1,p.2.1,-p.2.2) = ((F p).1,-(F p).2)) →
    (∀ p ∈ U, 0 < p.2.2 → 0 < (F p).2) →
    (∀ p ∈ U, let f := fun q => F (p.1,q)
      let A := fderiv ℝ f p.2 (1,1)
      let B := fderiv ℝ f p.2 (1,-1)
      0 < A.1 ∧ 0 < B.1 ∧ A.2 = v p.1 ((F p).1,-(F p).2)*A.1 ∧ B.2 = -v p.1 (F p)*B.1) →
    ∃ u w : Param × QuotientPoint → ℝ, ContDiffOn ℝ ∞ u U ∧ ContDiffOn ℝ ∞ w U ∧
      ∀ p ∈ U, let L := fderiv ℝ (fun q => r (p.1,q)) p.2
        0 < 1+p.2.2^2*u p ∧ (0 < p.2.2 →
          (1+p.2.2^2*u p)/p.2.2^2 = E p/(r p)^2 ∧
          w p = -(3*(E p+L (1,1)*L (1,-1))/(r p)^2)) := by
  intro I U ψ α v r E hF hψ hα hDate hReflect hRadius hSlope
  have hI : IsOpen I := isOpen_Ioo
  have hU : IsOpen U := ho.prod (hI.prod hI)
  have hr : ContDiffOn ℝ ∞ r U := (hψ.pow 2).mul hF.snd
  have hSlice (p : Param × QuotientPoint) (hp : p ∈ U) (w : QuotientPoint) :
      fderiv ℝ (fun q => F (p.1,q)) p.2 w = fderiv ℝ F p (0,w) := by
    have hAt := (hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hLine := hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2
    exact DFunLike.congr_fun (hAt.hasFDerivAt.comp p.2 hLine).fderiv w
  have hSlopeSmooth (w : QuotientPoint) : ContDiffOn ℝ ∞
      (fun p : Param × QuotientPoint => (fderiv ℝ F p (0,w)).1) U :=
    ((hF.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const).fst
  have hE : ContDiffOn ℝ ∞ E U := by
    refine (((hα.pow 2).mul (hSlopeSmooth (1,1))).mul (hSlopeSmooth (1,-1))).congr ?_
    intro p hp
    dsimp only [E]
    rw [hSlice p hp (1,1),hSlice p hp (1,-1)]
  have hAxisSlice (y : Param) (hy : y ∈ O) :
      (∀ q ∈ I ×ˢ I, r (y,q.1,-q.2) = -r (y,q) ∧ E (y,q.1,-q.2) = E (y,q)) ∧
      (∀ q ∈ I ×ˢ I, 0 < E (y,q) ∧ (0 < q.2 → 0 < r (y,q))) ∧
      (∀ t ∈ I, E (y,t,0) = (deriv (fun s => r (y,t,s)) 0)^2) := by
    obtain ⟨S⟩ := hS y hy
    have hInto : MapsTo (fun q : QuotientPoint => (y,q)) (I ×ˢ I) U :=
      fun _ hq => ⟨hy,hq⟩
    have hSliceF : ContDiffOn ℝ ∞ (fun q : QuotientPoint => F (y,q)) (I ×ˢ I) :=
      hF.comp (contDiffOn_const.prodMk contDiffOn_id) hInto
    exact stationOpticalAxis S hε (F := fun q => F (y,q)) hSliceF
      (fun q hq => hDate (y,q) (hInto hq)) (fun q hq => hReflect (y,q) (hInto hq))
      (fun q hq => hRadius (y,q) (hInto hq)) (fun q hq => hSlope (y,q) (hInto hq))
  refine stationOpticalPotentials ho hε (r := r) (E := E) hr hE ?_ ?_ ?_
  · exact fun p hp => (hAxisSlice p.1 hp.1).1 p.2 hp.2
  · exact fun p hp => (hAxisSlice p.1 hp.1).2.1 p.2 hp.2
  · exact fun y hy => (hAxisSlice y hy).2.2

end QG.Scalar.Measurements.Stations
