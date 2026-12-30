import QG.ScalarModel.Histories
import QG.Canonical.FirstOrder
import QG.Canonical.CommonDevelopment
import QG.Geometry.Constraints.LocalGenerator

/-! Volumes I and II · Quotient-compatible reconstruction on the two-sided regular
development, with the ADM signs used for the complete Cauchy data. -/

noncomputable section
open MeasureTheory
open scoped ContDiff Topology Classical Matrix

namespace QG.Canonical.RegularSlices

open ScalarModel QG.Geometry CommonDevelopment

/-- The chosen constraint and gauge solution descends to smooth energy
classes in the same ball as the Hamiltonian energy. -/
def Descends (radius : ℝ) (lift : Amp → Aux) : Prop :=
  ∀ y z, inBall radius y → inBall radius z → SmoothEnergy y → SmoothEnergy z →
    y =ᵐ[volume] z → lift y = lift z

theorem inBall_congr {radius : ℝ} {y z : Amp} (h : y =ᵐ[volume] z) :
    inBall radius y ↔ inBall radius z := by
  have hw : xWeight 2 y =ᵐ[volume] xWeight 2 z := by
    filter_upwards [h] with k hk
    simp only [xWeight, weightedAmp, hk]
  have ha (a : Component) : (fun k => xWeight 2 y k a) =ᵐ[volume]
      (fun k => xWeight 2 z k a) := hw.fun_comp fun v => v a
  have hs : (∀ᵐ k ∂volume, Screen k (xWeight 2 y k)) ↔
      (∀ᵐ k ∂volume, Screen k (xWeight 2 z k)) := by
    refine Filter.eventually_congr ?_
    filter_upwards [hw] with k hk
    simp only [hk]
  have hp : pairAmp (xWeight 2 y) (xWeight 2 y) =
      pairAmp (xWeight 2 z) (xWeight 2 z) := by
    apply integral_congr_ae
    filter_upwards [hw] with k hk
    simp only [hk]
  simp only [inBall, X, Amplitude, xNorm, normAmp, hs, hp]
  exact and_congr_left fun _ => and_congr_left fun _ =>
    forall_congr' fun a => memLp_congr_ae (ha a)

/-- Both inverse Fourier representatives agree pointwise on equal classes. -/
theorem fields_congr {y z : Amp} (h : y =ᵐ[volume] z) :
    position y = position z ∧ velocity y = velocity z := by
  have hneg : ∀ᵐ k ∂volume, y (-k) = z (-k) :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h
  constructor <;> funext i r <;> simp only [position, velocity, inverseReal]
    <;> congr 2 <;> apply integral_congr_ae
    <;> filter_upwards [h,hneg] with k hk hnk <;> simp only [realMate, hk, hnk]

theorem cauchyData_congr (c : Constants) {y z : Amp} {a b : Aux}
    (h : y =ᵐ[volume] z) (ha : a = b) :
    cauchyData c a y = cauchyData c b z := by
  subst b
  obtain ⟨hq,hp⟩ := fields_congr h
  have hm : spatialMetric c y a = spatialMetric c z a := by
    funext r
    simp only [spatialMetric, hq]
  have hp' : spatialMomentum c y a = spatialMomentum c z a := by
    funext r
    simp only [spatialMomentum, hp]
  simp only [cauchyData, hm, hp', hq, hp]

/-- Smoothness of the reconstructed canonical data and all four auxiliary
slots in the same spacetime coordinates. -/
structure SmoothFields (lift : Amp → Aux) (f : ℝ → Amp) (I : Set ℝ) : Prop where
  position (i : Component) :
    ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => ScalarModel.position (f p.1) i p.2) (I ×ˢ Set.univ)
  velocity (i : Component) :
    ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => ScalarModel.velocity (f p.1) i p.2) (I ×ˢ Set.univ)
  conformal :
    ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => (lift (f p.1)).1.1 p.2) (I ×ˢ Set.univ)
  longitudinal (i : Axis) :
    ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => (lift (f p.1)).1.2 i p.2) (I ×ˢ Set.univ)
  lapse :
    ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => (lift (f p.1)).2.1 p.2) (I ×ˢ Set.univ)
  shift (i : Axis) :
    ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => (lift (f p.1)).2.2 i p.2) (I ×ˢ Set.univ)

theorem SmoothFields.scalar {lift : Amp → Aux} {f : ℝ → Amp} {I : Set ℝ}
    (h : SmoothFields lift f I) :
    ContDiffOn ℝ ∞ (scalarPath f) (I ×ˢ Set.univ) :=
  h.position sc

theorem SmoothFields.metric {lift : Amp → Aux} {f : ℝ → Amp} {I : Set ℝ}
    (h : SmoothFields lift f I) (c : Constants) (i j : Index) :
    ContDiffOn ℝ ∞ (fun p => metricPath c lift f p i j) (I ×ˢ Set.univ) := by
  let hsp := fun p : ScalarModel.Four => spatialMetric c (f p.1) (lift (f p.1)) p.2
  let lapse := fun p : ScalarModel.Four => 1 + (lift (f p.1)).2.1 p.2
  let shift := fun (j : Axis) (p : ScalarModel.Four) => (lift (f p.1)).2.2 j p.2
  let lower := fun (j : Axis) (p : ScalarModel.Four) => ∑ k, hsp p j k * shift k p
  have hsp' (i j : Axis) : ContDiffOn ℝ ∞ (fun p => hsp p i j) (I ×ˢ Set.univ) := by
    simpa only [hsp, spatialMetric, Matrix.of_apply] using
      ((contDiffOn_const.add h.conformal).mul contDiffOn_const).add
        (contDiffOn_const.mul (h.position (tt i j)))
  have hlapse : ContDiffOn ℝ ∞ lapse (I ×ˢ Set.univ) := contDiffOn_const.add h.lapse
  have hshift (i : Axis) : ContDiffOn ℝ ∞ (shift i) (I ×ˢ Set.univ) := h.shift i
  have hlower (i : Axis) : ContDiffOn ℝ ∞ (lower i) (I ×ˢ Set.univ) := by
    apply ContDiffOn.sum
    intro j _
    exact (hsp' i j).mul (hshift j)
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => hlower j) j
    have hv : ContDiffOn ℝ ∞ (fun p => ∑ k, lower k p * shift k p) (I ×ˢ Set.univ) := by
      apply ContDiffOn.sum
      intro j _
      exact (hlower j).mul (hshift j)
    exact (hlapse.pow 2).neg.add hv
  · exact Fin.cases (hlower i) (fun j => hsp' i j) j

/-- The metric and scalar slots of the local Hamiltonian vector on the
actual stationary solution, in the chosen lapse and shift. -/
structure Velocities (c : Constants) (lift : Amp → Aux) (f : ℝ → Amp) (t : ℝ)
    (r : Space3) : Prop where
  metric (i j : Axis) :
    let a := lift (f t)
    let V := Hamiltonian.generator c (Energy.data (f t)) (Energy.potentials a)
      (1 + a.2.1) a.2.2 r
    HasDerivAt (fun s => spatialMetric c (f s) (lift (f s)) r i j) (V.metric i j) t
  scalar :
    let a := lift (f t)
    let V := Hamiltonian.generator c (Energy.data (f t)) (Energy.potentials a)
      (1 + a.2.1) a.2.2 r
    HasDerivAt (fun s => position (f s) sc r) V.phi t

/-- The reconstruction uses the existing flow through both endpoints.
The two ADM identities use the very same solved data. -/
structure Reconstructs (c : Constants) (lift : Amp → Aux) (f : ℝ → Amp) (T : ℝ) : Prop where
  smooth : ∃ I : Set ℝ, IsOpen I ∧ Set.Icc (-T) T ⊆ I ∧ SmoothFields lift f I
  velocity : ∀ t ∈ Set.Icc (-T) T, ∀ r, Velocities c lift f t r

theorem Velocities.metricADM {c : Constants} {lift : Amp → Aux} {f : ℝ → Amp}
    {t : ℝ} {r : Space3} (h : Velocities c lift f t r) (i j : Axis) :
    let a := lift (f t)
    let D := cauchyData c a (f t)
    HasDerivAt (fun s => spatialMetric c (f s) (lift (f s)) r i j)
      (2 * (1+a.2.1 r) * D.curvature r i j + lieMetric D.metric a.2.2 i j r) t := by
  have hm := h.metric i j
  dsimp only at hm ⊢
  rw [Hamiltonian.metric_component, metricRate, normalSpeed, Energy.metric_data,
    Energy.momentum_data] at hm
  convert hm using 1
  simp only [cauchyData, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Pi.add_apply,
    Pi.one_apply]
  ring

theorem Velocities.scalarADM {c : Constants} {lift : Amp → Aux} {f : ℝ → Amp}
    {t : ℝ} {r : Space3} (h : Velocities c lift f t r) :
    let a := lift (f t)
    let D := cauchyData c a (f t)
    HasDerivAt (fun s => position (f s) sc r)
      ((1+a.2.1 r) * D.normalScalar r + ∑ i, a.2.2 i r * partialD D.scalar i r) t := by
  have hs := h.scalar
  simp only [Hamiltonian.generator] at hs
  rw [Energy.metric_data] at hs
  simpa only [Energy.data, cauchyData, Pi.add_apply, Pi.one_apply] using hs

theorem Velocities.normalScalar {c : Constants} {lift : Amp → Aux} {f : ℝ → Amp}
    {t : ℝ} {r : Space3} (h : Velocities c lift f t r) (hn : 0 < 1+(lift (f t)).2.1 r) :
    let a := lift (f t)
    let D := cauchyData c a (f t)
    (deriv (fun s => position (f s) sc r) t -
      ∑ i, a.2.2 i r * partialD D.scalar i r) / (1+a.2.1 r) = D.normalScalar r := by
  dsimp only
  rw [h.scalarADM.deriv, add_sub_cancel_right, mul_div_cancel_left₀ _ hn.ne']

theorem Velocities.normalMetric {c : Constants} {lift : Amp → Aux} {f : ℝ → Amp}
    {t : ℝ} {r : Space3} (h : Velocities c lift f t r) (hn : 0 < 1+(lift (f t)).2.1 r)
    (i j : Axis) :
    let a := lift (f t)
    let D := cauchyData c a (f t)
    (deriv (fun s => spatialMetric c (f s) (lift (f s)) r i j) t -
      lieMetric D.metric a.2.2 i j r) / (2 * (1+a.2.1 r)) = D.curvature r i j := by
  dsimp only
  rw [(h.metricADM i j).deriv, add_sub_cancel_right, mul_div_cancel_left₀ _ (by positivity)]

end QG.Canonical.RegularSlices
