import QG.Scalar.Dynamics.Einstein.Transport.OrbitMarkedSet
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitStepSelect
import QG.Scalar.Dynamics.Einstein.Transport.OrbitTangentJoint
import QG.Scalar.Dynamics.Einstein.Rotations.RotationDirections

/-! The physical tangent at a convergent sequence of positive restarts and signed waits. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)
open QG.Scalar.Geometry (AmpCore regularMark)
open private amplitude_dist from QG.Scalar.Dynamics.Einstein.Rotations.RotationDirections

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The tangent on each fixed core input converges in physical amplitude at the limiting wait. -/
theorem orbit_positive_tangent {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {F : Geometry.EinsteinFlow c} {r : ℝ} {U : Set History} {d h : ℕ → History} {i : ℕ}
    (hs : OrbitStability e) (hC : OrbitTangentControl F r) (hδ : 2 * e.small ≤ r)
    (hτ : 4 * e.time ≤ F.time) (hU : Canonical.GoodFamily e U)
    (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n)) (hi : ∀ n, i < (h n).length)
    {u : Amp} {t : ℝ} (hu : SmoothEnergy u) (hp : 0 < xNorm 6 u)
    (hSize : xNorm 6 u ≤ e.small) (hTime : |t| * xNorm 6 u ≤ e.time)
    (hExact : ∀ m, Tendsto (fun n => xNorm m (Canonical.restart e (h n) i - u)) atTop (𝓝 0))
    (ht : Tendsto (fun n => waitTime (h n) i) atTop (𝓝 t)) {v : Amp} (hv : AmpCore c v) :
    AmpCore c (F.tangent u v t) ∧
      Tendsto (fun n => normAmp (toAmp c (F.tangent (Canonical.restart e (h n) i) v
        (waitTime (h n) i)) - toAmp c (F.tangent u v t))) atTop (𝓝 0) := by
  let δ := 2 * xNorm 6 u
  let T := F.time / δ
  have hδ' : δ ∈ Ioc 0 r := ⟨mul_pos zero_lt_two hp,
    (mul_le_mul_of_nonneg_left hSize zero_le_two).trans hδ⟩
  have htInside : |t| < T := by
    apply (lt_div_iff₀ hδ'.1).2
    calc
      |t| * δ = 2 * (|t| * xNorm 6 u) := by dsimp only [δ]; ring
      _ ≤ 2 * e.time := mul_le_mul_of_nonneg_left hTime zero_le_two
      _ < 4 * e.time := by linarith only [e.positive.2.2.1]
      _ ≤ F.time := hτ
  obtain ⟨hComp,M,hM⟩ := orbit_marked_set hs hU δ
  let A := insert u (orbitMarkedSet e U δ)
  let M' (m : ℕ) := max (xNorm m u) (M m)
  have hA (z : Amp) (hz : z ∈ A) : SmoothEnergy z ∧ xNorm 6 z ≤ δ := by
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact ⟨hu, le_mul_of_one_le_left hp.le one_le_two⟩
    · exact ⟨hz.1,hz.2.1⟩
  have hBounds (z : Amp) (hz : z ∈ A) (m : ℕ) : xNorm m z ≤ M' m := by
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact le_max_left _ _
    · exact (hM z hz m).trans (le_max_right _ _)
  have hCompact : IsCompact (coordinates 2 '' A) := by
    rw [show A = insert u (orbitMarkedSet e U δ) from rfl, image_insert_eq]
    exact hComp.insert _
  obtain ⟨⟨K,hI⟩,_,hUniform⟩ := hC hδ' hA hBounds hCompact hv
  have huA : u ∈ A := mem_insert _ _
  have hPhysical := (hI u huA).physical hv
  have hLimitCore := (hPhysical.1 t htInside.le).1
  have hDateCont : ContinuousAt (fun q => ampLp (toAmp c (F.tangent u v q))) t := by
    apply hPhysical.2.continuousAt
    apply mem_interior_iff_mem_nhds.mp
    rw [interior_Icc]
    exact abs_lt.mp htInside
  have hDates := hDateCont.tendsto.comp ht
  let y (n : ℕ) := Canonical.restart e (h n) i
  let w (n : ℕ) := waitTime (h n) i
  have hReg (n : ℕ) := regular_of_goodFamily e hU (hd n)
  have hSmooth (n : ℕ) : SmoothEnergy (y n) :=
    (regular_restart e (regularMark e (hReg n) (hm n)) (hi n)).1
  have hSizes := orbit_norm_limit (fun n => hSmooth n 6) (hu 6) (hExact 6)
  have hY (n : ℕ) (hn : xNorm 6 (y n) < δ) : y n ∈ A := by
    obtain ⟨k,hk,hEq⟩ := marked_restart e (hReg n) (hm n) i
    apply mem_insert_of_mem
    exact ⟨hSmooth n,hn.le,_,mem_insert_of_mem _ ⟨_,hd n,k,hk,rfl⟩,hEq⟩
  refine ⟨hLimitCore,tendsto_order.2 ⟨fun a ha => .of_forall fun _ =>
    ha.trans_le (Real.sqrt_nonneg _),?_⟩⟩
  intro ε hε
  obtain ⟨η,hη,hNear⟩ := hUniform (ε/2) (half_pos hε)
  have hδSize : xNorm 6 u < δ := by dsimp only [δ]; linarith only [hp]
  filter_upwards [hSizes.eventually_lt_const hδSize, ht.abs.eventually_lt_const htInside,
    (hExact 2).eventually_lt_const hη, Metric.tendsto_nhds.mp hDates (ε/2) (half_pos hε)]
    with n hn hWait hClose hDate
  have hyA := hY n hn
  have hMovingCore := (((hI (y n) hyA).physical hv).1 (w n) hWait.le).1
  have hBase := hNear (y n) hyA u huA hClose (w n) hWait.le
  rw [← amplitude_dist hMovingCore.2 hLimitCore.2]
  exact (dist_triangle _ (ampLp (toAmp c (F.tangent u v (w n)))) _).trans_lt
    ((add_lt_add hBase hDate).trans_eq (add_halves ε))

end QG.Scalar.Dynamics.Einstein
