import QG.Scalar.Measurements.Stations.Cells.StationCellForce
import QG.Scalar.Measurements.Stations.Cells.StationCellReparam

/-! Solve the transverse recursion on the conformal image of each
fixed affine cell, through its two endpoints. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {C : StationCellCore} {U : Set StationCellPoint} {d : ℕ}
  {p : StationCellPoint} {f : ℝ → ℝ}

theorem StationCellCore.Analytic.transverse (h : C.Analytic U) (hp : p ∈ U)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ioo (-(1/3:ℝ)) (1/3))
    (hM : ∀ j, j < d → ∀ k, k < j + 2 → (C.wave p).moment f j k = 0)
    (a : ℝ) {j : ℕ} (hj : j ≤ d) :
    ContDiff ℝ ∞ ((C.wave p).transverse f a j) ∧
      tsupport ((C.wave p).transverse f a j) ⊆ Ioo (-(1/3:ℝ)) (1/3) :=
  (C.wave p).transverse_smooth f a hs (fun _ hi => hM _ (hi.trans_le hj))
    (fun k => ((h.wave d).jet (StationCellRegular.fixed hf) hj k).1 p hp)

/-- Given the coefficient cancellations, there is a smooth extension
of all jets by zero in physical radius, satisfying the primitive
identities for the full potential at every real angular parameter. -/
theorem StationCellCore.Analytic.jets (h : C.Analytic U) (hp : p ∈ U) (hw : 0 < p.2)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ioo (-(1/3:ℝ)) (1/3))
    (hM : ∀ j, j < d → ∀ k, k < j + 2 → (C.wave p).moment f j k = 0) (a : ℝ) :
    ∃ F, StationCellJets C p f a d F := by
  let X := C.coordinate p
  let W := C.wave p
  have ht {j : ℕ} (hj : j ≤ d) := h.transverse hp hf hs hM a hj
  have hX := h.increasing hp hw
  have hX' (x : ℝ) (hx : x ∈ StationCellInterval) :
      ContDiffAt ℝ ∞ X x ∧ deriv X x = W.width * W.jac x :=
    ⟨(hX x hx).1,(h.coordinate hp x hx).2.deriv⟩
  have hF (j : ℕ) (hj : j ≤ d) :
      ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ Ioo (X (-(1/2))) (X (1/2)) ∧
        ∀ ξ ∈ StationCellInterval, g (X ξ) = W.transverse f a j ξ :=
    (stationCellChange hX).2 _ (ht hj).1 (ht hj).2
  choose! F hSmooth hSupp hRead using hF
  have hC (j : ℕ) (hj : j < d) (k : ℕ) : ContinuousOn (W.load f j k) StationCellInterval :=
    fun x hx => (((h.wave d).load (StationCellRegular.fixed hf) hj k).1 p hp x hx).continuousAt
      |>.continuousWithinAt
  have hInt (j : ℕ) (hj : j < d) {x : ℝ} (hx : x ∈ StationCellInterval) :
      W.width * (∫ y in (-(1/2:ℝ))..x, W.potentialLoad f a j y) =
        ∫ y in (X (-(1/2)))..(X x), stationCellForce (C.potential p a) F j y :=
    stationCellReparam_integral hX'
      (h.force_continuous hp a (fun i hi => hSmooth i (hi.trans hj.le)))
      (h.force_eq hp (fun i hi => hRead i (hi.trans hj.le))) hx
  refine ⟨F,hSmooth,hSupp,hRead,?_,?_⟩
  · intro j hj x hx
    rw [← stationCellImage hX] at hx
    obtain ⟨ξ,hξ,rfl⟩ := hx
    have hD (k : ℕ) : DifferentiableAt ℝ (W.jet f j k) ξ :=
      (((h.wave d).jet (StationCellRegular.fixed hf) hj.le k).1 p hp ξ hξ).differentiableAt (by simp)
    have hd := stationCellReparam_deriv (hRead j hj.le) hξ hw (h.rate hp ξ hξ).2
      (h.coordinate hp ξ hξ).2 ((hSmooth j hj.le).differentiable (by simp) _)
      ((ht hj.le).1.differentiable (by simp) _)
    change W.rate ξ / W.width * deriv (W.transverse f a j) ξ = deriv (F j) (X ξ) at hd
    change F (j+1) (X ξ) = -(1/2:ℝ) * deriv (F j) (X ξ) +
      (1/2:ℝ) * ∫ y in (X (-(1/2)))..(X ξ), stationCellForce (C.potential p a) F j y
    rw [hRead _ hj _ hξ,W.transverse_succ f a hw j hξ hD (hC j hj),← hInt j hj hξ,
      mul_assoc (-(1/2:ℝ)),hd]
    ring
  intro j hj
  have hEnd : (1/2:ℝ) ∈ StationCellInterval := right_mem_Icc.mpr (by norm_num)
  exact (hInt j hj hEnd).symm.trans (mul_eq_zero_of_right _
    (W.potentialLoad_zero f a hw j (hC j hj) (hM j hj)))

variable {n : ℕ} {G b y r : ℝ} {u : ℝ × ℝ} {B : StationCellBasis n}
  (T : StationCellChoice (stationCellMatrix d C.wave B) U G b u y r)

/-- The same kernel choice supplies every harmonic on both members
of the selected pair. -/
theorem StationCellChoice.jets (h : C.Analytic U)
    {q : StationCellPlace} (hq : q ∈ stationCellRegion u y r) (hw : 0 < q.2.2)
    (s : Bool) (a : ℝ) :
    ∃ F, StationCellJets C (stationCellParam G b q) (T.profile B s q) a d F := by
  obtain ⟨hf,hs⟩ := stationCellMix_smooth B.test B.smooth (T.weight s q)
  exact h.jets (T.inside hq) hw hf hs (T.moments (h.wave d) s hq) a

end QG.Scalar.Measurements.Stations
