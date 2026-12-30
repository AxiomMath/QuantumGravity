import QG.Scalar.Dynamics.Einstein.Transport.OrbitFaces
import QG.Scalar.Dynamics.Einstein.Transport.OrbitSmallDirections
import QG.Scalar.Dynamics.Einstein.Transport.OrbitRanges
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitStepSelect

/-! `sp:II:dy:fit-theorem`. A vanishing restart through the two regular changes and a
signed particle wait. The unweighted particle amplitude can stay of order one. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (TangentBound regularMark xNorm_eq_of_ae xNorm_nonneg xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_zero_eq_normAmp xNorm_sub_le_add amplitude_norm_of_order)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {X : Realized c} {e : Canonical.Background X} {U : Set History}
    {f : Factors X} {A : Shear c} {S : Sectors X.H} {T : History → Tangent}
    {L : ℕ → ℝ} {hl : ∀ n, 0 < L n} {d h : ℕ → History} {i : ℕ}
    {a q p x : ℕ → Amp} {R V W : ℕ → Tangent}

/-- A vanishing fitted restart forces zero particle energy even
when the shift is taken before the first colour arc. -/
theorem OrbitStart.zero_of_fit (start : OrbitStart f A S hl a q R)
    (w : Windows) (hL : Tendsto L atTop atTop)
    (ha : Tendsto (fun n => xNorm 2 (a n)) atTop (𝓝 0)) :
    Tendsto (fun n => xNorm 2 (toEnergy c (q n))) atTop (𝓝 0) := by
  have hk := orbit_bounded_shear A hL hl start.input
  have ha' : Tendsto (fun n => xNorm 2 (toEnergy c (toAmp c (a n)))) atTop (𝓝 0) :=
    ha.congr fun n => (xNorm_eq_of_ae _ (toEnergy_toAmp c _)).symm
  exact (start.fit.zero_iff (orbit_entry_labels w hL hk).1.smooth 2).mpr
    (orbit_entry_all_zero w hL hk (orbit_shear_zero A hL hl start.input ha') 2)

theorem orbit_small_step (w : Windows) (hL : Tendsto L atTop atTop)
    (directions : OrbitDirections e T) (hU : Canonical.GoodFamily e U)
    (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n)) (hi : ∀ n, i < (h n).length)
    (ha : OrbitFit c L a (fun n => Canonical.restart e (h n) i))
    (start : OrbitStart f A S hl a q R) (finish : OrbitReturn f A S hl p x V)
    (hFlight : CutExpansion S c.hbar L (fun n => particleFlight f S (L n) (waitTime (h n) i)
      (toEnergy c (q n)) (toEnergy c (p n))) W)
    (hW : ∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (W n))
    (hSmall : ∀ g, Annular g → Tendsto (fun n => normAmp ((W n).direct g -
      freeFlight (waitTime (h n) i) g)) atTop (𝓝 0))
    (hq : Tendsto (fun n => xNorm 2 (toEnergy c (q n))) atTop (𝓝 0))
    (hp : Tendsto (fun n => normAmp (toEnergy c (p n))) atTop (𝓝 0)) :
    OrbitSuccessor e T f A S hl h i a
      (fun n => toEnergy c (responseUndo A (L n) (x n))) := by
  have hExact (n : ℕ) := (regular_restart e
    (regularMark e (regular_of_goodFamily e hU (hd n)) (hm n)) (hi n)).1
  have ha₀ := start.zero w hL hq
  have hr := (ha.zero_iff hExact 6).mp (ha₀ 6)
  have hNext := marked_follow_take_succ_xNorm_tendsto_zero e hU hd hm i hr
  have hZ := (orbit_entry_labels w hL (orbit_bounded_undo A hL hl finish.entry)).1
  have hz₀ := finish.zero w hL hp
  have hDirections := particle_directions_small A hl ha.fitted hZ (ha₀ 2) (hz₀ 2)
    start.limit finish.limit h T i (fun n => waitTime (h n) i)
    ((directions hU hd hm).2 i hr) hW hSmall
  refine ⟨OrbitFit.of_vanishing hZ (fun n =>
    (mark_bound e hU (hd n) (marked_take (hm n) (i+1))).1) hz₀ hNext,
    _,V,finish.cut,⟨_,R,W,start.cut,hFlight,hW,hDirections⟩,
    Or.inr ⟨(orbit_entry_labels w hL finish.input).1,hp,?_⟩⟩
  simpa only [xNorm_zero_eq_normAmp] using hNext 0

/-- The low clock and the narrow cone have an exact free tangent
at the moving signed date and preserve the particle energy. -/
theorem OrbitFreeRange.step {w : Windows} (free : OrbitFreeRange c w L q)
    (low : SoftOrbitFlight f S w.stage) (cone : OrbitConeFlight f S w)
    (hL : Tendsto L atTop atTop) (directions : OrbitDirections e T)
    (hU : Canonical.GoodFamily e U)
    (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n)) (hi : ∀ n, i < (h n).length)
    (ha : OrbitFit c L a (fun n => Canonical.restart e (h n) i))
    (start : OrbitStart f A S hl a q R)
    (finish : OrbitReturn f A S hl (fun n => freeFlight (waitTime (h n) i) (q n)) x V)
    (hq : ∀ m, Tendsto (fun n => xNorm m (toEnergy c (q n))) atTop (𝓝 0)) :
    OrbitSuccessor e T f A S hl h i a
      (fun n => toEnergy c (responseUndo A (L n) (x n))) := by
  let t (n : ℕ) := waitTime (h n) i
  obtain ⟨B,hB⟩ := orbit_wait_bounded e hU i
  have hTime : ∃ B : ℝ, ∀ᶠ n in atTop, |t n| ≤ B :=
    ⟨B,.of_forall fun n => hB _ (hd n) _ (hm n)⟩
  refine orbit_small_step w hL directions hU hd hm hi ha start finish
    (free.flight low cone hL hTime start.entry hq)
    ⟨1,.of_forall fun n => freeCutTangent_bound (t n)⟩ ?_ (hq 2) ?_
  · intro g _
    change Tendsto (fun n => normAmp (freeFlight (t n) g - freeFlight (t n) g)) atTop (𝓝 0)
    simp only [sub_self,normAmp_zero]
    exact tendsto_const_nhds
  · refine (hq 0).congr fun n => ?_
    rw [xNorm_zero_eq_normAmp,(orbit_entry_flight start.entry t).2 n,normAmp_flight]

end QG.Scalar.Dynamics.Einstein
