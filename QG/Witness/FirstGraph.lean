import QG.Witness.Stages
import QG.Spectral.Forms

/-! Fix the field, energy and all calibration vectors before the approximation. The finite
comparison with one energy letter implies the displaced form-domain condition for the
continuum record. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Witness
open ScalarModel Construction Recognition

variable {c : Constants} {H : Hilbert} {F : Fock H c.hbar} {u : Label → H.E}
    {A : Arrays c.hbar} {J : ∀ i, Unitary (A.H i) H}

private theorem translateAtZero (O : FreeOrbit F) {z : Label} {x : H.E}
    (ht : Tendsto (fun i => J i ((A.osc i).dyn.S.act (.wait 0)
      ((A.osc i).dyn.displaced z))) A.grid.tail (𝓝 (F.free 0 x))) :
    Tendsto (fun i => J i ((A.osc i).dyn.displaced z)) A.grid.tail (𝓝 x) := by
  rw [← O.time,neg_zero,show ((0 : ℝ), (0 : Space3)) = (0 : Four) from rfl,O.identity] at ht
  simpa only [Cutoffs.waitZero] using ht

/-- Wait comparison on a total family, without assuming that its
vectors have finite energy. -/
theorem freeCharacteristics (O : FreeOrbit F) (hu : Total u)
    (hw : ∀ z t, Tendsto (fun i => J i ((A.osc i).dyn.S.act (.wait t)
      ((A.osc i).dyn.displaced z))) A.grid.tail (𝓝 (F.free t (u z)))) :
    CharLimits (fun i => (A.osc i).dyn.energy) F.energy J A.grid.tail := by
  let V := fun t i => conjugate (J i) ((A.osc i).dyn.S.act (.wait t))
  have hs (t) (v : H.E) :
      Tendsto (fun i => V t i v) A.grid.tail (𝓝 (O.V (-t,0) v)) := by
    apply strongOnTotal hu (V t) (O.V (-t,0)) _ v
    intro z
    have ht : Tendsto (fun i => V t i (J i ((A.osc i).dyn.displaced z)))
        A.grid.tail (𝓝 (O.V (-t,0) (u z))) := by
      simpa only [V,conjugate_apply,O.time] using hw z t
    refine ht.congr_dist ?_
    simp only [show ∀ i x y, dist (V t i x) (V t i y) = dist x y from
      fun i => (V t i).isometry.dist_eq]
    exact tendsto_iff_dist_tendsto_zero.mp (translateAtZero O (hw z 0))
  intro v t
  simp only [energyLaw]
  rw [← waveChar,waveForward c.quantum,← boundedDiag F.energy (forwardBB _ _)]
  have h := (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) (hs (-t * c.hbar) v)
  rw [O.time] at h
  exact h.congr (fun i => transportedInner (J i) _ _)

/-- The input tests on a specified carrier. The tests use only finite levels and vectors in
H. -/
structure StageColumns (c : Constants) (H : Hilbert) where
  plan : Plan c
  data : Cutoffs.FiniteData plan
  place : ∀ a, Unitary (data.regulator.H a) H
  values : Cutoffs.Values H
  stage : ℕ → ℕ → ℕ
  cofinal : ∀ j, ∃ N, ∀ g s, N ≤ g → N ≤ s → j ≤ stage g s
  test : ∀ n (w : Cutoffs.Mixed n) (z : Cutoffs.Sample n), ∃ k, ∀ᶠ y in 𝓝 z,
    ∀ a : Site, k ≤ stage a.g a.s → Cutoffs.InBox a (stage a.g a.s) →
    ∀ d, Even d → data.regulator.series.threshold a.g a.s ≤ d → ∀ s,
      dist (place a (data.visits.values a (d,s) n w y)) (values n w y) ≤ (stage a.g a.s : ℝ)⁻¹

namespace StageColumns
variable (I : StageColumns c H)

def move (U : Unitary H H) : StageColumns c H where
  plan := I.plan
  data := I.data
  place a := (I.place a).trans U
  values n w z := U (I.values n w z)
  stage := I.stage
  cofinal := I.cofinal
  test n w z := by
    obtain ⟨k,hk⟩ := I.test n w z
    refine ⟨k,?_⟩
    filter_upwards [hk] with y hy a ha hb d hd hD s
    exact (U.isometry.dist_eq _ _).trans_le (hy a ha hb d hd hD s)

def attach (C : Continuum c.hbar) (S : StageColumns c C.H)
    (hc : Cutoffs.Calibrated C.D S.values) : StageFit c C where
  plan := S.plan
  data := S.data
  place := S.place
  values := S.values
  stages := ⟨S.stage,S.cofinal,S.test⟩
  calibration := hc

private theorem pointwise (n) (w : Cutoffs.Mixed n) (z : Cutoffs.Sample n) :
    Tendsto (fun i : Setting 1 1 I.plan.series.threshold =>
      I.place (site i) (I.data.visits.values (site i) (i.degree,i.wall) n w z))
      (Setting.removal 1 1 I.plan.series.threshold) (𝓝 (I.values n w z)) := by
  let l := Setting.removal 1 1 I.plan.series.threshold
  have hg : Tendsto (fun i : Setting 1 1 I.plan.series.threshold => I.stage i.g i.s)
      l atTop := by
    refine tendsto_atTop.mpr fun k => Setting.eventually_removal.mpr ?_
    obtain ⟨N,hN⟩ := I.cofinal k
    exact ⟨N,fun i => hN i.g i.s⟩
  obtain ⟨k,hk⟩ := I.test n w z
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hg))
  filter_upwards [hg.eventually (eventually_ge_atTop (max k (max 1 (max 1 1))))] with i hi
  exact hk.self_of_nhds (site i) (max_le_iff.mp hi).1
    ((Cutoffs.settingBox i).mono (max_le_iff.mp hi).2) i.degree i.even i.later i.wall

variable (O : FreeOrbit F) (hu : Total u)
    (hc : ∀ z t, I.values 1 [.heat 0,.disp 0] (Cutoffs.waitSample z t) = F.free t (u z))

include O hu hc

theorem energySteps :
    (∀ z, I.values 1 [.disp 0] (Cutoffs.waitSample z 0) = u z) ∧
    ∀ n w z, Graph F.energy.operator (I.values n w z) (I.values n (.energy :: w) z) := by
  let A := I.data.regulator.array 1 1 actualLevel
  let _ := gridCountable A.grid
  let J := fun i : A.grid.Index => I.place (site i)
  let X := fun i : A.grid.Index => I.data.visits.values (site i) (i.degree,i.wall)
  have hx (i) : Cutoffs.Runs (A.osc i).dyn (X i) :=
    I.data.fixed.runs _ _ i.even i.later _
  have hw (f t) : Tendsto (fun i => J i ((A.osc i).dyn.S.act (.wait t)
      ((A.osc i).dyn.displaced f))) A.grid.tail (𝓝 (F.free t (u f))) := by
    rw [← hc]
    exact (I.pointwise 1 [.heat 0,.disp 0] (Cutoffs.waitSample f t)).congr
      fun i => congrArg (J i) ((hx i).calibrated f t)
  constructor
  · intro z
    refine tendsto_nhds_unique (I.pointwise 1 [.disp 0] (Cutoffs.waitSample z 0))
      ((translateAtZero O (hw z 0)).congr fun i => ?_)
    change _ = J i (X i 1 [.disp 0] (Cutoffs.waitSample z 0))
    rw [(hx i).disp, (hx i).start, show Cutoffs.labelAt (Cutoffs.waitSample z 0) 0 = z from
      by simp [Cutoffs.waitSample,Cutoffs.labelAt]]
    rfl
  intro n w z
  exact Cutoffs.graphOfChar (freeCharacteristics O hu hw)
    (fun i => (hx i).step n .energy w z) (I.pointwise n w z) (I.pointwise n _ z)

theorem firstEnergy (z : Label) :
    Graph F.energy.operator (u z) (I.values 1 [.energy,.disp 0] (Cutoffs.waitSample z 0)) := by
  obtain ⟨he,hs⟩ := I.energySteps O hu hc
  rw [← he z]
  exact hs _ _ _

theorem firstRoot (z : Label) : u z ∈ F.energy.root.domain :=
  Spectral.operatorToRoot O.positive (I.firstEnergy O hu hc z).choose

theorem firstPower (z : Label) (p : ℝ) : u z ∈ (F.energy.power p).domain := by
  obtain ⟨he,hs⟩ := I.energySteps O hu hc
  rw [← he z]
  exact powerFromSteps O.positive (fun w => I.values 1 w (Cutoffs.waitSample z 0))
    (.energy :: ·) (fun w => hs 1 w _) _ p

end StageColumns
end QG.Witness
