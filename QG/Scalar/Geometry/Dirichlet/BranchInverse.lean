import QG.Scalar.Geometry.Dirichlet.PerturbNearby
import QG.Scalar.Geometry.Dirichlet.AuxInput
import QG.Scalar.Geometry.Dirichlet.StrongBounds

/-! The canonical stationary-class topology suffices for one inverse
constant over a positive radius of smooth energy data. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Geometry
open ScalarModel Canonical Canonical.BH.RegularFlow Canonical.SmallBranch

variable {c : Constants} {R r : ℝ} {lift : Amp → Aux}

theorem auxCoordinates_zero : auxCoordinates 0 = 0 := by
  have h := Dirichlet.strongCoordinates_test 0
  rw [map_zero, map_zero] at h
  exact h.symm

def restrictClass (B : StationaryClass c R lift) (hr : r ≤ R) : StationaryClass c r lift where
  auxRadius := B.auxRadius
  positive := B.positive
  chosen y hy := B.chosen y ⟨hy.1, hy.2.trans_le hr⟩
  unique y hy := B.unique y ⟨hy.1, hy.2.trans_le hr⟩
  continuous := by
    obtain ⟨L,hL,he⟩ := B.continuous
    refine ⟨L,hL.mono (Set.image_mono ?_), fun y hy => he y ⟨hy.1, hy.2.trans_le hr⟩⟩
    rintro y ⟨hy,hs⟩
    exact ⟨⟨hy.1, hy.2.trans_le hr⟩,hs⟩

theorem stationaryClass_small (B : StationaryClass c R lift) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, r ≤ R ∧ ∀ y, inBall r y → SmoothEnergy y →
      xNorm 2 y + auxNorm (lift y) < ε := by
  obtain ⟨L,hL,he⟩ := B.continuous
  let S := coordinates 2 '' {y | inBall R y ∧ SmoothEnergy y}
  have h0 : inBall R 0 := ⟨x_zero _, by rwa [xNorm_zero]⟩
  have hs : SmoothEnergy 0 := x_zero
  have hS : 0 ∈ S := ⟨0, ⟨h0,hs⟩, coordinates_zero _⟩
  have hz := he 0 h0 hs
  rw [coordinates_zero, stationaryClass_zero B h0 .rfl hs, auxCoordinates_zero] at hz
  let N := fun p : AuxPhase => ∑ i, ‖p i‖
  have hN : Continuous N := by unfold N; fun_prop
  have ht : Tendsto (N ∘ L) (𝓝[S] 0) (𝓝 0) := by
    have hh := hN.continuousAt.tendsto.comp (hL 0 hS)
    simpa only [hz, show N 0 = 0 by simp [N]] using hh
  obtain ⟨d,hd,hb⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (ht.eventually_lt_const (half_pos hε)))
  refine ⟨min R (min d (ε/2)), lt_min hR (lt_min hd (half_pos hε)), min_le_left _ _, ?_⟩
  intro y hy hyS
  obtain ⟨hr,hm⟩ := lt_min_iff.mp hy.2
  obtain ⟨hyD,hyE⟩ := lt_min_iff.mp hm
  have hyR : inBall R y := ⟨hy.1,hr⟩
  have hdist : dist (coordinates 2 y) 0 < d := by
    rw [dist_zero_right]
    exact (coordinates_norm_le_xNorm hy.1).trans_lt hyD
  have hmem : coordinates 2 y ∈ S := ⟨y,⟨hyR,hyS⟩,rfl⟩
  have haux : N (L (coordinates 2 y)) < ε/2 := hb hdist hmem
  rw [he y hyR hyS] at haux
  exact (add_lt_add hyE haux).trans_eq (add_halves _)

theorem stationaryClass_inverseBound (B : StationaryClass c R lift) (hR : 0 < R)
    (hs : ∀ y, inBall R y → SmoothEnergy y → Energy.Stationary c y 0 (lift y)) :
    ∃ r > 0, r ≤ R ∧ ∃ C > 0, ∀ y, inBall r y → SmoothEnergy y →
      InverseBound (Energy.action c y 0) (lift y) C := by
  obtain ⟨ε,hε,C,hC,hu⟩ := canonicalInverseBound_near_vacuum c
  obtain ⟨r,hr,hrR,hb⟩ := stationaryClass_small B hR hε
  refine ⟨r,hr,hrR,C,hC,fun y hy hsy => ?_⟩
  have hyR : inBall R y := ⟨hy.1,hy.2.trans_le hrR⟩
  exact hu y _ _ hsy (hs y hyR hsy) (B.chosen y hyR hsy) (hb y hy hsy).le

end QG.Scalar.Geometry
