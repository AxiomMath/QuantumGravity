import QG.Scalar.Measurements.Stations.Rays.StationJoinedPlateau
import QG.Scalar.Measurements.Stations.Rays.StationJoinedWeak
import QG.Scalar.Measurements.Stations.Rays.StationCutWeak
import QG.Scalar.Measurements.Stations.Rays.StationCutConstantRim

/-! Compact joined tests have zero plateaux at the rim, and a zero exterior
restriction gives a zero weighted collar cut. -/

noncomputable section

open Set QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private interiorSupportEndpoints from QG.Scalar.Measurements.Stations.Rays.StationCutConstantRim

set_option autoImplicit false

private theorem collarZero_regular (b : ℝ) : StationCutRegular b 0 0 :=
  ⟨fun _ _ => contDiffAt_const, rfl, continuousOn_const⟩

private theorem collarMode_zero {b : ℝ} (hb : 0 < b) (n : ℕ) :
    stationCutMode b n 0 0 = 0 := by
  have h := collarZero_regular b
  simpa only [sub_self] using stationCutMode_sub hb n h h h
    (fun _ _ => by simp only [Pi.zero_apply, sub_self, and_self])

private theorem collarPlateau_zero {b : ℝ} (hb : 0 < b) (n : ℕ) :
    StationCutPlateau b n 0 :=
  ⟨0, 0, contDiff_zero_fun, contDiff_zero_fun,
    ⟨1, one_pos, fun _ _ => ⟨rfl, rfl⟩⟩,
    ⟨1, one_pos, fun _ _ => ⟨(map_zero (stationCutRim b)).symm, rfl⟩⟩,
    collarMode_zero hb n⟩

private theorem collarTest_plateau {b : ℝ} (hb : 0 < b) (n : ℕ) {X : StationCutMode b}
    (h : StationCutTest b n X) : StationCutPlateau b n X := by
  have hRim := (h.valid hb n).2
  obtain ⟨f, p, hf, hp, _, _, hFSupport, hPSupport, hX⟩ := h
  obtain ⟨δ, hδ, _, hLow, hHigh⟩ := interiorSupportEndpoints hb
    ((isClosed_tsupport f).union (isClosed_tsupport p)) (union_subset hFSupport hPSupport)
  have hOff (x : ℝ) (hx : x ∉ tsupport f ∪ tsupport p) : f x = 0 ∧ p x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inl h)),
      image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inr h))⟩
  refine ⟨f, p, hf, hp, ⟨δ, hδ, fun x hx => hOff x (hLow x hx)⟩, ⟨δ, hδ, ?_⟩, hX⟩
  intro x hx
  simpa only [hRim] using hOff x (hHigh x hx)

private theorem collarInsideTest_plateau {b : ℝ} {hb : 0 < b} {a : Bool}
    {S : Finset ModeIndex} {P : Finset StationPolarIndex}
    {z : StationCutInside hb a S P} (hz : StationInsideTest z) (i : StationCutSlot S P) :
    StationCutPlateau b (order a (stationCutIndex i)) (z.val i) := by
  obtain ⟨j, hTest, hOff⟩ := hz
  by_cases hi : i = j
  · subst i
    exact collarTest_plateau hb _ hTest
  · rw [hOff i hi]
    exact collarPlateau_zero hb _

theorem StationJoinedTest.plateau {b : ℝ} {hb : 0 < b} {a : Bool}
    {S : Finset ModeIndex} {P : Finset StationPolarIndex}
    {z : StationCutJoined hb a S P} (hz : StationJoinedTest z) : StationJoinedPlateau z := by
  intro i
  rcases hz with ⟨hTest, hZero⟩ | ⟨hZero, hTest⟩
  · refine ⟨collarInsideTest_plateau hTest i, ?_⟩
    rw [hZero]
    change StationCutPlateau 1 _ ((0 : StationCutList 1 S P) i)
    rw [PiLp.zero_apply]
    exact collarPlateau_zero one_pos _
  · refine ⟨?_, collarInsideTest_plateau hTest i⟩
    rw [hZero]
    change StationCutPlateau b _ ((0 : StationCutList b S P) i)
    rw [PiLp.zero_apply]
    exact collarPlateau_zero hb _

theorem stationCollarZero {b d : ℝ}
    {w u v : ℝ → ℝ} {m : ℕ}
    (h : StationCutRegular 1 (fun y => w y * u (b+d*(1-y)))
      (fun y => d * w y * v (b+d*(1-y))))
    (he : ∀ y ∈ Ioo (0:ℝ) 1, u (b+d*(1-y)) = 0 ∧
        v (b+d*(1-y)) = 0) :
    stationCutMode 1 m (fun y => w y * u (b+d*(1-y)))
      (fun y => d * w y * v (b+d*(1-y))) = 0 := by
  refine (stationCutMode_congr one_pos m h (collarZero_regular 1) ?_).trans (collarMode_zero one_pos m)
  intro y hy
  obtain ⟨hu, hv⟩ := he y hy
  simp only [hu, hv, mul_zero, Pi.zero_apply, and_self]

end QG.Scalar.Measurements.Stations
