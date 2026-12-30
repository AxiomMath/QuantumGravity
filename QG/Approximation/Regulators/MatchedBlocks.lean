import QG.Approximation.Regulators.Ceilings
import QG.Approximation.Regulators.CountPlacement
import QG.Cutoffs.InfiniteFloor
import QG.Witness.Einstein

/-! Finite comparisons and realization use the same regulator, including all eligible
levels. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Cutoffs

variable {c : Constants} {C : Continuum c.hbar} {P : WeightedAxes}
    {Z : Cutoffs.Values C.H} {F : TestLists} {m : ℕ → ℕ} {L : Bands} {t : Counts → Demand}

namespace TestedSeries

variable (b : TestedSeries c P L t m)

def chosen : Witness.ChosenBlocks c :=
  ⟨P,b.series,b.degrees,(L.permanent c).ref,b.built.padded,b.walls,b.built.prices,b.blocks⟩

theorem paddedData : PaddedData b.plan b.degrees (L.permanent c).ref :=
  ⟨b.built.padded,b.walls,b.built.prices⟩

end TestedSeries

namespace Selected

variable (S : Selected c P Z F) (b : TestedSeries c P S.bands S.request m)

theorem matchesBlocks : b.chosen.Matches C Z :=
  ⟨S.placement b,⟨S.stages b⟩⟩

theorem bottoms (bg bs : ℕ) :
    Tendsto (fun i : LevelSetting bg bs b.series.threshold =>
      (b.data.regulator.law (site i.setting) i.level).bottom)
      (levelGrid bg bs b.series.threshold).tail (𝓝 0) :=
  b.paddedData.bottomCounts bg bs (S.ceilings bg bs b.series.threshold)

theorem allLevels (hz : Cutoffs.Runs C.D Z) (bg bs : ℕ) :
    AllLevels b.data.regulator C (S.placement b) bg bs :=
  allLevelsOfFit (S.fit b hz) bg bs

end Selected

theorem Prepares.matched (hp : Interpolates P c) (h : Prepares c P Z F) (m : ℕ → ℕ) :
    ∃ (S : Selected c P Z F) (b : TestedSeries c P S.bands S.request m),
      b.chosen.Matches C Z := by
  obtain ⟨S,b,_⟩ := h.realize (C := C) hp m
  exact ⟨S,b,S.matchesBlocks b⟩

end QG.Approximation
