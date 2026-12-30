import QG.Scalar.Scattering.Radial.OccupationLogMassInverse
import QG.Scalar.Scattering.Reserves.ReserveRestPositive
import QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private reserve_restShape_continuousAt from QG.Scalar.Scattering.Reserves.ReserveRestPositive
open private fastFive_mem_of_smooth_ne_zero from QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport

theorem late_hard_rest_chart {c : Constants} (ϑ : Cutoff) {m : ℕ}
    {P : Set (Shell (2+m))} {F : Set (Sector (2+m))}
    (hP : IsCompact P) (hp : ∀ p ∈ P, massShell p) (hF : SmoothPackets c F P) :
    ∃ S : Set (OccupationLogMassSpace m), IsCompact S ∧
      (∀ z ∈ S, ∀ l, z.1.2 l ≠ 0) ∧
      ∀ u ∈ F, ∀ z : OccupationLogMassSpace m, total z.1.2 = (1,0) → z ∉ S →
        ∀ i, restWave ϑ z.1.1 z.1.2 u z.2 i = 0 := by
  let S := occupationLogMassCoordinates ϑ '' P
  have hcoords : ContinuousOn (occupationLogMassCoordinates ϑ (n := m)) P := by
    have hTotal : Continuous (total (n := 2+m)) := by unfold total nullVec; fun_prop
    have hMass : Continuous invariantMass := by unfold invariantMass minkowski; fun_prop
    intro p hmem
    have hShell := hp p hmem
    have hLog : ContinuousAt (fun q : Shell (2+m) => logCoordinate ϑ (total q)) p := by
      unfold logCoordinate
      exact (hMass.comp hTotal).div_const _ |>.continuousAt.log
        (div_ne_zero hShell.2.ne' ϑ.massUnit_pos.ne')
    exact ((hTotal.snd.continuousAt.prodMk (reserve_restShape_continuousAt hShell)).prodMk
      hLog).continuousWithinAt
  refine ⟨S, hP.image_of_continuousOn hcoords, ?_, ?_⟩
  · rintro z ⟨p, hmem, rfl⟩ l
    exact restShape_leg_ne_zero (hp p hmem) l
  · intro u hu z hz hout i
    have hOutside : occupationLogMassShell ϑ z ∉ P := by
      intro hmem
      exact hout ⟨occupationLogMassShell ϑ z, hmem, occupationLogMassCoordinates_shell ϑ z hz⟩
    have hZero : u (occupationLogMassShell ϑ z) = 0 := by
      funext j
      change u (occupationLogMassShell ϑ z) j = 0
      by_contra hne
      exact hOutside (fastFive_mem_of_smooth_ne_zero hP.isClosed hF hu hne)
    unfold restWave
    change _ * transport _ _ (u (occupationLogMassShell ϑ z)) i = 0
    simp [hZero, transport]

end QG.Scalar.Scattering
