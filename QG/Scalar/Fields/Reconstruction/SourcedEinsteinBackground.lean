import QG.Scalar.Fields.Reconstruction.SourcedRank
import QG.Scalar.Geometry.Spacetime.CanonicalFiniteDependence

/-! The sourced working radius is chosen before the common signed Einstein background. -/

noncomputable section
open Set Filter
open QG.ScalarModel QG.Canonical QG.Canonical.CommonDevelopment
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry

namespace QG.Scalar.Fields
namespace EinsteinFlow

open private buffer_mono wait_derivative_mono
  from QG.Scalar.Geometry.Flow.CanonicalEinsteinEvolution

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1400000

/-- Select the entrance and comparison time on the actual signed Einstein flow.
The same background supports the stationary source paths, two-sided history
tangent and finite dependence. The external caps can be fixed by the other
tests before the common background is installed. -/
theorem sourcedBackground {c : Constants} (F : QG.Scalar.Geometry.EinsteinFlow c)
    (x : Realized c) (hchart : x.Q.cutoff.chart = QG.Geometry.einsteinChart c)
    {cap horizon : ℝ} (hcap : 0 < cap) (hhorizon : 0 < horizon) :
    ∃ e : Canonical.Background x, e.flow = F.flow ∧ e.lift = F.base.lift ∧
      e.grad = F.gradient.grad ∧ e.radius = F.radius ∧ e.small ≤ cap ∧ e.time ≤ horizon ∧
      (∃ S : History → Tangent, Linearizes e S ∧
        ∀ D, GoodFamily e D → ∃ B ≥ 1, ∀ h ∈ D, TangentBound B (S h)) ∧
      FiniteDependence e ∧
      ∃ P : PhysicalSourcedLift F.base e.stationaryBranch.auxRadius,
        e.bound * e.small < P.radius / 2 := by
  obtain ⟨P⟩ := physicalSourcedLift F.base F.stationaryBranch.positive
  obtain ⟨g, hg, _, hReconstruct, hEinstein⟩ := F.geometric_evolution
  obtain ⟨b, hb, hbF, τB, hτB, hτBF, hBuffer⟩ :=
    F.tangent_buffer_of_reconstructs_below hg hReconstruct
  obtain ⟨d, hd, _, τD, hτD, _, K, hK, hDerivative⟩ := F.wait_derivative
  obtain ⟨dI, hdI, _, hInitial⟩ := F.comparisonWait_harmonicInitialPatches
  obtain ⟨dO, hdO, _, hOverlap⟩ := F.comparisonWait_forwardConsistency
  obtain ⟨dB, hdB, _, hBoundary⟩ :=
    F.comparisonWait_boundaryPatches_of_compatible_restart (compatibleRestartAtSection c)
  have hGrowth : 0 < F.growth := zero_lt_one.trans_le (F.bound_ge_one.trans F.sizes.2.2.1)
  let sourceCap := P.radius / (4 * F.growth)
  have hSourceCap : 0 < sourceCap := div_pos P.positive (by positivity)
  let entrance := min (min b d) (min (min dI dO) (min dB (min g (min cap sourceCap))))
  let time := min (min τB τD) horizon
  have hEntrance : 0 < entrance :=
    lt_min (lt_min hb hd) (lt_min (lt_min hdI hdO) (lt_min hdB (lt_min hg (lt_min hcap hSourceCap))))
  have hTime : 0 < time := lt_min (lt_min hτB hτD) hhorizon
  have hEntranceB : entrance ≤ b := by simp [entrance, min_le_iff]
  have hEntranceD : entrance ≤ d := by simp [entrance, min_le_iff]
  have hEntranceI : entrance ≤ dI := by simp [entrance, min_le_iff]
  have hEntranceO : entrance ≤ dO := by simp [entrance, min_le_iff]
  have hEntranceBoundary : entrance ≤ dB := by simp [entrance, min_le_iff]
  have hEntranceG : entrance ≤ g := by simp [entrance, min_le_iff]
  have hEntranceCap : entrance ≤ cap := by simp [entrance, min_le_iff]
  have hEntranceSource : entrance ≤ sourceCap := by simp [entrance, min_le_iff]
  have hTimeB : time ≤ τB := by simp [time, min_le_iff]
  have hTimeD : time ≤ τD := by simp [time, min_le_iff]
  have hTimeF : time ≤ F.time := hTimeB.trans hτBF
  have hEntranceF : entrance ≤ F.size := hEntranceB.trans hbF
  have hRad : F.growth * entrance < F.radius :=
    (mul_le_mul_of_nonneg_left hEntranceF hGrowth.le).trans_lt F.sizes.2.2.2
  let e₀ := F.toHamiltonianBranch.evolution ⟨hEntrance,hTime,F.sizes.2.2.1,hRad⟩
    (buffer_mono F hBuffer hEntranceB hTimeB) fun y δ hy hsize hδ t ht => by
      have htF := ht.trans (div_le_div_of_nonneg_right hTimeF hδ.1.le)
      exact ⟨((F.dynamics hy hsize ⟨hδ.1,hδ.2.trans hEntranceF⟩).2.2 t htF).1,
        hEinstein y δ hy hsize ⟨hδ.1,hδ.2.trans hEntranceG⟩ t
          (abs_lt.mp (htF.trans_lt (F.public_time hδ.1)))⟩
  obtain ⟨S,hS,hBound⟩ := canonical_linearizes_of_waitDerivative e₀
    (wait_derivative_mono F hDerivative hEntranceD hTimeD) hK
  have hSource : F.growth * entrance < P.radius / 2 := by
    have hc : entrance ≤ P.radius / (4 * F.growth) := hEntranceSource
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hGrowth)).mp hc
    nlinarith [P.positive]
  have transport (C : Chart c) (eq : C = QG.Geometry.einsteinChart c) :
      ∃ e : Canonical.Evolution C,
        e.flow = F.flow ∧ e.lift = F.base.lift ∧ e.grad = F.gradient.grad ∧
        e.radius = F.radius ∧ e.small = entrance ∧ e.time = time ∧
        (∃ S : History → Tangent, Linearizes e S ∧
          ∀ D, GoodFamily e D → ∃ B ≥ 1, ∀ h ∈ D, TangentBound B (S h)) ∧
        ∃ P : PhysicalSourcedLift F.base e.stationaryBranch.auxRadius,
          e.bound * e.small < P.radius / 2 := by
    subst C
    exact ⟨e₀,rfl,rfl,rfl,rfl,rfl,rfl,⟨S,hS,QG.Scalar.Geometry.EinsteinFlow.goodFamily_tangent_bound hK hBound⟩,P,hSource⟩
  obtain ⟨e,hFlow,hLift,hGrad,hRadius,hSmall,hDate,hTangent,hLiftSource⟩ :=
    transport _ hchart
  have heTime : e.time ≤ F.time := hDate.le.trans hTimeF
  refine ⟨e,hFlow,hLift,hGrad,hRadius,hSmall.le.trans hEntranceCap,hDate.le.trans (min_le_right _ _),
    hTangent,finiteDependence_of_localGeometry e ?_,hLiftSource⟩
  intro y δ hy hySize hδ z ε hz hzSize hε t ht s hs _ _
  have hδe : δ ≤ entrance := hδ.2.trans_eq hSmall
  have hεe : ε ≤ entrance := hε.2.trans_eq hSmall
  refine ⟨fun O O' hO hO' σ hm => ?_,fun O O' hO hO' σ _ => ?_,fun O O' _ _ σ _ G hFull => ?_⟩
  · exact hInitial e hFlow hLift heTime hy hz hySize hzSize hδ hε
      (hδe.trans hEntranceI) (hεe.trans hEntranceI) ht hs hO hO' σ hm
  · exact hOverlap e hFlow hLift heTime hy hz hySize hzSize hδ hε
      (hδe.trans hEntranceO) ht hs hO hO' σ
  · exact hBoundary e hFlow hLift heTime hy hz hySize hzSize hδ hε
      (hδe.trans hEntranceBoundary) (hεe.trans hEntranceBoundary) ht hs G hFull

end EinsteinFlow
end QG.Scalar.Fields
