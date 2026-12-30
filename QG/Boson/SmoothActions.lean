import QG.Boson.Laws
import QG.Boson.SmoothFlight
import QG.Boson.JointFlight

/-! The same five actions in the energy and joint energy-number scales.
The free flight always uses the physical energy. -/

noncomputable section
namespace QG.Boson
open ScalarModel Cutoffs

variable {H : Hilbert} {h : ℝ} {A : Spectrum H} {D : Dynamics H h}
    {ι : Type} [TopologicalSpace ι] {x : ι → H.E}

structure SmoothActions (D : Dynamics H h) (A : Spectrum H) : Prop where
  nonnegative : A.nonnegative
  vacuum : ∀ {ι : Type} [TopologicalSpace ι], SmoothFamily A (fun _ : ι => D.S.vacuum)
  energy : ∀ {ι : Type} [TopologicalSpace ι] {x : ι → H.E}, SmoothFamily A x →
    ∃ y : ι → H.E, SmoothFamily A y ∧ ∀ i, Graph D.energy.operator (x i) (y i)
  heat : ∀ {ι : Type} [TopologicalSpace ι] {x : ι → H.E} {q : ι → Date} {t : ι → ℝ},
    Continuous q → Continuous t → SmoothFamily A x →
      SmoothFamily A (fun i => flight D (q i) (t i) (x i))
  disp : ∀ {ι : Type} [TopologicalSpace ι] {z : ι → Label} {x : ι → H.E},
    Continuous z → SmoothFamily A x →
      SmoothFamily A (fun i => D.S.act (.disp (z i)) (x i))
  field : ∀ {ι : Type} [TopologicalSpace ι] {z : ι → Label} {x : ι → H.E},
    Continuous z → SmoothFamily A x →
      ∃ y : ι → H.E, SmoothFamily A y ∧ ∀ i, Graph (D.field (z i)).operator (x i) (y i)

namespace Sectors
variable (S : Sectors H) {s : ℝ}

theorem smooth_joint_energy (hh : 0 < h) (hs : 0 ≤ s)
    (hx : SmoothFamily (S.jointEnergy h s) x) :
    ∃ y : ι → H.E, SmoothFamily (S.jointEnergy h s) y ∧
      ∀ i, Graph (S.fock h).energy.operator (x i) (y i) := by
  have hp := S.joint_nonnegative hh hs
  obtain ⟨v,hv,h⟩ := hx (0+1)
  have hex (i : ι) := S.energy_jointPower hh hs 0 (h i)
  choose y _ hy _ _ using hex
  have hc : Continuous y := by
    apply continuous_iff_continuousAt.mpr
    intro i
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_iff_dist_tendsto_zero.mp (hv.tendsto i))
    intro j
    obtain ⟨w,z,hw,hz,hn⟩ := S.energy_jointPower hh hs 0 (QG.Spectral.graphSub (h j) (h i))
    rw [Nat.cast_zero, QG.Spectral.powerZero] at hz
    rw [dist_eq_norm, dist_eq_norm, QG.Spectral.graphUnique (QG.Spectral.graphSub (hy j) (hy i)) hw, hz]
    exact hn
  refine ⟨y, smooth_of_bounds hp hc ?_, hy⟩
  intro m
  obtain ⟨r,hr,hrx⟩ := hx (m+1)
  refine ⟨_, hr.norm, fun i => ?_⟩
  obtain ⟨w,z,hw,hz,hn⟩ := S.energy_jointPower hh hs m (hrx i)
  rw [QG.Spectral.graphUnique (hy i) hw]
  exact ⟨z,hz,hn⟩

theorem smooth_joint_flight {q : ι → Date} {t : ι → ℝ} (hq : Continuous q) (ht : Continuous t)
    (hx : SmoothFamily (S.jointEnergy h s) x) :
    SmoothFamily (S.jointEnergy h s) (fun i =>
      (S.fock h).energy.bounded (flightFactor (q i) h (t i)) (x i)) := by
  intro m
  obtain ⟨y,hy,hg⟩ := hx m
  refine ⟨fun i => (S.fock h).energy.bounded (flightFactor (q i) h (t i)) (y i),
    continuous_iff_continuousAt.mpr (fun i => ?_), fun i => S.jointFlight_preserves _ _ (hg i)⟩
  have hb (i : ι) : ‖(S.fock h).energy.bounded (flightFactor (q i) h (t i))‖ ≤ 1 :=
    Recognition.boundedNorm _ (flightBorel _ _ _) zero_le_one (flightBound _ _ _)
  exact Recognition.movingInput hb (fun w =>
    ((S.jointFlight_continuous h w).comp (hq.prodMk ht)).tendsto i) (hy.tendsto i)

end Sectors

namespace Shear
variable {c : Constants} (a : Shear c) (S : Sectors H) (b : WhiteBasis)

theorem actions : SmoothActions (a.continuum S b).D (S.fock c.hbar).energy where
  nonnegative := (S.energyScale c.quantum).nonnegative
  vacuum := (S.energyScale c.quantum).vacuum
  energy hx := hx.energy (S.energyScale c.quantum).nonnegative
  heat hq ht hx := hx.flight (D := (a.continuum S b).D) hq ht
  disp hz hx := a.smooth_W b (S.energyScale c.quantum) hz hx
  field hz hx := a.smooth_field b (S.energyScale c.quantum) hz hx

theorem jointActions {s : ℝ} (hs : 0 ≤ s) :
    SmoothActions (a.continuum S b).D (S.jointEnergy c.hbar s) where
  nonnegative := S.joint_nonnegative c.quantum hs
  vacuum := (S.jointScale c.quantum hs).vacuum
  energy := S.smooth_joint_energy c.quantum hs
  heat := S.smooth_joint_flight
  disp hz hx := a.smooth_W b (S.jointScale c.quantum hs) hz hx
  field hz hx := a.smooth_field b (S.jointScale c.quantum hs) hz hx

end Shear

theorem actions (c : Constants) : SmoothActions (continuum c).D (fock c.hbar).energy :=
  (lateShear c).actions completedSectors whiteBasis

theorem jointActions (c : Constants) {s : ℝ} (hs : 0 ≤ s) :
    SmoothActions (continuum c).D (completedSectors.jointEnergy c.hbar s) :=
  (lateShear c).jointActions completedSectors whiteBasis hs

end QG.Boson
