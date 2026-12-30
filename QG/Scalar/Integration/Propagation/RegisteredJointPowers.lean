import QG.Scalar.Integration.Placement.RegisteredCountOccupied
import QG.Scalar.Integration.Emission.RegisteredCountOpening
import QG.Scalar.Integration.Placement.RegisteredLateGrowth

/-! Full joint power graphs for the late final, stopped and relative
words. The clock count may have any fixed polynomial exponent.
The other counts use the original row and travelling cutoffs. -/

noncomputable section

open ContinuousLinearMap Set
namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Witness Boson
open RegisteredEmission (PhysicalTuples AllDepths countCost)
open ExcessCount (rowSlope)
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N l : ℕ} {C τ T R : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration N C τ}
    {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O)
    (H : L.Bounds) (P : PrincipalFactors c)

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
local notation "F" => L.family H P
local notation "J₀" => (completedSectors.jointEnergy c.hbar 1)

/-- The same original joint count cut is fixed by all four late
maps, before either spectral registration. -/
def FixesExcess (G : FactorFamily (elementaryBoundary c)) (m : ℕ) : Prop :=
  ∃ K ≥ (0 : ℝ), ∀ v, ExcessCount X m K v →
    G.binding.map v = v ∧ G.occupied.map v = v ∧
    G.clockRotation.map v = v ∧ G.emission.map v = v

/-- The row, late-shell and emission prices are taken before choosing
either completion. The opening price C is independent of the row radix. -/
theorem exists_excess_price (C : ℝ) {Q : ℕ → Op completedHilbert}
    (band : QG.Scalar.Binding.MovingShiftGraph.HeadBand X (fun j v => Q j v) r)
    (project : ∀ j, IsStarProjection (Q j)) (ht : 0 ≤ T)
    (hc : ∀ j v, (X).F.number.P (Iic (T * r j ^ l)) (Q j v) = Q j v) :
    let m := max 5 l
    ∃ K ≥ (6 : ℝ), 1 / rowSlope c ^ m ≤ K ∧ countCost C / (c.mass / 10) ^ m ≤ K ∧
      ∀ v, ExcessCount X m K v → ∀ j, Q j v = 0 := by
  intro m
  let a := c.mass * band.lower
  let kb := 1 / rowSlope c ^ m
  let kq := T / a ^ m
  let ke := countCost C / (c.mass / 10) ^ m
  let K := max (max 6 kb) (max kq ke)
  have h6 : 6 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hb : kb ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hq : kq ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have he : ke ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, h6, hb, he, ?_⟩
  intro v hv j
  apply apply_eq_zero_of_inner (x := X) (project j).isSelfAdjoint
  exact fun w => hv.band (mul_pos mass_pos band.lower_pos) ht hq (le_max_right 5 l)
    (band.fixes j w) (hc j w)

private theorem count_budget (ht : 0 ≤ T)
    (hc : ∀ j v, (X).F.number.P (Iic (T * r j ^ l)) (O.Q j v) = O.Q j v)
    (tuples : PhysicalTuples X C N L.generators.generators) (h : AllDepths C R N) :
    FixesExcess F (max 5 l) := by
  obtain ⟨K, h6, hb, he, hz⟩ := exists_excess_price C O.band O.project ht hc
  have hm : 5 ≤ max 5 l := le_max_left _ _
  refine ⟨K, (by norm_num : (0 : ℝ) ≤ 6).trans h6, ?_⟩
  intro v hv
  have hQ := hz v hv
  obtain ⟨_, _, binding, occupied, emission, rotation⟩ := L.family_maps H P
  rw [binding, occupied, rotation, emission]
  exact ⟨hv.binding D hm hb h6, hv.occupied O hm hb h6 hQ, hv.clock h6 (L.clock P) hQ,
    hv.emission (le_trans (by decide : 4 ≤ 5) hm) h6 he L.generators tuples h⟩

/-- All six estimates use one exponent and the same four completed maps.
The first power is the required input graph and the second the output. -/
theorem RegisteredLateGrowth.joint_of_fixed {G : FactorFamily (elementaryBoundary c)}
    (g : RegisteredLateGrowth G) (fixed : FixesExcess G (max 5 l))
    {q : ℝ} (hq : 0 ≤ q) :
    let m : ℝ := (max 5 l : ℕ)
    let p := (5/3 * m) * q
    PowerOrderOn J₀ (finalLateMap G) univ (m*q) q ∧
    PowerOrderOn J₀ (stoppedLateMap G) univ (m*q) q ∧
    PowerOrderOn J₀ (finalLateMap G).symm univ p q ∧
    PowerOrderOn J₀ (stoppedLateMap G).symm univ p q ∧
    PowerOrderOn J₀ G.relative.map univ p q ∧
    PowerOrderOn J₀ G.relative.map.symm univ p q := by
  obtain ⟨K, hK, hfix⟩ := fixed
  let m := max 5 l
  have hm : 1 ≤ m := (by decide : 1 ≤ 5).trans (le_max_left _ _)
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have h₅ : (1 : ℝ) ≤ 5/3 := by norm_num
  have hE := completedSectors.joint_nonnegative c.quantum zero_le_one
  have f (v : completedHilbert.E) (hv : ExcessCount X m K v) : finalLateMap G v = v := by
    obtain ⟨b, o, r, e⟩ := hfix v hv
    change G.binding.map (G.clockRotation.map.symm (G.occupied.map (G.emission.map v))) = v
    rw [e, o, G.clockRotation.map.symm_apply_eq.mpr r.symm, b]
  have s (v : completedHilbert.E) (hv : ExcessCount X m K v) : stoppedLateMap G v = v := by
    obtain ⟨b, o, _, _⟩ := hfix v hv
    exact (congrArg G.binding.map o).trans b
  have r (v : completedHilbert.E) (hv : ExcessCount X m K v) : G.relative.map v = v := by
    obtain ⟨_, o, r, e⟩ := hfix v hv
    change G.emission.map.symm (G.occupied.map.symm (G.clockRotation.map (G.occupied.map v))) = v
    rw [o, r, G.occupied.map.symm_apply_eq.mpr o.symm, G.emission.map.symm_apply_eq.mpr e.symm]
  have dir {U : Unitary completedHilbert completedHilbert}
      (hU : CutGrowth (X).F.energy (unitaryOp U) 1)
      (hf : ∀ v, ExcessCount X m K v → U v = v) :
      PowerOrderOn J₀ U univ (m*q) q := by
    have hJ := CutGrowth.joint (x := X) hU le_rfl hm hK hf
    rw [one_mul] at hJ
    exact hJ.power hE hm₀ hq
  have inv {U : Unitary completedHilbert completedHilbert}
      (hU : CutGrowth (X).F.energy (unitaryOp U) (5/3))
      (hf : ∀ v, ExcessCount X m K v → U v = v) :
      PowerOrderOn J₀ U univ (5/3 * m * q) q :=
    (CutGrowth.joint (x := X) hU h₅ hm hK hf).power hE (by positivity) hq
  exact ⟨dir g.final f, dir g.stopped s,
    inv g.finalInverse (fun v hv => (finalLateMap G).symm_apply_eq.mpr (f v hv).symm),
    inv g.stoppedInverse (fun v hv => (stoppedLateMap G).symm_apply_eq.mpr (s v hv).symm),
    inv g.relative r, inv g.reverse (fun v hv => G.relative.map.symm_apply_eq.mpr (r v hv).symm)⟩

theorem RegisteredOpeningColumns.jointPowers (g : RegisteredLateGrowth F)
    (ht : 0 ≤ T) (hc : ∀ j v, (X).F.number.P (Iic (T * r j ^ l)) (O.Q j v) = O.Q j v)
    (tuples : PhysicalTuples X C N L.generators.generators) (h : AllDepths C R N)
    {q : ℝ} (hq : 0 ≤ q) :
    let m : ℝ := (max 5 l : ℕ)
    let p := (5/3 * m) * q
    PowerOrderOn J₀ (finalLateMap F) univ (m*q) q ∧
    PowerOrderOn J₀ (stoppedLateMap F) univ (m*q) q ∧
    PowerOrderOn J₀ (finalLateMap F).symm univ p q ∧
    PowerOrderOn J₀ (stoppedLateMap F).symm univ p q ∧
    PowerOrderOn J₀ (F).relative.map univ p q ∧
    PowerOrderOn J₀ (F).relative.map.symm univ p q := by
  exact g.joint_of_fixed (count_budget L H P ht hc tuples h) hq

end QG.Scalar.Integration
