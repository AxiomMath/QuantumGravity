import QG.Scalar.Fields.Newton.Cubic.NewtonCellTransport
import QG.Scalar.Scattering.Radial.OccupationRadialPhase

/-! The pulse-cancelled radial map has a common upper-cell phase on
columns outside the active fit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.Boson QG.Recognition QG.Canonical QG.Spectral
open QG.Canonical.RadialDelay QG.Canonical.UpperClock

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields QG.Scalar.Scattering
open private upperMass_pos from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph
open private newtonCellEnergy_hasSum_on_cell from QG.Scalar.Fields.Newton.Cubic.NewtonCellEnergy
open private bbSub boundedSub from QG.Spectral.Continuous

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {pack : Packets x}
  {collision : CollisionData} {f : Factors x}

private theorem shell_radial_free_cell (R : RadialProduct.Data pack collision f)
    (v : x.H.E) (hv : R.upper.fit.region.active v = 0) (j : ℕ) :
    fittedCell (x := x) R.upper.fit.flat R.M j v = cellProjection x R.M j v := by
  let I : Set Four := newtonTrialEnergy ⁻¹' cellEvent c R.M j
  have hI : MeasurableSet I := measurable_newtonTrialEnergy (cellEvent_measurable c R.M j)
  have hOutside := DFunLike.congr_fun (R.upper.fit.outside I hI) v
  change R.upper.fit.flat.P I (v - R.upper.fit.region.active v) =
    x.F.charge.P I (v - R.upper.fit.region.active v) at hOutside
  rw [hv, sub_zero] at hOutside
  change R.upper.fit.flat.P I v = x.F.energy.P (cellEvent c R.M j) v
  rw [hOutside, x.F.totalEnergy _ (cellEvent_measurable c R.M j)]
  apply wave_extensionality x.F
  intro n
  filter_upwards [x.F.particles I hI n v, x.F.particles (Prod.fst ⁻¹' cellEvent c R.M j)
    (measurable_fst (cellEvent_measurable c R.M j)) n v] with k h₁ h₂
  have hCone : newtonTrialEnergy (freeTotal c.hbar k) = (freeTotal c.hbar k).1 :=
    max_eq_left (freeTotal_mem_cone c.quantum.le k)
  rw [h₁, h₂]
  simp only [I, mem_preimage, hCone]

private theorem shell_radial_phase_norm {M : UpperMesh} {r K : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (m : ℕ)
    (hWidth : ∀ e ≥ (0 : ℝ), (1 + e)^m * ‖(e : ℂ) - newtonCellEnergy c M e‖ ≤ K)
    (t : ℝ) {v : x.H.E} (hv : x.F.energy.P (Ici r) v = v) :
    ‖x.F.free t v - x.F.energy.bounded (fun e => forward c.hbar t (newtonCellEnergy c M e).re) v‖
      ≤ (|t| / c.hbar * (K / r^m)) * ‖v‖ := by
  let E := x.F.energy
  let phase := forward c.hbar t
  let ψ (e : ℝ) := phase (newtonCellEnergy c M e).re
  have hPhase : IsBoundedBorel phase := forwardBB _ _
  have hψ : IsBoundedBorel ψ :=
    bb_comp (f := phase) hPhase (Complex.continuous_re.measurable.comp (measurable_newtonCellEnergy c M))
  have hLaw : ∀ᵐ e ∂E.law v, e ∈ Ici r := by
    rw [← hv, projLaw E measurableSet_Ici]
    exact ae_restrict_mem measurableSet_Ici
  let A := |t| / c.hbar * (K / r^m)
  have hA : 0 ≤ A := by dsimp only [A]; positivity [c.quantum]
  have hDiff : ∀ᵐ e ∂E.law v, ‖(phase - ψ) e‖ ≤ A * ‖(1 : ℝ → ℂ) e‖ := by
    filter_upwards [hLaw] with e he
    have he₀ : 0 ≤ e := hr.le.trans he
    have hPow : r^m ≤ (1+e)^m := pow_le_pow_left₀ hr.le (he.trans (by linarith)) m
    have hW : ‖(e : ℂ) - newtonCellEnergy c M e‖ ≤ K / r^m := by
      refine (le_div_iff₀ (pow_pos hr m)).mpr ?_
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hPow (norm_nonneg _)).trans (hWidth e he₀)
    simp only [Pi.sub_apply, Pi.one_apply, norm_one, mul_one]
    have hScalar : ‖phase e - ψ e‖ ≤ (|t| / c.hbar) * ‖(e : ℂ) - newtonCellEnergy c M e‖ := by
      change ‖forward c.hbar t e - forward c.hbar t (newtonCellEnergy c M e).re‖ ≤ _
      rw [forwardWave]
      calc
        _ ≤ |(-t / c.hbar)| * |e - (newtonCellEnergy c M e).re| := wave_sub_bound _ _ _
        _ = (|t| / c.hbar) * |((e : ℂ) - newtonCellEnergy c M e).re| := by
          rw [abs_div, abs_neg, abs_of_pos c.quantum, Complex.sub_re, Complex.ofReal_re]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity [c.quantum])
    exact hScalar.trans (mul_le_mul_of_nonneg_left hW (by positivity [c.quantum]))
  obtain ⟨u, hu, huN⟩ := graphOfDomination ((bbSub hPhase hψ).1) bbOne.1 (graphOne E v) hA hDiff
  have hEq := graphUnique (graphBounded E (bbSub hPhase hψ) v) hu
  rw [boundedSub E hPhase hψ] at hEq
  change ‖E.bounded phase v - E.bounded ψ v‖ ≤ _
  rw [hEq]
  exact huN

/-- The installed pulse-cancelled radial map transfers every high input
outside the active fit to at least half its energy floor. On both vectors
use the same constant phase on each actual upper cell. -/
theorem shifted_shell_radial_cell_comparison (R : RadialProduct.Data pack collision f)
    (m : ℕ) : ∃ K ≥ (0 : ℝ), ∀ {r : ℝ}, 0 < r → c.mass*R.M.B ≤ 2*r →
      ∀ (v : x.H.E), x.F.energy.P (Ici (2*r)) v = v → R.upper.fit.region.active v = 0 →
      ∀ t : ℝ, let U := R.pulse.apply.symm.trans f.radial
        ‖x.F.free t (U v) - U (x.F.free t v)‖ ≤
          (2 * (|t| / c.hbar * (K / r^m))) * ‖v‖ := by
  obtain ⟨K, hK, hWidth⟩ := newtonCellEnergy_width c R.M m
  refine ⟨K, hK, ?_⟩
  intro r hr hAbove v hv hActive t U
  let E := x.F.energy
  change E.P (Ici (2*r)) v = v at hv
  let I := cellEvent c R.M
  let P := cellProjection x R.M
  have hInter (j : ℕ) : U (P j v) = P j (U v) := by
    have h := newton_radial_fitted_cell R j v
    dsimp only at h
    rw [shell_radial_free_cell R v hActive j] at h
    exact h
  have hIn : E.P (Ici (c.mass * R.M.B)) v = v := by
    have h := E.inter (Ici (c.mass * R.M.B)) (Ici (2*r)) measurableSet_Ici measurableSet_Ici
    have hSub : Ici (2*r) ⊆ Ici (c.mass * R.M.B) := fun _ he => hAbove.trans he
    rw [inter_eq_right.mpr hSub] at h
    have hh := (DFunLike.congr_fun h v).symm
    change E.P (Ici (c.mass * R.M.B)) (E.P (Ici (2*r)) v) = E.P (Ici (2*r)) v at hh
    rwa [hv] at hh
  have hSum : HasSum (fun j => P j v) v := by
    have h := E.add I (cellEvent_measurable c R.M) (cellEvent_pairwiseDisjoint c R.M) v
    rwa [show ⋃ j, I j = Ici (c.mass*R.M.B) from iUnion_cellEvent c R.M, hIn] at h
  have hUSum : HasSum (fun j => P j (U v)) (U v) :=
    (hSum.mapL (unitaryOp U)).congr_fun fun j => (hInter j).symm
  have hHighCell (j : ℕ) : E.P (Ici r) (P j (U v)) = P j (U v) := by
    by_cases hj : r ≤ c.mass * R.M.edge j
    · have hSub : I j ⊆ Ici r := by
        rw [show I j = _ from cellEvent_eq_Ico c R.M j]
        exact fun _ he => hj.trans he.1
      have h := E.inter (Ici r) (I j) measurableSet_Ici (cellEvent_measurable _ _ _)
      rw [inter_eq_right.mpr hSub] at h
      exact (DFunLike.congr_fun h (U v)).symm
    · have hUpper : c.mass * R.M.edge (j+1) < 2*r := calc
        _ ≤ c.mass * (2 * R.M.edge j) := mul_le_mul_of_nonneg_left (R.M.ratios j) (upperMass_pos c).le
        _ = 2 * (c.mass * R.M.edge j) := by ring
        _ < 2*r := mul_lt_mul_of_pos_left (lt_of_not_ge hj) (by norm_num)
      have hEmpty : I j ∩ Ici (2*r) = ∅ := by
        rw [show I j = _ from cellEvent_eq_Ico c R.M j]
        exact eq_empty_iff_forall_notMem.mpr fun e he => (he.1.2.trans hUpper).not_ge he.2
      have h := E.inter (I j) (Ici (2*r)) (cellEvent_measurable _ _ _) measurableSet_Ici
      rw [hEmpty] at h
      have hZero : P j v = 0 := by
        have hh := DFunLike.congr_fun h v
        change E.P ∅ v = P j (E.P (Ici (2*r)) v) at hh
        rw [hv, (lawZero E MeasurableSet.empty v).mp measure_empty] at hh
        exact hh.symm
      rw [← hInter j, hZero, map_zero, map_zero]
  have hUhigh : E.P (Ici r) (U v) = U v :=
    ((hUSum.mapL (E.P (Ici r))).congr_fun fun j => (hHighCell j).symm).unique hUSum
  have hvHigh : E.P (Ici r) v = v := by
    have h := E.inter (Ici r) (Ici (2*r)) measurableSet_Ici measurableSet_Ici
    rw [inter_eq_right.mpr (show Ici (2*r) ⊆ Ici r from fun _ he => (by linarith : r ≤ 2*r).trans he)] at h
    have hh := (DFunLike.congr_fun h v).symm
    change E.P (Ici r) (E.P (Ici (2*r)) v) = E.P (Ici (2*r)) v at hh
    rwa [hv] at hh
  let C := newtonCellEnergy c R.M
  let ψ (e : ℝ) := forward c.hbar t (C e).re
  have hψ : IsBoundedBorel ψ := bb_comp (f := forward c.hbar t) (forwardBB c.hbar t)
    (Complex.continuous_re.measurable.comp (measurable_newtonCellEnergy c R.M))
  let a (j : ℕ) := forward c.hbar t (c.mass * R.M.edge j)
  have hStep (w : x.H.E) (j : ℕ) : E.bounded ψ (P j w) = a j • P j w := by
    have he : ∀ᵐ e ∂E.law (P j w), e ∈ I j := by
      change ∀ᵐ e ∂E.law (E.P (I j) w), e ∈ I j
      rw [projLaw E (cellEvent_measurable c R.M j)]
      exact ae_restrict_mem (cellEvent_measurable c R.M j)
    apply graphUnique (graphBounded E hψ (P j w))
    apply (graphCongr E measurable_const hψ.1 ?_).mp (graphConst E (P j w) (a j))
    filter_upwards [he] with e he
    change a j = forward c.hbar t (C e).re
    rw [show C e = ((c.mass * R.M.edge j : ℝ) : ℂ) from
      (newtonCellEnergy_hasSum_on_cell c R.M he).tsum_eq, Complex.ofReal_re]
  have hCommon : U (E.bounded ψ v) = E.bounded ψ (U v) := by
    have h₁ := (hSum.mapL (E.bounded ψ)).mapL (unitaryOp U)
    have h₂ := hUSum.mapL (E.bounded ψ)
    apply (h₁.congr_fun ?_).unique h₂
    intro j
    change E.bounded ψ (P j (U v)) = U (E.bounded ψ (P j v))
    rw [hStep, hStep, map_smul, hInter]
  have h₁ := shell_radial_phase_norm hr hK m hWidth t hUhigh
  have h₂ := shell_radial_phase_norm hr hK m hWidth t hvHigh
  calc
    _ ≤ ‖x.F.free t (U v) - E.bounded ψ (U v)‖ +
        ‖E.bounded ψ (U v) - U (x.F.free t v)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      let A := |t| / c.hbar * (K / r^m)
      have h₁' : ‖x.F.free t (U v) - E.bounded ψ (U v)‖ ≤ A * ‖v‖ := by
        simpa only [U.norm_map] using h₁
      have h₂' : ‖E.bounded ψ (U v) - U (x.F.free t v)‖ ≤ A * ‖v‖ := by
        rw [← hCommon, ← map_sub, U.norm_map, norm_sub_rev (E.bounded ψ v)]
        exact h₂
      calc
        _ ≤ A * ‖v‖ + A * ‖v‖ := add_le_add h₁' h₂'
        _ = _ := by dsimp only [A]; ring

end QG.Scalar.Dynamics.Radiation
