import QG.Scalar.Scattering.Shifts.HardShiftGatedFlow
import QG.Scalar.Scattering.Delay.DelayFockTransfer
import QG.Scalar.Scattering.Delay.DelayPulseAssembly

/-! Both sides of the all-occupation shift lie in the physical joint
energy and occupation gate. -/

noncomputable section
open Filter MeasureTheory Set NormedSpace ContinuousLinearMap
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.LowerClock

open private gatedShiftBlock hardShiftGatedRaising_series from QG.Scalar.Scattering.Shifts.HardShiftGatedOperator
open private delaySupported_exp from QG.Scalar.Scattering.Delay.DelayPulseAssembly

variable {c : Constants} {x : Realized c} {B : ℝ}

private theorem lowerClock_cut_gate (N : ℕ) (v : x.H.E) :
    cut x B N (gate x B v) = cut x B N v := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [cut_wave x B N n (gate x B v), cut_wave x B N n v, gate_wave x B n v]
    with k h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  by_cases h : n ∈ Finset.Icc 2 N ∧ (freeTotal c.hbar k).1 ∈ energySlice c B n
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left ⟨(Finset.mem_Icc.mp h.1).1,h.2⟩]
  · rw [ite_eq_right h, ite_eq_right h]

theorem lowerClock_cut_free (N : ℕ) (t : ℝ) (v : x.H.E) :
    cut x B N (x.F.free t v) = x.F.free t (cut x B N v) := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [cut_wave x B N n (x.F.free t v), cut_wave x B N n v,
    fock_energy_bounded_wave x.F (forwardBB c.hbar t) n v,
    fock_energy_bounded_wave x.F (forwardBB c.hbar t) n (cut x B N v)] with k h₁ h₂ h₃ h₄
  rw [h₁, Fock.free, h₃, h₄, h₂]
  split_ifs <;> simp

theorem hardShiftGatedRaising_support (hB : 0 < B) (hsmall : B ≤ c.mass/2) :
    let R := hardShiftGatedRaising (x := x) hB hsmall
    gate x B * R = R ∧ R * gate x B = R := by
  intro R
  have hgate : (gate x B).adjoint = gate x B := (gate_isSelfAdjoint x B).adjoint_eq
  constructor
  · ext u : 1
    apply ext_inner_left ℂ
    intro v
    rw [mul_apply_eq_comp, ← (gate x B).adjoint_inner_left, hgate]
    change ⟪gate x B v, hardShiftGatedRaising hB hsmall u⟫_ℂ =
      ⟪v, hardShiftGatedRaising hB hsmall u⟫_ℂ
    simp only [hardShiftGatedRaising_series, gatedShiftBlock, lowerClock_cut_gate]
  · ext u : 1
    apply ext_inner_left ℂ
    intro v
    change ⟪v, hardShiftGatedRaising hB hsmall (gate x B u)⟫_ℂ =
      ⟪v, hardShiftGatedRaising hB hsmall u⟫_ℂ
    simp only [hardShiftGatedRaising_series, gatedShiftBlock, lowerClock_cut_gate]

theorem hardShiftGatedSkew_support (hB : 0 < B) (hsmall : B ≤ c.mass/2) :
    let J := hardShiftGatedSkew (x := x) hB hsmall
    gate x B * J = J ∧ J * gate x B = J := by
  let R := hardShiftGatedRaising (x := x) hB hsmall
  have hP : star (gate x B) = gate x B := (gate_isSelfAdjoint x B).star_eq
  obtain ⟨h₁,h₂⟩ := hardShiftGatedRaising_support (x := x) hB hsmall
  change gate x B * R = R at h₁
  change R * gate x B = R at h₂
  change gate x B * (R - star R) = R - star R ∧ (R - star R) * gate x B = R - star R
  have hh₁ := congrArg star h₁
  have hh₂ := congrArg star h₂
  rw [star_mul, hP] at hh₁ hh₂
  rw [mul_sub, sub_mul, h₁, h₂, hh₁, hh₂]
  exact ⟨rfl,rfl⟩

theorem hardShiftGatedFlow_displacement_gate (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (t : ℝ) (u : x.H.E) :
    gate x B ((hardShiftGatedFlow hB hsmall).run t u - u) =
      (hardShiftGatedFlow hB hsmall).run t u - u := by
  let J := hardShiftGatedSkew (x := x) hB hsmall
  obtain ⟨h₁,h₂⟩ := hardShiftGatedSkew_support (x := x) hB hsmall
  have h := (delaySupported_exp (gate x B) (t • J)
    ⟨by rw [mul_smul_comm, h₁], by rw [smul_mul_assoc, h₂]⟩).2
  have he := DFunLike.congr_fun h u
  change (1 - gate x B) (exp (t • J) u) = (1 - gate x B) u at he
  simp only [sub_apply, one_apply_eq_self] at he
  rw [hardShiftGatedFlow_apply, map_sub]
  change gate x B (exp (t • J) u) - gate x B u = exp (t • J) u - u
  exact (sub_eq_sub_iff_sub_eq_sub).mp he |>.symm

theorem hardShiftGatedFlow_displacement_energy (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (t : ℝ) (u : x.H.E) :
    boundedEnergy x B ((hardShiftGatedFlow hB hsmall).run t u - u) := by
  rw [← hardShiftGatedFlow_displacement_gate hB hsmall t u]
  exact gate_boundedEnergy x B _

end QG.Scalar.Scattering
