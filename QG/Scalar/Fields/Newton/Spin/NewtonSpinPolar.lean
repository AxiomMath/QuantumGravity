import QG.Scalar.Fields.Newton.Spin.NewtonSpinScale
import QG.Scalar.Fields.Newton.Spin.NewtonSpinLift
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalAnnulus

/-! The sum of a transported spin row and its adjoint at a fixed
degree. The cap norm has half the order of the number of legs. -/

noncomputable section

open Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.RadialDelay
open Canonical.CellRegion (bandScale)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {H : Hilbert} (S : Sectors H) (c : Constants) (j : ℕ)

local notation "J" => S.jointEnergy c.hbar 1
local notation "hV" => trialPhysicalAnnulus_measurable c j 1

/-- A uniform cap enlargement and coefficient work for every
polarization and every dilation in the near band. -/
private theorem spin_polar_cap (l k n : ℕ) (hn : l+k ≤ n+n) :
    ∃ d ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {u : ℝ} (hu : 0 < u), u ≤ (j:ℝ)+1 →
    ∀ B : NewtonSpin k →L[ℂ] NewtonSpin l,
      let Z := (u:ℂ)^(l+k) • (newtonSpinScaled S hu c.quantum hV B +
        newtonSpinScaled S hu c.quantum hV B.adjoint)
      ∀ b : ℝ, 0 ≤ b → ∀ v : movingEnergyCore J, (J).P (Iic b) v.val = v.val →
        (J).P (Iic (b+d)) (Z v) = Z v ∧ ‖Z v‖ ≤ C*‖B‖*(1+b)^n*‖v.val‖ := by
  let U := (j:ℝ)+1
  let R := (2 * bandScale j ^ 16)*c.mass/c.hbar
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hU : 0 < U := by unfold U; positivity
  have hR : 0 ≤ R := by unfold R; positivity [c.quantum]
  have radius (x : Space3) (hx : x ∈ trialPhysicalAnnulus c j 1) : ‖x‖ ≤ R := by
    apply (le_div_iff₀ c.quantum).mpr
    rw [mul_comm ‖x‖]
    exact (div_le_iff₀ hm).mp (by
      simpa only [div_one, legEnergy] using (trialPhysicalAnnulus_legEnergy c j zero_lt_one hx).2)
  let w := 1+U*c.hbar*R
  have hw : 0 ≤ w := by unfold w; positivity [c.quantum]
  let d := 1 + ((l:ℝ)+k)*w
  let C := U^(l+k) * ((1+(l:ℝ))^l + (1+(k:ℝ))^k)
  refine ⟨d, le_add_of_nonneg_right (by positivity), C, by unfold C; positivity, ?_⟩
  intro u hu hU' B Z b hb v hv
  have hu' : 1+u*c.hbar*R ≤ w :=
    add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hU' c.quantum.le) hR) _
  have limit (p : ℕ) (hp : (p:ℝ) ≤ (l:ℝ)+k) : (p:ℝ)*(1+u*c.hbar*R) ≤ d :=
    (mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg p)).trans
      ((mul_le_mul_of_nonneg_right hp hw).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨hP,hB⟩ := newtonSpinScaled_cap S hu c.quantum hV B radius
    (limit l (le_add_of_nonneg_right (Nat.cast_nonneg _))) hn hb v hv
  obtain ⟨hP',hB'⟩ := newtonSpinScaled_cap S hu c.quantum hV B.adjoint radius
    (limit k (le_add_of_nonneg_left (Nat.cast_nonneg _))) ((Nat.add_comm _ _).trans_le hn) hb v hv
  simp only [Z, LinearMap.smul_apply, LinearMap.add_apply]
  refine ⟨by rw [map_smul, map_add, hP, hP'], ?_⟩
  rw [ContinuousLinearMap.adjoint.norm_map] at hB'
  rw [norm_smul, norm_pow, Complex.norm_of_nonneg hu.le]
  exact (mul_le_mul (pow_le_pow_left₀ hu.le hU' (l+k))
    ((norm_add_le _ _).trans (add_le_add hB hB')) (norm_nonneg _)
    (pow_nonneg hU.le _)).trans_eq (by unfold C; ring)

/-- Positive degrees act on the common domain. At total degree
two the linear cap estimate also gives the 640/320 form bound. -/
theorem newton_spin_polar (l k : ℕ) (h : 0 < l+k) :
    ∃ C ≥ (0 : ℝ), ∀ {u : ℝ} (hu : 0 < u), u ≤ (j:ℝ)+1 →
      ∀ B : NewtonSpin k →L[ℂ] NewtonSpin l, ∃ T : Module.End ℂ (movingEnergyCore J),
        (∀ v w, ⟪(T v).val,w.val⟫_ℂ = ⟪v.val,(T w).val⟫_ℂ) ∧
        (∀ p : ℕ, p ≤ 320 → movingCoreBound T p (p+32*(l+k)) (C*‖B‖)) ∧
        (l+k = 2 → ∀ v, |(⟪movingCorePower J 640 v,(T v).val⟫_ℂ).im| ≤
          C*‖B‖*‖movingCorePower J 320 v‖^2) ∧
        ∀ v, (T v).val = (u:ℂ)^(l+k) •
          (newtonSpinScaled S hu c.quantum hV B v + newtonSpinScaled S hu c.quantum hV B.adjoint v) := by
  let n := (l+k+1)/2
  obtain ⟨d, hd, K, hK, cap⟩ := spin_polar_cap S c j l k n (by unfold n; omega)
  obtain ⟨M,hM,lift⟩ := newton_spin_lift n d hd
  refine ⟨M*K, mul_nonneg hM hK, ?_⟩
  intro u hu hUpper B
  let Z := (u:ℂ)^(l+k) • (newtonSpinScaled S hu c.quantum hV B +
    newtonSpinScaled S hu c.quantum hV B.adjoint)
  have symm (v w : movingEnergyCore J) : ⟪Z v,w.val⟫_ℂ = ⟪v.val,Z w⟫_ℂ := by
    simp only [Z, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left, inner_smul_right,
      map_pow, Complex.conj_ofReal, inner_add_left, inner_add_right, newtonSpinScaled_adjoint,
      ContinuousLinearMap.adjoint_adjoint]
    exact congrArg ((u:ℂ)^(l+k) * ·) (add_comm _ _)
  have hJ := S.joint_nonnegative c.quantum zero_le_one
  obtain ⟨T,hT,hGraph,hImag⟩ := lift J hJ Z symm (mul_nonneg hK (norm_nonneg B))
    (cap hu hUpper B)
  refine ⟨T, fun v w => by rw [hT,hT]; exact symm v w, ?_, ?_, hT⟩
  · intro p hp
    rw [mul_assoc M K]
    exact movingCoreBound_mono_input hJ (by unfold n; omega)
      (mul_nonneg hM (mul_nonneg hK (norm_nonneg B))) (hGraph p hp)
  · intro h₂ v
    rw [mul_assoc M K]
    exact hImag (by unfold n; omega) v

end QG.Scalar.Fields
