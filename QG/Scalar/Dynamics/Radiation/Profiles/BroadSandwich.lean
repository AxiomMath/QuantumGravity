import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadSandwich

/-! The ordered second order approximation at the enlarged energy radius.
The bare three-leg term is estimated separately on the original graph. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {H : Hilbert} {E : Spectrum H}

local notation "EndE" => Module.End ℂ (movingEnergyCore E)

/-- All terms with at least one centre insertion. -/
def broadContracted (L α : ℝ) (W Q : EndE) : EndE :=
  ((L^2*α : ℝ) : ℂ) • 1 + (L : ℂ) • W + Q

/-- The constant, first and second coefficients in physical order. -/
def broadTaylor (L φ α : ℝ) (B D W Q : EndE) : EndE :=
  broadContracted L (φ^2*α) (newtonCubicFirst φ α B W)
    (newtonCubicSecond φ α B D W Q)

private theorem broad_scalar_graph (hE : E.nonnegative) {m n : ℕ} (hm : m ≤ n)
    {A α : ℝ} (ha : |α| ≤ A) :
    movingCoreBound ((α : ℂ) • (1 : EndE)) m n A := by
  have h : movingCoreBound (1 : EndE) m m 1 := fun v => by simp
  have h' := movingCoreBound_smul (α : ℂ) h
  rw [Complex.norm_real, Real.norm_eq_abs, mul_one] at h'
  exact movingCoreBound_mono ha (movingCoreBound_mono_input hE hm (abs_nonneg _) h')

theorem broad_contracted_bound (hE : E.nonnegative) (m : ℕ)
    (e : movingEnergyCore E ≃ₗ[ℂ] movingEnergyCore E)
    (W Q : EndE) {α L κ A : ℝ} (hκ : 0 < κ) (hl : 1 ≤ L/κ) (hA : 1 ≤ A)
    (hα : |α| ≤ A) :
    let C := e.conjAlgEquiv ℂ
    movingCoreBound ((κ:ℂ)⁻¹ • C W) m (m+2) A →
    movingCoreBound (((κ:ℂ)⁻¹)^2 • C Q) m (m+3) A →
    movingCoreBound (C (broadContracted L α W Q)) m (m+3) (3*L^2*A) := by
  intro C hW hQ
  have hκL : κ ≤ L := (one_le_div hκ).mp hl
  have hL := hκ.trans_le hκL
  have hA₀ := zero_le_one.trans hA
  have hκ' : (κ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hW' := movingCoreBound_smul (κ:ℂ) hW
  rw [Complex.norm_real, Real.norm_of_nonneg hκ.le, smul_smul,mul_inv_cancel₀ hκ',one_smul] at hW'
  have hQ' := movingCoreBound_smul ((κ:ℂ)^2) hQ
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg hκ.le,smul_smul,← mul_pow,
    mul_inv_cancel₀ hκ',one_pow,one_smul] at hQ'
  have hs : |L^2 * α| ≤ L^2 * A := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hα (sq_nonneg L)
  have hLin := movingCoreBound_smul (L:ℂ) (movingCoreBound_mono_input hE
    (by omega : m+2 ≤ m+3) (mul_nonneg hκ.le hA₀) hW')
  rw [Complex.norm_real,Real.norm_of_nonneg hL.le] at hLin
  rw [broadContracted,map_add,map_add,map_smul,map_one,map_smul]
  refine movingCoreBound_mono ?_ (movingCoreBound_add (movingCoreBound_add
    (broad_scalar_graph hE (by omega) hs) hLin) hQ')
  calc
    _ ≤ L^2*A + L*(L*A) + L^2*A := by gcongr
    _ = _ := by ring

theorem broad_ordered_sandwich (hE : E.nonnegative) (m : ℕ)
    (e : movingEnergyCore E ≃ₗ[ℂ] movingEnergyCore E)
    (P B D W Q : EndE) {φ α L κ A ε : ℝ}
    (hκ : 0 < κ) (hl : 1 ≤ L/κ) (hA : 1 ≤ A)
    (hφ : |φ| ≤ 1) (hα : |α| ≤ A) (hε : ε ≤ A*((L/κ)⁻¹)^3) :
    let C := e.conjAlgEquiv ℂ
    let V (T : EndE) := (κ:ℂ)⁻¹ • C T
    let Z (T : EndE) := ((κ:ℂ)⁻¹)^2 • C T
    let J := (φ:ℂ) • (1:EndE) + ((L⁻¹:ℝ):ℂ) • B + ((L⁻¹:ℝ):ℂ)^2 • D
    (∀ j ≤ m+47, movingCoreBound (C P) j (j+44) A ∧
      movingCoreBound (C (P-J)) j (j+44) ε ∧
      movingCoreBound (V B) j (j+44) A ∧ movingCoreBound (Z D) j (j+44) A) →
    movingCoreBound (V W) (m+44) (m+46) A → movingCoreBound (Z Q) (m+44) (m+47) A →
    movingCoreBound (C (P * broadContracted L α W Q * P - broadTaylor L φ α B D W Q))
      m (m+91) (κ^2*(100*A^3/(L/κ))) := by
  intro C V Z J hP hW hQ
  let l := L/κ
  let p : ℂ := ((l⁻¹:ℝ):ℂ)
  let F := (φ:ℂ) • (1:EndE)
  have hp : p*(κ:ℂ)⁻¹ = ((L⁻¹:ℝ):ℂ) := by
    unfold p l
    rw [inv_div, Complex.ofReal_div, Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.mpr hκ.ne']
  have hJ : C J = F + p • V B + p^2 • Z D := by
    simp only [J,F,V,Z,map_add,map_smul,map_one,smul_smul,← mul_pow,hp]
  have hErr (j : ℕ) (hm : j ≤ m+47) :
      movingCoreBound (C P - (F + p • V B + p^2 • Z D)) j (j+44) (A*(l⁻¹)^3) := by
    rw [← hJ,← map_sub]
    exact movingCoreBound_mono hε (hP j hm).2.1
  have hA₀ := zero_le_one.trans hA
  have hZero : movingCoreBound (0:EndE) (m+44) (m+47) A := by
    intro v
    simp only [LinearMap.zero_apply,map_zero,norm_zero]
    exact mul_nonneg hA₀ (norm_nonneg _)
  have h₀ := hP m (by omega)
  have h₁ := hP (m+47) le_rfl
  have h := newton_cubic_sandwich (C P) (V B) (Z D) (V W) (Z Q) 0 φ α
    (m := m) (k := m+44) (l := m+47) (n := m+91) hl hA ⟨h₀.1,h₁.1⟩
    ⟨broad_scalar_graph hE (by omega) (hφ.trans hA),
      broad_scalar_graph hE (by omega) (hφ.trans hA)⟩
    ⟨h₀.2.2.1,h₁.2.2.1⟩ ⟨h₀.2.2.2,h₁.2.2.2⟩
    ⟨hErr m (by omega),hErr (m+47) le_rfl⟩ (broad_scalar_graph hE (by omega) hα)
    (movingCoreBound_mono_input hE (by omega) hA₀ hW) hQ hZero
  simp only [smul_zero,add_zero] at h
  have hScale := movingCoreBound_smul ((κ:ℂ)^2) h
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg hκ.le] at hScale
  unfold broadTaylor broadContracted
  rw [← mul_assoc (L^2) (φ^2) α, broad_sandwich_scale e P B D W Q φ α L hκ]
  exact hScale

end QG.Scalar.Dynamics.Radiation
