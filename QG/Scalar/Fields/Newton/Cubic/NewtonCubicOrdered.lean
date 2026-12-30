import QG.Scalar.Fields.Newton.Cubic.NewtonCubicNormal
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicSandwich
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicProfileBounds

/-! Joint prices for the full two-sided expansion and the quadratic
coefficient left on the incident band. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

variable {H : Hilbert} {J : Spectrum H}

local notation "EndJ" => Module.End ℂ (movingEnergyCore J)

/-- In particular the mixed products in the second coefficient have both
orders available on the same domain. -/
private theorem cubic_second_bound (hJ : J.nonnegative) {m : ℕ} {φ α A : ℝ}
    (hA : 1 ≤ A) (hφ : |φ| ≤ 1) (hα : |α| ≤ A) {B D W Q : EndJ}
    (hB : ∀ k ≤ m+52, movingCoreBound B k (k+47) A)
    (hD : movingCoreBound D m (m+47) A)
    (hW : ∀ k ≤ m+52, movingCoreBound W k (k+5) A)
    (hQ : movingCoreBound Q m (m+5) A) :
    movingCoreBound (newtonCubicSecond φ α B D W Q) m (m+99) (6*A^3) := by
  have h₀ := zero_le_one.trans hA
  have hBW := movingCoreBound_mono_input hJ (by omega : m+47+5 ≤ m+99) (mul_nonneg h₀ h₀)
    (movingCoreBound_mul h₀ (hB m (by omega)) (hW (m+47) (by omega)))
  have hWB := movingCoreBound_mono_input hJ (by omega : m+5+47 ≤ m+99) (mul_nonneg h₀ h₀)
    (movingCoreBound_mul h₀ (hW m (by omega)) (hB (m+5) (by omega)))
  have hBB := movingCoreBound_mono_input hJ (by omega : m+47+47 ≤ m+99) (mul_nonneg h₀ h₀)
    (movingCoreBound_mul h₀ (hB m (by omega)) (hB (m+47) (by omega)))
  have hD' := movingCoreBound_mono_input hJ (by omega : m+47 ≤ m+99) h₀ hD
  have hQ' := movingCoreBound_mono_input hJ (by omega : m+5 ≤ m+99) h₀ hQ
  apply movingCoreBound_mono _ (movingCoreBound_add
    (movingCoreBound_add (movingCoreBound_smul ((φ^2:ℝ):ℂ) hQ')
      (movingCoreBound_smul (φ:ℂ) (movingCoreBound_add hBW hWB)))
    (movingCoreBound_smul (α:ℂ)
      (movingCoreBound_add hBB (movingCoreBound_smul ((2*φ:ℝ):ℂ) hD'))))
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 1^2*A + 1*(A*A + A*A) + A*(A*A + 2*1*A) := by gcongr
    _ ≤ 6*A^3 := by
      linarith only [le_self_pow₀ hA (by decide : (3:ℕ) ≠ 0),
        pow_le_pow_right₀ hA (by decide : 2 ≤ (3:ℕ))]

/-- Apply the same jet and cubic columns on both sides. The second
coefficient and the error require at most ninety-nine spare powers. -/
theorem newton_cubic_ordered (hJ : J.nonnegative) {m : ℕ} {L α A : ℝ}
    (hL : 1 ≤ L) (hA : 1 ≤ A) (hα : |α| ≤ A) {ψ : ℝ → ℝ} {x : ℝ}
    (hφ : |ψ x| ≤ 1) (V U W Q T : EndJ) :
    let φ := ψ x
    let P := newtonCubicProfile ψ x L V U
    let B := newtonProfileLinearCoefficient ψ x U
    let D := newtonProfileQuadraticCoefficient ψ x V U
    let F := newtonCubicJet ψ x L V U
    let Y := newtonCubicSecond φ α B D W Q
    (∀ k ≤ m+52, movingCoreBound P k (k+47) A ∧
      movingCoreBound B k (k+47) A ∧ movingCoreBound D k (k+47) A ∧
      movingCoreBound (P-F) k (k+47) (A*(L⁻¹)^3)) →
    (∀ k ≤ m+52, movingCoreBound W k (k+5) A ∧ movingCoreBound Q k (k+5) A ∧
      movingCoreBound T k (k+5) A) →
    movingCoreBound Y m (m+99) (6*A^3) ∧
    movingCoreBound
      (P * newtonCubicNormal L α W Q T * P -
        (((L^2*φ^2*α : ℝ) : ℂ) • 1 + (L : ℂ) • newtonCubicFirst φ α B W + Y))
      m (m+99) (100*A^3/L) := by
  intro φ P B D F Y profile cubic
  have left := profile m (by omega)
  have right := profile (m+52) le_rfl
  obtain ⟨hW,hQ,hT⟩ := cubic (m+47) (by omega)
  have hConst (k n : ℕ) (hkn : k ≤ n) (a : ℝ) (ha : |a| ≤ A) :
      movingCoreBound ((a:ℂ) • (1 : EndJ)) k n A := by
    have hid : movingCoreBound (1 : EndJ) k k 1 := by intro v; simp
    apply movingCoreBound_mono_input hJ hkn (zero_le_one.trans hA)
    apply movingCoreBound_mono _ (movingCoreBound_smul (a:ℂ) hid)
    rwa [Complex.norm_real,Real.norm_eq_abs,mul_one]
  refine ⟨cubic_second_bound hJ hA hφ hα (fun k hk => (profile k hk).2.1)
    left.2.2.1 (fun k hk => (cubic k hk).1) (cubic m (by omega)).2.1,?_⟩
  exact newton_cubic_sandwich P B D W Q T φ α (k := m+47) (l := m+52) hL hA
    ⟨left.1,right.1⟩ ⟨hConst _ _ (by omega) _ (hφ.trans hA),
      hConst _ _ (by omega) _ (hφ.trans hA)⟩ ⟨left.2.1,right.2.1⟩
    ⟨left.2.2.1,right.2.2.1⟩ ⟨left.2.2.2,right.2.2.2⟩ (hConst _ _ (by omega) _ hα) hW hQ hT

end QG.Scalar.Fields
