import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadRescaled
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicImag
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowCompatibility

/-! A polynomial transfer-width bound from a width-one comparison spectrum. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- After rescaling the caps, the doubled power differs only by a vector in the
lowest cap. Symmetry lets the cap estimate control its contribution. -/
theorem broad_imaginary_scaled (p : ℕ) (hp : 1 ≤ p) :
    ∃ C ≥ (0:ℝ), ∀ (d : ℝ), 1 ≤ d →
      ∀ {H : Hilbert} (E : Spectrum H), E.nonnegative →
      ∀ (D : Submodule ℂ H.E) (Q : D →ₗ[ℂ] H.E),
      (∀ u v : D, ⟪Q u,(v:H.E)⟫_ℂ = ⟪(u:H.E),Q v⟫_ℂ) →
      ∀ (K : ℝ), 0 ≤ K →
      (∀ b : ℝ, 0 ≤ b → ∀ u : H.E, E.P (Iic b) u = u → u ∈ D) →
      (∀ b : ℝ, 0 ≤ b → ∀ u : D, E.P (Iic b) (u : H.E) = (u : H.E) →
        E.P (Iic (b+d)) (Q u) = Q u ∧ ‖Q u‖ ≤ K*(1+b)*‖(u : H.E)‖) →
      ∀ (B : ℝ) (v : D), E.P (Iic B) (v : H.E) = (v : H.E) →
      ∀ (y z : H.E), Graph (E.power (p:ℝ)) (v : H.E) y →
        Graph (E.power ((p:ℝ)+p)) (v : H.E) z →
        |(⟪z,Q v⟫_ℂ).im| ≤ C*d^(p+p+1)*K*‖y‖^2 := by
  obtain ⟨C, hC, hEstimate⟩ := newton_cubic_imaginary_bound p hp 1 le_rfl
  refine ⟨C+1, by positivity, ?_⟩
  intro d hd H E hE D Q hSym K hK hDomain hCap B v hv y z hy hz
  obtain ⟨F, hF, hProj, hPower⟩ := broad_rescaled_spectrum hE hd
  have hd₀ : 0 ≤ d := zero_le_one.trans hd
  have hCapPos (b : ℝ) (hb : 0 ≤ b) : 0 ≤ d*(1+b)-1 := by
    have h := mul_le_mul_of_nonneg_right hd (show 0 ≤ 1+b by positivity)
    linarith only [h, hb]
  have hDomainF (b : ℝ) (hb : 0 ≤ b) (u : H.E) (hu : F.P (Iic b) u = u) : u ∈ D := by
    rw [hProj b hb] at hu
    exact hDomain _ (hCapPos b hb) _ hu
  have hCapF (b : ℝ) (hb : 0 ≤ b) (u : D) (hu : F.P (Iic b) (u : H.E) = (u : H.E)) :
      F.P (Iic (b+1)) (Q u) = Q u ∧ ‖Q u‖ ≤ (K*d)*(1+b)*‖(u : H.E)‖ := by
    rw [hProj b hb] at hu
    obtain ⟨hSupport, hBound⟩ := hCap _ (hCapPos b hb) _ hu
    constructor
    · rw [hProj (b+1) (by positivity), show d*(1+(b+1))-1 = d*(1+b)-1+d by ring]
      exact hSupport
    · exact hBound.trans_eq (by ring)
  let b := max 0 B
  have hb : 0 ≤ b := le_max_left _ _
  have hLift : B ≤ d*(1+b)-1 := by
    have h := mul_le_mul_of_nonneg_right hd (show 0 ≤ 1+b by positivity)
    have hB : B ≤ b := le_max_right _ _
    linarith only [h, hB]
  have hvF : F.P (Iic b) (v : H.E) = (v : H.E) := by
    rw [hProj b hb]
    calc
      _ = E.P (Iic (d*(1+b)-1)) (E.P (Iic B) (v : H.E)) := congrArg _ hv.symm
      _ = (v : H.E) :=
        (DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E hLift).1 (v : H.E)).trans hv
  let q := p+p
  have hzE : Graph (E.power (q:ℝ)) (v : H.E) z := by
    simpa only [q, Nat.cast_add] using hz
  obtain ⟨y', hyF, hyNorm, _, _⟩ := hPower p hy
  obtain ⟨z', hzF, _, hwCap, hwNorm⟩ := hPower q hzE
  have hzF' : Graph (F.power ((p:ℝ)+p)) (v : H.E) z' := by
    simpa only [q, Nat.cast_add] using hzF
  have hMain : |(⟪z',Q v⟫_ℂ).im| ≤ C*(K*d)*‖y‖^2 :=
    (hEstimate F hF D Q hSym (K*d) (mul_nonneg hK hd₀) hDomainF hCapF b v hvF y' z' hyF hzF').trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyNorm 2) (by positivity))
  let w := z - (d^q:ℝ) • z'
  have hLowCap : 0 ≤ d-1 := sub_nonneg.mpr hd
  let u : D := ⟨w, hDomain (d-1) hLowCap w hwCap⟩
  have hLowOp : ‖Q u‖ ≤ K*d*‖w‖ := by
    have h := (hCap (d-1) hLowCap u hwCap).2
    simpa only [show 1+(d-1) = d by ring] using h
  have hvNorm : ‖(v : H.E)‖ ≤ ‖y‖ := powerExpansive hE (Nat.cast_nonneg p) hy
  have hwNorm' : ‖w‖ ≤ d^q*‖y‖ :=
    hwNorm.trans (mul_le_mul_of_nonneg_left hvNorm (pow_nonneg hd₀ q))
  have hLow : |(⟪w,Q v⟫_ℂ).im| ≤ d^q*(K*d)*‖y‖^2 := by
    change |(⟪(u : H.E),Q v⟫_ℂ).im| ≤ _
    rw [← hSym u v]
    calc
      _ ≤ ‖⟪Q u,(v : H.E)⟫_ℂ‖ := Complex.abs_im_le_norm _
      _ ≤ ‖Q u‖*‖(v : H.E)‖ := norm_inner_le_norm _ _
      _ ≤ (K*d*(d^q*‖y‖))*‖y‖ :=
        mul_le_mul (hLowOp.trans (mul_le_mul_of_nonneg_left hwNorm' (by positivity)))
          hvNorm (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hzSplit : z = (d^q:ℝ) • z' + w := by dsimp only [w]; abel
  have hIm : (⟪z,Q v⟫_ℂ).im =
      d^q*(⟪z',Q v⟫_ℂ).im + (⟪w,Q v⟫_ℂ).im := by
    conv_lhs => rw [hzSplit]
    rw [inner_add_left, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left,
      Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
  rw [hIm]
  calc
    _ ≤ |d^q*(⟪z',Q v⟫_ℂ).im| + |(⟪w,Q v⟫_ℂ).im| := abs_add_le _ _
    _ ≤ d^q*(C*(K*d)*‖y‖^2) + d^q*(K*d)*‖y‖^2 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hd₀ q)]
      exact add_le_add (mul_le_mul_of_nonneg_left hMain (pow_nonneg hd₀ q)) hLow
    _ = _ := by rw [show p+p+1 = q+1 from rfl, pow_succ]; ring

end QG.Scalar.Dynamics.Radiation
