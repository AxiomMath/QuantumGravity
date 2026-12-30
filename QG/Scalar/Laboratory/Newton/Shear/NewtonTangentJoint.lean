import QG.Scalar.Integration.Propagation.RegisteredJointMarginals
import QG.Spectral.Core

/-! The free-energy term in the tangent estimate on the joint energy and number graph. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition QG.Spectral
open private registrationShell RegistrationShell
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberRegistration

set_option autoImplicit false

/-- The free energy output fits the joint order-16 budget. Its pairing against
the double joint power is real because the free and joint multipliers commute. -/
theorem newton_tangent_joint {H : Hilbert} (c : Constants) (S : Sectors H)
    {p L : ℝ} (hp : 17 ≤ p) {v y q : H.E}
    (hy : Graph ((S.jointEnergy c.hbar 1).power p) v y) (hyN : ‖y‖ ≤ L / 4)
    (hq : (S.jointEnergy c.hbar 1).graphBound 16 q (L / 2)) :
    ∃ K, Graph (S.fock c.hbar).energy.operator v (K - q) ∧
      (S.jointEnergy c.hbar 1).graphBound 16 K L ∧
      ∀ b, Graph ((S.jointEnergy c.hbar 1).power (p + p)) v b →
        (⟪b, K⟫_ℂ).im = (⟪b, q⟫_ℂ).im := by
  let E := (S.fock c.hbar).energy
  let J := S.jointEnergy c.hbar 1
  let A := registrationShell c.hbar c.quantum.le
  let R := A.spectral S
  let F (a : RegistrationShell) : ℂ := (a.1.1 : ℂ)
  let P (r : ℝ) (a : RegistrationShell) := powerSymbol r (a.1.1 + a.1.2)
  have hF : Measurable F := Complex.measurable_ofReal.comp (by fun_prop)
  have hP (r : ℝ) : Measurable (P r) := (powerMeas r).comp (by fun_prop)
  have hEnergyGraph {u w : H.E} : Graph E.operator u w ↔ Graph (R.mult F) u w := by
    change Graph (E.mult freq) u w ↔ Graph (R.mult F) u w
    rw [S.energy_graph freqMeas u w, A.spectral_graph S hF u w]
    rfl
  have hJointGraph (r : ℝ) {u w : H.E} :
      Graph (J.power r) u w ↔ Graph (R.mult (P r)) u w := by
    change Graph (((shellEnergy c.hbar 1).spectral S).mult (powerSymbol r)) u w ↔
      Graph (R.mult (P r)) u w
    rw [(shellEnergy c.hbar 1).spectral_graph S (powerMeas r) u w, A.spectral_graph S (hP r) u w]
    simp only [A, P, registrationShell, shellEnergy_value, mul_one]
  have hDom {r k : ℝ} (hrk : r + 1 ≤ k) (a : RegistrationShell) :
      ‖(F * P r) a‖ ≤ 1 * ‖P k a‖ := by
    let x := 1 + (a.1.1 + a.1.2)
    have hx : 1 ≤ x := le_add_of_nonneg_right (add_nonneg a.2.1 a.2.2)
    have hxPos := zero_lt_one.trans_le hx
    have hEx : a.1.1 ≤ x := by dsimp only [x]; linarith only [a.2.2]
    change ‖(a.1.1 : ℂ) * ((x ^ r : ℝ) : ℂ)‖ ≤ 1 * ‖((x ^ k : ℝ) : ℂ)‖
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg a.2.1,
      Real.norm_of_nonneg (Real.rpow_nonneg hxPos.le _), one_mul]
    calc
      a.1.1 * x ^ r ≤ x * x ^ r := mul_le_mul_of_nonneg_right hEx (Real.rpow_nonneg hxPos.le _)
      _ = x ^ (r + 1) := by rw [Real.rpow_add hxPos, Real.rpow_one, mul_comm]
      _ ≤ x ^ k := Real.rpow_le_rpow_of_exponent_le hx hrk
  have hMixed {r k : ℝ} (hrk : r + 1 ≤ k) {u w : H.E} (hw : Graph (R.mult (P k)) u w) :
      ∃ z, Graph (R.mult (F * P r)) u z ∧ ‖z‖ ≤ ‖w‖ := by
    simpa only [one_mul] using
      graphOfDomination (hF.mul (hP r)) (hP k) hw zero_le_one
        (ae_of_all _ (hDom hrk))
  have hY : Graph (R.mult (P p)) v y := (hJointGraph p).mp hy
  obtain ⟨free, hFree, _⟩ := hMixed (r := 0) (by linarith only [hp]) hY
  have hFreeSymbol : F * P 0 = F := by
    funext a
    simp only [Pi.mul_apply, P, powerSymbol, Real.rpow_zero, Complex.ofReal_one, mul_one]
  rw [hFreeSymbol] at hFree
  have hFreeEnergy := hEnergyGraph.mpr hFree
  obtain ⟨free16, hMixed16, hFreeN⟩ := hMixed (r := 16) (by linarith only [hp]) hY
  have hFree16 : Graph (J.power 16) free free16 := (hJointGraph 16).mpr
    ((graphProduct hF (hP 16) hFree).mpr (by rwa [mul_comm (P 16) F]))
  obtain ⟨q16, hq16, hq16N⟩ := hq
  refine ⟨free + q, ?_, ⟨free16 + q16, ?_, ?_⟩, ?_⟩
  · simpa only [add_sub_cancel_right] using hFreeEnergy
  · exact graphMem.mpr ((J.power 16).graph.add_mem (graphMem.mp hFree16) (graphMem.mp hq16))
  · exact (norm_add_le _ _).trans (by linarith only [hFreeN, hq16N, hyN, norm_nonneg y])
  · intro b hb
    have hyb : Graph (J.power p) y b :=
      (powerProduct (S.joint_nonnegative c.quantum zero_le_one) hy p b).mpr hb
    obtain ⟨w, hw, _⟩ := hMixed (r := p) (show p + 1 ≤ p + p by linarith only [hp])
      ((hJointGraph (p + p)).mp hb)
    have hFreePower : Graph (J.power p) free w := (hJointGraph p).mpr
      ((graphProduct hF (hP p) hFree).mpr (by rwa [mul_comm (P p) F]))
    have hyFree : Graph E.operator y w := hEnergyGraph.mpr
      ((graphProduct (hP p) hF hY).mpr hw)
    have hPair : ⟪b, free⟫_ℂ = ⟪y, w⟫_ℂ :=
      symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint J p)) hyb hFreePower
    have hIm := congrArg Complex.im
      (symmetricPair (realSymmetric E (f := id) measurable_id) hyFree hyFree)
    rw [← inner_conj_symm (𝕜 := ℂ) w y, Complex.conj_im] at hIm
    have hReal : (⟪y, w⟫_ℂ).im = 0 := by linarith only [hIm]
    rw [inner_add_right, Complex.add_im, hPair, hReal, zero_add]

end QG.Scalar.Laboratory
