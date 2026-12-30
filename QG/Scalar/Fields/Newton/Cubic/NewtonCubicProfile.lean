import QG.Scalar.Fields.Newton.Cubic.NewtonCubicCore
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicLift

/-! The single physical Newton profile and its quadratic jet on the joint
moving core. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Spectral
open private profile_additive_count profile_linear_count count_cut_mono from
  QG.Scalar.Fields.Newton.Profiles.NewtonProfileCount

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {E : Spectrum H}

/-- The surviving affine-factor profile, with the exact ordered degree-eleven polynomial. -/
def newtonCubicProfile (ψ : ℝ → ℝ) (y L : ℝ)
    (A R : Module.End ℂ (movingEnergyCore E)) : Module.End ℂ (movingEnergyCore E) :=
  newtonProfilePolynomial ψ y 11 (((L⁻¹ : ℝ) : ℂ) • R + ((L⁻¹ : ℝ) : ℂ)^2 • A)

/-- The constant, linear and quadratic terms of the same profile. -/
def newtonCubicJet (ψ : ℝ → ℝ) (y L : ℝ)
    (A R : Module.End ℂ (movingEnergyCore E)) : Module.End ℂ (movingEnergyCore E) :=
  newtonProfileConstantCoefficient E ψ y +
    ((L⁻¹ : ℝ) : ℂ) • newtonProfileLinearCoefficient ψ y R +
    ((L⁻¹ : ℝ) : ℂ)^2 • newtonProfileQuadraticCoefficient ψ y A R

private theorem cubic_jet_count {S : Sectors H} {c : Constants} {L B t : ℝ} {f : Amp}
    (V : NewtonProfileInsertion S c L B t f) (hf : Amplitude f)
    (hw : ∀ k, Amplitude (weightAmp (labelWeight k) f))
    (ψ : ℝ → ℝ) (y a : ℝ) (u : movingEnergyCore (S.fock c.hbar).energy)
    (hu : (S.fock c.hbar).number.P (Iic a) u.val = u.val) :
    let N := (S.fock c.hbar).number
    let G := newtonCubicJet ψ y L V.additive V.linear
    N.P (Iic (a+2)) (G u).val = (G u).val := by
  intro N G
  let E := (S.fock c.hbar).energy
  have hZero := count_cut_mono N (show a ≤ a+2 by linarith) hu
  have hAdd := count_cut_mono N (show a ≤ a+2 by linarith) (profile_additive_count V a u hu)
  have hLin := profile_linear_count V hf hw a u hu
  have hOne := count_cut_mono N (show a+1 ≤ a+2 by linarith) hLin
  have hTwo : N.P (Iic (a+2)) (V.linear (V.linear u)).val = (V.linear (V.linear u)).val := by
    simpa only [show a+1+1 = a+2 by ring] using profile_linear_count V hf hw (a+1) (V.linear u) hLin
  change N.P (Iic (a+2)) ((movingEnergyCore E).subtype (G u)) = (movingEnergyCore E).subtype (G u)
  simp only [G, newtonCubicJet, newtonProfileConstantCoefficient, newtonProfileLinearCoefficient,
    newtonProfileQuadraticCoefficient, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
    Module.End.one_apply, map_add, map_smul, Submodule.subtype_apply, hZero, hAdd, hOne, hTwo]

/-- Both profile expressions preserve their original actions under the
joint-to-free inclusion. The same order gain applies to the full column
and to its error after removing the quadratic jet. -/
theorem newton_cubic_profile :
    ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧ ∀ (c : Constants) {L B t : ℝ}, 1 ≤ L →
      ∀ {f : Amp}, Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
      ∀ (V : NewtonProfileInsertion completedSectors c L B t f) (ψ : ℝ → ℝ) (y : ℝ),
      let S := completedSectors
      let J := S.jointEnergy c.hbar 1
      let U := newtonJointToFree S c
      ∀ (A R : Module.End ℂ (movingEnergyCore J)),
        (∀ v, U (A v) = V.additive (U v)) → (∀ v, U (R v) = V.linear (U v)) →
        let P := newtonCubicProfile ψ y L V.additive V.linear
        let G := newtonCubicJet ψ y L V.additive V.linear
        let Q := newtonCubicProfile ψ y L A R
        let F := newtonCubicJet ψ y L A R
        (∀ v, U (Q v) = P (U v)) ∧ (∀ v, U (F v) = G (U v)) ∧
        (∀ m b, 0 ≤ b → movingCoreBound P 0 44 b → movingCoreBound P m (m+44) b →
          movingCoreBound Q m (m+47) (K m*b)) ∧
        (∀ m b, 0 ≤ b → movingCoreBound (P-G) 0 44 b → movingCoreBound (P-G) m (m+44) b →
          movingCoreBound (Q-F) m (m+47) (K m*b)) := by
  choose K hK lift using fun m => newton_cubic_lift m 44
  refine ⟨K, hK, ?_⟩
  intro c L B t _hL f hf hw V ψ y S J U A R hA hR P G Q F
  let E := (S.fock c.hbar).energy
  let N := (S.fock c.hbar).number
  let X := ((L⁻¹ : ℝ) : ℂ) • R + ((L⁻¹ : ℝ) : ℂ)^2 • A
  let Y := ((L⁻¹ : ℝ) : ℂ) • V.linear + ((L⁻¹ : ℝ) : ℂ)^2 • V.additive
  have hInsert (v : movingEnergyCore J) : U (X v) = Y (U v) := by
    simp only [X, Y, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, hA, hR]
  have hPow (k : ℕ) (v : movingEnergyCore J) : U ((X^k) v) = (Y^k) (U v) := by
    induction k generalizing v with
    | zero => simp only [pow_zero, Module.End.one_apply]
    | succ k ih => simp only [pow_succ', Module.End.mul_apply, hInsert, ih]
  have hFull (v : movingEnergyCore J) : U (Q v) = P (U v) := by
    change U (newtonProfilePolynomial ψ y 11 X v) = newtonProfilePolynomial ψ y 11 Y (U v)
    simp only [newtonProfilePolynomial, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hPow]
  have hJet (v : movingEnergyCore J) : U (F v) = G (U v) := by
    simp only [F, G, newtonCubicJet, newtonProfileConstantCoefficient, newtonProfileLinearCoefficient,
      newtonProfileQuadraticCoefficient, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
      Module.End.one_apply, map_add, map_smul, hA, hR]
  have hCount (a : ℝ) (_ha : 0 ≤ a) (u : movingEnergyCore E) (hu : N.P (Iic a) u.val = u.val) :
      N.P (Iic (a+11)) (P u).val = (P u).val :=
    newton_profile_polynomial_count_eleven V hf hw ψ y L⁻¹ a u hu
  have hCountErr (a : ℝ) (ha : 0 ≤ a) (u : movingEnergyCore E) (hu : N.P (Iic a) u.val = u.val) :
      N.P (Iic (a+11)) ((P-G) u).val = ((P-G) u).val := by
    have hG : N.P (Iic (a+11)) (G u).val = (G u).val :=
      count_cut_mono N (show a+2 ≤ a+11 by linarith) (cubic_jet_count V hf hw ψ y a u hu)
    change N.P (Iic (a+11)) ((movingEnergyCore E).subtype ((P-G) u)) =
      (movingEnergyCore E).subtype ((P-G) u)
    simp only [LinearMap.sub_apply, map_sub, Submodule.subtype_apply, hCount a ha u hu, hG]
  have bound (T : Module.End ℂ (movingEnergyCore E)) (W : Module.End ℂ (movingEnergyCore J))
      (hTW : ∀ v, U (W v) = T (U v))
      (hn : ∀ a ≥ (0:ℝ), ∀ u : movingEnergyCore E, N.P (Iic a) u.val = u.val →
        N.P (Iic (a+11)) (T u).val = (T u).val)
      (m : ℕ) (b : ℝ) (hb : 0 ≤ b) (h₀ : movingCoreBound T 0 44 b)
      (hₘ : movingCoreBound T m (m+44) b) : movingCoreBound W m (m+47) (K m*b) := by
    intro v
    have hv : Graph (J.power (↑(m+44+3) : ℝ)) (U v).val (movingCorePower J (m+47) v) :=
      movingCorePower_graph J (m+47) v
    obtain ⟨z, hz, hzN⟩ := lift m c T hb h₀ hₘ hn (U v) hv
    have he : (W v).val = (T (U v)).val := congrArg Subtype.val (hTW v)
    rw [← he] at hz
    rw [graphUnique (movingCorePower_graph J m (W v)) hz]
    exact hzN
  refine ⟨hFull, hJet, bound P Q hFull hCount, bound (P-G) (Q-F) ?_ hCountErr⟩
  intro v
  simp only [LinearMap.sub_apply, map_sub, hFull, hJet]

end QG.Scalar.Fields
