import QG.Scalar.Laboratory.Newton.Flow.NewtonMassProfileJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelFree
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelComposition
import QG.Scalar.Laboratory.Newton.Flow.NewtonJetComposition

/-! Physical cutoff jets after composition with the quadratic free energy. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Laboratory

open ScalarModel Geometry.Dirichlet
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private theorem mass_cut_deriv_two (f : ℝ → ℝ) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  rw [show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- On the strong ball of radius `T√a`, the value, physical gradient,
and weak Hessian have uniform small-scale bounds. At each fixed order,
the full strong jets have a common bound at every point of the ball. -/
theorem newton_cut_kernel (c : Constants) {T : ℝ} (hT : 0 < T) :
    ∃ K > (0 : ℝ), ∀ {a : ℝ}, 0 < a → T * Real.sqrt a ≤ 1 →
      ∀ k : ℕ, ∃ D > (0 : ℝ), ∀ x : ↥freeSpace, ‖x‖ ≤ T * Real.sqrt a →
        let f := newtonMassCut c a ∘ strongFree
        NewtonKernelJets 0 x f (K/a^2) (K/(Real.sqrt a)^5) (K/a^3) ∧
          NewtonKernelJets k x f D D D := by
  obtain ⟨P0, hP0pos, hP0⟩ := newton_mass_profile_zero c 0
  obtain ⟨P1, hP1pos, hP1⟩ := newton_mass_profile_zero c 1
  obtain ⟨P2, hP2pos, hP2⟩ := newton_mass_profile_zero c 2
  obtain ⟨R0, hR0, hFree0⟩ := newton_kernel_free_zero
  obtain ⟨R, hR, hFree⟩ := newton_kernel_free
  let Kgrad := P1*R0*T
  let Khess := P1*R0 + P2*(R0*T)^2
  let K := 1 + P0 + Kgrad + Khess
  have hKgrad : 0 ≤ Kgrad := by dsimp only [Kgrad]; positivity
  have hKhess : 0 ≤ Khess := by dsimp only [Khess]; positivity
  have h0K : P0 ≤ K := by dsimp only [K]; linarith
  have hgradK : Kgrad ≤ K := by dsimp only [K]; linarith
  have hhessK : Khess ≤ K := by dsimp only [K]; linarith
  refine ⟨K, hP0pos.trans_le h0K, ?_⟩
  intro a ha hRadius k
  let s := Real.sqrt a
  let t := T*s
  have hs : 0 < s := Real.sqrt_pos.mpr ha
  have ht : 0 < t := mul_pos hT hs
  have hs2 : s^2 = a := Real.sq_sqrt ha.le
  have ha3 : a^3 = s^6 := by rw [show (6 : ℕ) = 2*3 from rfl, pow_mul, hs2]
  have ha4 : a^4 = s^8 := by rw [show (8 : ℕ) = 2*4 from rfl, pow_mul, hs2]
  have hgrad : P1 / a^3 * (R0*t) = Kgrad / s^5 := by
    dsimp only [Kgrad, t]
    rw [ha3]
    field_simp [hs.ne']
  have hhess : P1 / a^3 * R0 + P2 / a^4 * (R0*t) * (R0*t) = Khess / a^3 := by
    dsimp only [Khess, t]
    rw [ha3, ha4]
    field_simp [hs.ne']
  have hSmooth : ContDiff ℝ ∞ (newtonMassCut c a) :=
    contDiff_infty.mpr (newton_mass_cut_smooth c a)
  obtain ⟨P, hP, hProfile⟩ := newton_mass_profile_jets c ha k 2
  let Q := (k.factorial : ℝ)*P*(max 1 R)^k
  let G := (2:ℝ)^k*Q*R
  let H := (2:ℝ)^k*(Q*R+(2:ℝ)^k*Q*R*R)
  let D := 1 + Q + G + H
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hQD : Q ≤ D := by dsimp only [D]; linarith
  have hGD : G ≤ D := by dsimp only [D]; linarith
  have hHD : H ≤ D := by dsimp only [D]; linarith
  refine ⟨D, hQ.trans_le hQD, fun x hx => ?_⟩
  have hf0 := hFree0 ht hRadius x hx
  have hf := hFree k ht hRadius x hx
  have hVal0 : NewtonJets 0 x (newtonMassCut c a ∘ strongFree) (P0/a^2) := by
    simpa using (hP0 ha (strongFree x)).comp hf0.value
  have hDer0 : NewtonJets 0 x (deriv (newtonMassCut c a) ∘ strongFree) (P1/a^3) := by
    simpa using (hP1 ha (strongFree x)).comp hf0.value
  have hSec0 : NewtonJets 0 x (deriv (deriv (newtonMassCut c a)) ∘ strongFree) (P2/a^4) := by
    simpa [mass_cut_deriv_two] using (hP2 ha (strongFree x)).comp hf0.value
  have hVal : NewtonJets k x (newtonMassCut c a ∘ strongFree) Q := by
    simpa only [iteratedDeriv_zero] using
      (hProfile 0 (by decide) (strongFree x)).comp hf.value
  have hDer : NewtonJets k x (deriv (newtonMassCut c a) ∘ strongFree) Q := by
    simpa only [iteratedDeriv_one] using
      (hProfile 1 (by decide) (strongFree x)).comp hf.value
  have hSec : NewtonJets k x (deriv (deriv (newtonMassCut c a)) ∘ strongFree) Q := by
    simpa only [mass_cut_deriv_two] using
      (hProfile 2 (by decide) (strongFree x)).comp hf.value
  refine ⟨?_, (hf.comp hSmooth hVal hDer hSec).mono hQD hGD hHD⟩
  refine (hf0.comp hSmooth hVal0 hDer0 hSec0).mono ?_ ?_ ?_
  · exact div_le_div_of_nonneg_right h0K (pow_nonneg ha.le _)
  · rw [pow_zero, one_mul, hgrad]
    exact div_le_div_of_nonneg_right hgradK (pow_nonneg hs.le _)
  · simp only [pow_zero, one_mul]
    rw [hhess]
    exact div_le_div_of_nonneg_right hhessK (pow_nonneg ha.le _)

end QG.Scalar.Laboratory
