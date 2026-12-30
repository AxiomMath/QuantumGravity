import QG.Scalar.Fields.Newton.Readings.HighSecondSpin
import QG.Scalar.Fields.Newton.Spin.HighVariation
import QG.Scalar.Fields.Newton.Spin.HighSpinScreen
import QG.Scalar.Fields.Newton.Spin.HighSpinShift
import QG.Scalar.Fields.Newton.Spin.HighSpinDegreeTwo
import QG.Scalar.Fields.Newton.Spin.HighSpinHessian
import QG.Scalar.Fields.Newton.Spin.HighSpinRepresented

/-! Second variation of the two orientations of a physical Wick term,
including its full displacement identity on the joint core. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering
open private newton_spin_product_zero from QG.Scalar.Fields.Newton.Spin.NewtonInputWindow

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

local notation "Core[" c "]" =>
  movingEnergyCore (completedSectors.jointEnergy (Constants.hbar c) 1)

/-- The pure two-spin coefficients and the one-one coefficient
combine to a continuous real Hamiltonian differential. -/
theorem high_spin_pair_hessian (c : Constants) (j m n : ℕ) {u : ℝ} (hu : 0 < u)
    (A : (l k : ℕ) → ℝ → NewtonSpin k →L[ℂ] NewtonSpin l)
    (hA : ∀ l k, Continuous (A l k))
    (T : ℕ → ℕ → ℝ → Module.End ℂ Core[c]) :
    let X := fun (i : ℕ) (x : ValidAmp) => newtonSpinProduct i
      (newton_indicator_amp (trialPhysicalAnnulus_measurable c j 1) (dilate_valid hu x.2))
    let F := fun l k s x y => ⟪X l x, A l k s (X k y)⟫_ℂ
    let Q (s : ℝ) := ∑ p ∈ newtonSpinDegree (m+2) (n+2) 2, T p.1 p.2 s
    (∀ s, ∀ v w, ⟪(Q s v).val,w.val⟫_ℂ = ⟪v.val,(Q s w).val⟫_ℂ) →
    (∀ l k s, ∀ x y : ValidAmp, ∀ v : Core[c], v.val = completedSectors.expVec y.val →
      ⟪completedSectors.expVec x.val,(T l k s v).val⟫_ℂ =
        (u : ℂ)^(l+k) * (F l k s x y + conj (F l k s y x)) * Complex.exp (pairAmp x.val y.val)) →
    ∀ I : Set ℝ, HighHessian c I Q ∧
      ∀ s ∈ I, ∀ (x : Amp) (a : Amp → ℝ),
        (∀ v : ValidAmp, ∀ r : ℝ, a (x + r • v.1) =
          2 * (∑ l ∈ Finset.range ((m+2)+1), ∑ k ∈ Finset.range ((n+2)+1),
            (((r*u:ℝ):ℂ) ^ (l+k)) * F l k s v v).re) →
        HighSecond c x a (Q s) := by
  intro X F Q hSym hColumn I
  let z : ValidAmp := ⟨0,zero_amplitude⟩
  let H (s : ℝ) := A 2 0 s (X 0 z) + (A 0 2 s).adjoint (X 0 z)
  let C (s : ℝ) := A 1 1 s + (A 1 1 s).adjoint
  have hC (s : ℝ) : (C s).adjoint = C s := by
    dsimp only [C]
    rw [map_add, ContinuousLinearMap.adjoint_adjoint,add_comm]
  have hc : Continuous C :=
    (hA 1 1).add (ContinuousLinearMap.adjoint.continuous.comp (hA 1 1))
  have hh : Continuous H := ((hA 2 0).clm_apply continuous_const).add
    ((ContinuousLinearMap.adjoint.continuous.comp (hA 0 2)).clm_apply continuous_const)
  obtain ⟨P,hX,hZ,hP,hCont⟩ := high_spin_screen c j hu
  let Y (s : ℝ) (x : ValidAmp) := (P x).adjoint (H s) + C s (X 1 x)
  have shift (s : ℝ) := high_spin_shift u (X 1) (X 2) P (C s) (H s) (hC s) hX hZ hP
  have hY (x : ℝ → ValidAmp) (hx : ContinuousOn (fun s => ampLp (x s).1) I) :
      ContinuousOn (fun s => Y s (x s)) I := by
    obtain ⟨hP',hX'⟩ := hCont I x hx
    exact ((ContinuousLinearMap.adjoint.continuous.comp_continuousOn hP').clm_apply
      hh.continuousOn).add (hc.continuousOn.clm_apply hX')
  obtain ⟨R,hR,hPair⟩ := high_spin_represented c j hu I Y hY (fun s _ => (shift s).1)
  have hHess (s : ℝ) (hs : s ∈ I) : BroadHessianAt c (R s) (Q s) := by
    intro x _
    have hd := hR.curve (fun _ => x) continuousOn_const
    have eq := high_spin_degree_two c j m n hu (fun l k => A l k s) (fun l k => T l k s)
      (fun l k => hColumn l k s) z
    exact high_spin_hessian c (hSym s) eq x.2 (hd.valid s hs) (hd.weighted s hs)
      ((shift s).2 x (R s x) (hPair s hs x))
  refine ⟨HighHessian.regular hR hHess,?_⟩
  intro s hs x a ha v hv hw
  let w : ValidAmp := ⟨v,hv⟩
  have hPair' := hPair s hs w w
  have hz : X 0 z = X 0 w := newton_spin_product_zero _ _
  dsimp only [Y,H,C] at hPair'
  rw [hz] at hPair'
  have hValue := high_second_spin_pair u v (R s w) (X 0 w) (X 1 w) (X 2 w) (P w) (hP w)
    (A 2 0 s) (A 1 1 s) (A 0 2 s) hPair'
  have slope := high_second_spin_slope m n u (fun l k => F l k s w w)
  have he : (fun r : ℝ => a (x + r • v)) = _ := funext (ha w)
  refine ⟨?_,R s w,hHess s hs w hw,?_⟩
  · rw [he]
    exact slope.1
  · rw [he,hValue]
    exact slope.2

end QG.Scalar.Fields
