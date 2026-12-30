import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadProfileGraph
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadPowers
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileProductError

/-! The remainder on a growing energy ball uses the graph of the dilated
input. The spectral product and the original polynomial act before dilation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

theorem broad_profile_product (c : Constants) {R : ℝ} (hR : 1 ≤ R)
    (A B : Spectral completedHilbert ℝ) (U : Unitary completedHilbert completedHilbert)
    (χ ψ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    (hX : ∀ q, |χ q| ≤ 1) (hY : ∀ q, |ψ q| ≤ 1)
    (a b : ℝ) {M price : ℝ} (hM : 0 ≤ M) (hp : price ∈ Icc (0:ℝ) 1)
    (hDer : ∀ i ≤ 12, ∀ q,
      ‖iteratedDeriv i χ q‖ ≤ M ∧ ‖iteratedDeriv i ψ q‖ ≤ M)
    (K J : Module.End ℂ (movingEnergyCore (completedSectors.fock c.hbar).energy))
    (hK : ∀ i : ℕ, ∀ v : movingEnergyCore (completedSectors.fock c.hbar).energy,
      Graph (A.mult ((fun q : ℝ => ((q-a:ℝ):ℂ))^i)) (U v.1) (U ((K^i) v).1))
    (hJ : ∀ i : ℕ, ∀ v : movingEnergyCore (completedSectors.fock c.hbar).energy,
      Graph (B.mult ((fun q : ℝ => ((q-b:ℝ):ℂ))^i)) (U v.1) (U ((J^i) v).1)) :
    let E := (completedSectors.fock c.hbar).energy
    let e := broadCoreScale c hR
    let C := e.conjAlgEquiv ℂ
    (∀ m i, m+2*i ≤ 46 → movingCoreBound ((C K)^i) m (m+2*i) (price^i)) →
    (∀ m i, m+2*i ≤ 46 → movingCoreBound ((C J)^i) m (m+2*i) (price^i)) →
    ∀ v : movingEnergyCore E,
      let X := A.bounded (fun q => (χ q : ℂ))
      let Y := B.bounded (fun q => (ψ q : ℂ))
      let P := newtonProfilePolynomial χ a 11 K
      let Q := newtonProfilePolynomial ψ b 11 J
      ‖X (Y (U v.1)) - U ((P*Q) v).1‖ ≤
        M*(1+12*M)*price^12 * ‖movingCorePower E 46 (e v)‖ := by
  intro E e C hLeft hRight v X Y P Q
  let V := (completedSectors.scaling R).symm.trans U
  have hE : E.nonnegative := (completedSectors.energyScale c.quantum).nonnegative
  have res := newton_profile_product_error hE A B V χ ψ hχ hψ hX hY a b 11 hM hp hDer
    (C K) (C J) (broad_profile_power_scale c hR U A a K hK)
    (broad_profile_power_scale c hR U B b J hJ)
    (hLeft 0 12 (by decide)) (hRight 0 12 (by decide))
    (fun i hi => hRight 24 i (by omega)) (e v)
  have hInput : V (e v).1 = U v.1 := by
    change U ((completedSectors.scaling R).symm (completedSectors.scaling R v.1)) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hProd : C (P*Q) = newtonProfilePolynomial χ a 11 (C K) *
      newtonProfilePolynomial ψ b 11 (C J) := by
    simp only [P,Q,newtonProfilePolynomial,map_mul,map_sum,map_pow,map_smul]
  have hOutput : V (C (P*Q) (e v)).1 = U ((P*Q) v).1 :=
    broad_profile_apply_scale c hR U _ _
  dsimp only at res
  rw [hInput, ← hProd, hOutput, Nat.cast_ofNat, show (11:ℝ)+1 = 12 by norm_num] at res
  exact res

end QG.Scalar.Dynamics.Radiation
