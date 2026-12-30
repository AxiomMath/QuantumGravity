import QG.Scalar.Scattering.Products.OrderedLower
import QG.Scalar.Scattering.Products.OrderedDifferentiate
import QG.Scalar.Scattering.Products.OrderedLegDerivative

/-! Commuting a single ordinary annihilator through a cut mark. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open private config_total from QG.Boson.Removal.Extension

variable {H : Hilbert} {S : Sectors H} {X Y : ℕ → Op H}
  {σ τ : realFrameSpace → realFrameSpace → ℂ}

theorem OrderedExpansion.lower (hx : OrderedExpansion S X σ) (hy : OrderedExpansion S Y τ)
    (h : realFrameSpace)
    (hd : ∀ u v : realFrameSpace, HasDerivAt (fun t : ℝ => σ (u+t • h) v) (τ u v) 0)
    {m N : ℕ} (hm : m+2 ≤ N) {z : H.E} (hz : z ∈ orderedLow S m) :
    orderedLower S N h (orderedAct X N z) =
      orderedAct X N (orderedLower S N h z) + orderedAct Y N z := by
  let L := orderedLower S N h
  let D := orderedAct X N
  let B := orderedAct Y N
  change (L.comp D) z = (D.comp L + B) z
  apply orderedLow_ext S _ _ _ hz
  intro n hn v
  have hn' : n ≤ N := by omega
  apply eqByTotal (config_total S)
  intro u
  obtain ⟨w, hw, hp⟩ := orderedTangent S u h
  have hlow := orderedLow_mono S (show n+2 ≤ N by omega)
    (hx.output n (S.expVec (configuration v)))
  have he := hx.differentiate hy h hd u v hw n
  unfold L D B
  rw [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.comp_apply, hx.act_power hn',
    orderedLower_pair S u h hp hlow, inner_add_right, hy.act_power hn', he, add_comm]
  congr 1
  cases n with
  | zero => rw [orderedPower_zero, orderedLower_vac, map_zero, inner_zero_right,
      ite_eq_right (by decide : ¬(1 ≤ (0 : ℕ))), inner_zero_right, mul_zero]
  | succ k =>
    have hk : k ≤ N := by omega
    rw [orderedLower_power S hk, map_smul, hx.act_power hk, inner_smul_right,
      ite_eq_left (show 1 ≤ k+1 by omega), Nat.add_sub_cancel]

theorem OrderedExpansion.lower_line {c : Constants} {A : Shear c} {g : Amp}
    (hx : OrderedExpansion S X (fun u v => Complex.I * A.symbol g u v))
    (hg : Amplitude g) (h : realFrameSpace)
    (hy : OrderedExpansion S Y (fun u v =>
      Complex.I * A.symbol (configuration (orderedLeg A (shift g) h)) u v))
    {m N : ℕ} (hm : m+2 ≤ N) {z : H.E} (hz : z ∈ orderedLow S m) :
    orderedLower S N h (orderedAct X N z) =
      orderedAct X N (orderedLower S N h z) +
        (pairAmp (configuration h) g • z + Complex.I • orderedAct Y N z) := by
  let a := pairAmp (configuration h) g
  have hc := ((orderedCount_expansion S).smul a).add (hy.smul Complex.I)
  simp only [mul_one] at hc
  have hact := hx.lower hc h (orderedLine_symbol_deriv A g hg h) hm hz
  have he : orderedAct (orderedCount S) N z = z := by
    rw [orderedAct, sum_apply]
    exact orderedLow_sum S (orderedLow_mono S (show m ≤ N by omega) hz)
  rw [hact, orderedAct_add, orderedAct_smul, orderedAct_smul, add_apply, smul_apply,
    smul_apply, he]

end QG.Scalar.Scattering
