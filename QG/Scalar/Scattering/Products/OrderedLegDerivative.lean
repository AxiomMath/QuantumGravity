import QG.Scalar.Scattering.Products.OrderedVertex
import QG.Scalar.Scattering.Products.OrderedGraph

/-! The derivative of the normal symbol is a scalar plus one ordinary
configuration line. A second commutation will therefore be scalar. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition Fields

variable {c : Constants} {H : Hilbert} (A : Shear c) (f : Amp)

set_option maxHeartbeats 550000 in
theorem orderedConfig_symbol (r u v : realFrameSpace) :
    Complex.I * A.symbol (configuration r) u v = (⟪r,u⟫_ℝ : ℂ) - (⟪r,v⟫_ℝ : ℂ) := by
  have hz : A.A (shift (configuration r)) (v-u) (v-u) = 0 := by
    simp only [shift_config, map_zero, zero_apply]
  rw [Shear.symbol, config_pair, config_pair, hz,
    Complex.ofReal_zero, mul_zero, add_zero, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg,
    one_mul]
  exact congrArg (fun a : ℝ => (a : ℂ) - (⟪r,v⟫_ℝ : ℂ)) (real_inner_comm r u)

private theorem direction_product {a b d : ℂ} :
    HasDerivAt (fun t : ℝ => a + t * b + t * (t : ℂ) * d) b 0 := by
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  have hd := ((ht.mul_const b).const_add a).add ((ht.mul ht).mul_const d)
  simp at hd
  exact hd

set_option maxHeartbeats 850000 in
private theorem shift_second (r h v : realFrameSpace) :
    HasDerivAt (fun t : ℝ => (3 / (c.hbar : ℂ)) * (A.A r (v - t • h) (v - t • h) : ℂ))
      (-(⟪orderedLeg A r h,v⟫_ℝ : ℂ)) 0 := by
  let q := (3 / (c.hbar : ℂ))
  have he (t : ℝ) :
      A.A r (v - t • h) (v - t • h) =
        A.A r v v - t * A.A r h v - t * A.A r h v + t*t*A.A r h h := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, A.swap₂ r v h]
    ring
  have eq : (fun t : ℝ => (3 / (c.hbar : ℂ)) * (A.A r (v - t • h) (v - t • h) : ℂ)) =
      (fun t : ℝ => q * A.A r v v + t * (-(⟪orderedLeg A r h,v⟫_ℝ : ℂ)) +
        t * (t : ℂ) * (q * A.A r h h)) := by
    funext t
    have hV := congrArg Complex.ofReal (he t)
    have hR := congrArg Complex.ofReal (orderedLeg_inner A r h v)
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] at hV
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat] at hR
    rw [hV, hR]
    unfold q
    ring
  rw [eq]
  exact direction_product

set_option maxHeartbeats 500000 in
theorem orderedLine_symbol_deriv (hf : Amplitude f) (h u v : realFrameSpace) :
    HasDerivAt (fun t : ℝ => Complex.I * A.symbol f (u+t • h) v)
      (pairAmp (configuration h) f + Complex.I *
        (Complex.I * A.symbol (configuration (orderedLeg A (shift f) h)) u v)) 0 := by
  have hpair (t : ℝ) : pairAmp (configuration (u + t • h)) f =
      pairAmp (configuration u) f + t * pairAmp (configuration h) f := by
    rw [realFrame_pair_congr ((config_add _ _).trans
      (Filter.EventuallyEq.rfl.add (config_smul t h))) Filter.EventuallyEq.rfl]
    rw [pair_add_left (config_valid u) (amplitude_smul (t : ℂ) (config_valid h)) hf,
      pair_smul_left, Complex.conj_ofReal]
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  have hd := ((ht.mul_const (pairAmp (configuration h) f)).const_add
    (pairAmp (configuration u) f)).sub_const (pairAmp f (configuration v))
  have hq := shift_second A (shift f) h (v-u)
  rw [orderedConfig_symbol]
  simp only [Shear.symbol, hpair, ← sub_sub]
  convert ((hd.const_mul (-Complex.I)).add hq).const_mul Complex.I using 1
  rw [inner_sub_right, Complex.ofReal_sub, one_mul, mul_add, ← mul_assoc, mul_neg,
    Complex.I_mul_I, neg_neg, one_mul]
  ring

theorem orderedCount_expansion (S : Sectors H) :
    OrderedExpansion S (orderedCount S) (fun _ _ => 1) where
  input n v := by rw [orderedCount_count, ite_eq_left rfl]
  output n v := orderedLow_of_count S (Nat.le_add_right n 2)
    (by rw [orderedCount_count, ite_eq_left rfl])
  series v := ⟨_, wickVertexDyadic_numberSector_sum S _, fun u => by
    rw [S.coherent_pair (config_valid _) (config_valid _), config_pair, one_mul]⟩

end QG.Scalar.Scattering
