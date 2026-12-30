import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivatePulse
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPulseComparison

/-! The logical exchange and its exact path on the two input registers. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Interval

namespace QG.Scalar.Binding.PrivateLogical

open QG.ScalarModel QG.Recognition QG.Spectral QG.Canonical.Exchange
open ReceiptPulsePath ReceiptPulseComparison ReceiptPulseEnvelope

private abbrev registerBasis (d : ℕ) :=
  EuclideanSpace.basisFun (Fin d × Fin d) ℂ

/-- The unitary that exchanges the two register letters. -/
def swap (d : ℕ) : Unitary (ExchangeRegister d) (ExchangeRegister d) :=
  (registerBasis d).equiv (registerBasis d) (Equiv.prodComm (Fin d) (Fin d))

theorem swap_ket {d : ℕ} (i j : Fin d) :
    swap d (ket (i,j)) = ket (j,i) :=
  OrthonormalBasis.equiv_apply_basis _ _ _ _

theorem swap_involutive (d : ℕ) : Function.Involutive (swap d) := by
  have he : (swap d).symm = swap d := by
    unfold swap
    rw [OrthonormalBasis.equiv_symm]
    rfl
  intro v
  calc
    swap d (swap d v) = (swap d).symm (swap d v) :=
      congrArg (fun U : Unitary (ExchangeRegister d) (ExchangeRegister d) => U (swap d v)) he.symm
    _ = v := (swap d).symm_apply_apply v

/-- The free flight cancels the entrance advance after exchanging letters. -/
theorem exit_eq_free_entrance {c : Constants} (x : Realized c) {d : ℕ} {K : Hilbert}
    (J : Split x.H (Dits d) K) (V : Iso (Dits d) x.H) (v : (ExchangeRegister d).E) :
    let P := PrivatePulse.apparatus x J
    let a := PrivatePulse.letterIso x J
    exit P V a v = P.free c.length (entrance P V a (swap d v)) := by
  let P := PrivatePulse.apparatus x J
  let a := PrivatePulse.letterIso x J
  let A := (exit P V a).toContinuousLinearMap
  let B := (P.free c.length).toLinearIsometry.toContinuousLinearMap ∘L
    (entrance P V a).toContinuousLinearMap ∘L (swap d).toLinearIsometry.toContinuousLinearMap
  have he : A = B := by
    apply onTotal (basisTotal (registerBasis d).toHilbertBasis)
    rintro ⟨i, j⟩
    rw [OrthonormalBasis.coe_toHilbertBasis]
    change exit P V a (ket (i,j)) = P.free c.length (entrance P V a (swap d (ket (i,j))))
    rw [exit_ket, swap_ket, entrance_ket]
    change J.pair (V (ket j)) (ket i) =
      (PrivatePulse.apparatus x J).free c.length (J.pair (BH.elapsed x (-1) (V (ket j))) (ket i))
    rw [PrivatePulse.apparatus_action]
    have hflight (u : x.H.E) : x.wait c.length (BH.elapsed x (-1) u) = u := by
      change x.D.S.act (.wait c.length) (x.D.S.act (.wait (c.length * (-1))) u) = u
      rw [x.D.S.wait_add, show c.length + c.length * (-1) = 0 by ring,
        x.D.wait, forwardWave, neg_zero, zero_div, waveZero, boundedOne]
    rw [hflight]
  exact DFunLike.congr_fun he v

/-- The logical generator puts the phase `π` on the negative swap eigenspace. -/
def generator (d : ℕ) : Op (ExchangeRegister d) :=
  Real.pi • negativePart (swap d)

theorem generator_norm_le (d : ℕ) : ‖generator d‖ ≤ Real.pi := by
  rw [generator, norm_smul, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
  exact mul_le_of_le_one_right Real.pi_pos.le
    (negativePart_projection (swap d) (swap_involutive d)).norm_le

theorem generator_selfAdjoint (d : ℕ) : IsSelfAdjoint (generator d) := by
  have h := (negativePart_projection (swap d) (swap_involutive d)).isSelfAdjoint
  simp [generator, IsSelfAdjoint, star_smul, h.star_eq]

/-- The ideal logical evolution under the same normalized pulse envelope. -/
def path (c : Constants) (d : ℕ) (v : (ExchangeRegister d).E) (t : ℝ) :
    (ExchangeRegister d).E :=
  isolated (swap d) (envelope (1 / c.length) 0) 0 v t

/-- At each time the ideal path is complex-linear on the full input register. -/
def pathLinear (c : Constants) (d : ℕ) (t : ℝ) :
    (ExchangeRegister d).E →ₗ[ℂ] (ExchangeRegister d).E where
  toFun v := path c d v t
  map_add' v w := by
    simp only [path, isolated, angleColumn, column, map_add, smul_add]
    abel
  map_smul' z v := by
    simp only [path, isolated, angleColumn, column, RingHom.id_apply, map_smul, smul_add,
      smul_smul]
    simp only [mul_comm z]

theorem pathLinear_apply (c : Constants) (d : ℕ) (t : ℝ) (v : (ExchangeRegister d).E) :
    pathLinear c d t v = path c d v t := rfl

private theorem generator_swap (d : ℕ) (v : (ExchangeRegister d).E) :
    generator d (swap d v) = swap d (generator d v) := by
  change Real.pi • ((1 / 2 : ℂ) • (swap d v - swap d (swap d v))) =
    swap d (Real.pi • ((1 / 2 : ℂ) • (v - swap d v)))
  simp only [← Complex.coe_smul, map_smul, map_sub]

theorem generator_path (c : Constants) (d : ℕ) (v : (ExchangeRegister d).E) (t : ℝ) :
    generator d (path c d v t) = path c d (generator d v) t := by
  simp only [path, isolated, angleColumn, column, map_add, map_smul]
  rw [generator_swap d v]

theorem path_norm (c : Constants) (d : ℕ) (v : (ExchangeRegister d).E) (t : ℝ) :
    ‖path c d v t‖ = ‖v‖ := by
  let P := negativePart (swap d)
  let q := wave (-Real.pi) (∫ s in 0..t, envelope (1 / c.length) 0 s)
  have hP := negativePart_projection (swap d) (swap_involutive d)
  have hPP : P (P v) = P v := DFunLike.congr_fun hP.isIdempotentElem.eq v
  have ho : ⟪v - P v, P v⟫_ℂ = 0 := by
    rw [← P.adjoint_inner_left, hP.isSelfAdjoint.adjoint_eq, map_sub, hPP, sub_self, inner_zero_left]
  have hq : ‖q‖ = 1 := waveNorm _ _
  have hcolumn : path c d v t = (v - P v) + q • P v := by
    change ((1 + q) / 2) • v + ((1 - q) / 2) • swap d v =
      v - (1 / 2 : ℂ) • (v - swap d v) + q • ((1 / 2 : ℂ) • (v - swap d v))
    module
  have hdecomp : (v - P v) + P v = v := sub_add_cancel _ _
  have hqo : ⟪v - P v, q • P v⟫_ℂ = 0 := by rw [inner_smul_right, ho, mul_zero]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hcolumn, pow_two, pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hqo,
    norm_smul, hq, one_mul, ← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho,
    hdecomp]

theorem path_hasDerivAt (c : Constants) (d : ℕ) (v : (ExchangeRegister d).E) (t : ℝ) :
    HasDerivAt (path c d v) ((-Complex.I * ↑(envelope (1 / c.length) 0 t)) •
      generator d (path c d v t)) t := by
  let b := envelope (1 / c.length) 0
  have hb : Continuous b := (envelope_smooth (1 / c.length) 0 1).continuous
  have hA := intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 t)
    (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt
  have h := angleColumn_hasDerivAt (swap d) (swap_involutive d) hA v
  change HasDerivAt (path c d v)
    ((-Complex.I * (Real.pi * b t : ℝ)) • negativePart (swap d) (path c d v t)) t at h
  convert h using 1
  rw [generator, smul_apply, ← Complex.coe_smul, smul_smul]
  congr 1
  change -Complex.I * (b t : ℂ) * (Real.pi : ℂ) = -Complex.I * (Real.pi * b t : ℝ)
  push_cast
  ring

theorem path_start (c : Constants) (d : ℕ) (v : (ExchangeRegister d).E) :
    path c d v 0 = v :=
  isolated_start (swap d) _ 0 v

theorem path_end (c : Constants) (d : ℕ) (v : (ExchangeRegister d).E) :
    path c d v c.length = swap d v :=
  isolated_end (swap d) (PrivatePulse.envelope_integral c) v

end QG.Scalar.Binding.PrivateLogical
