import QG.Scalar.Geometry.CalibrationNative.PhysicalFractionNumberPhase

/-! Uniform graph estimates from norm derivatives of the number conjugation orbit. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Geometry.PhysicalNumberOrbitGraph
open ScalarModel Recognition QG.Spectral
open PhysicalFractionNumberPhase
open private number_nonnegative from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow

variable {H : Hilbert}

def conjugate (U : Unitary H H) (B : Op H) : Op H :=
  U.toContinuousLinearEquiv.toContinuousLinearMap * B *
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem conjugate_graph_one {S : Spectrum H} {U : ℝ → Unitary H H} (hU : Stone S U)
    {B C : Op H} (hOrbit : HasDerivAt (fun t => conjugate (U t) B) C 0)
    {v w : H.E} (h : Graph (S.power 1) v w) :
    Graph (S.power 1) (B v) (B w - Complex.I • C v) := by
  have hZero (x : H.E) : U 0 x = x := by
    rw [hU.1]
    change S.bounded (wave 0) x = x
    rw [waveZero, boundedOne]
  have hInv (x : H.E) : (U 0).symm x = x := by
    apply (U 0).injective
    rw [(U 0).apply_symm_apply, hZero]
  have hw : Graph S.operator v (w-v) :=
    (powerOne S _ _).mp (by simpa only [sub_add_cancel] using h)
  let L := ContinuousLinearMap.restrictScalarsL ℂ H.E H.E ℝ ℝ
  have hd := L.hasFDerivAt.comp_hasDerivAt 0 hOrbit
  have hd' := hd.clm_apply ((hU.2 _ _).mpr hw)
  have hFun (t : ℝ) : L (conjugate (U t) B) (U t v) = U t (B v) := by
    change U t (B ((U t).symm (U t v))) = _
    rw [(U t).symm_apply_apply]
  have hVal : L C (U 0 v) + L (conjugate (U 0) B) (Complex.I • (w-v)) =
      Complex.I • (B (w-v) - Complex.I • C v) := by
    change C (U 0 v) + U 0 (B ((U 0).symm (Complex.I • (w-v)))) = _
    rw [hZero, hZero, hInv, map_smul, smul_sub, smul_smul,
      Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
  change HasDerivAt (fun t => L (conjugate (U t) B) (U t v))
    (L C (U 0 v) + L (conjugate (U 0) B) (Complex.I • (w-v))) 0 at hd'
  rw [hVal, funext hFun] at hd'
  have hG := (hU.2 _ _).mp hd'
  apply (powerOne S _ _).mpr at hG
  rwa [map_sub, sub_right_comm, sub_add_cancel] at hG

/-- Successive bounded number commutators give a bound of the same graph
order. The factor depending on the order is independent of every parameter
appearing in the bounds for the orbit derivatives. -/
theorem graph_of_conjugation_derivatives {S : Spectrum H} (hS : S.nonnegative)
    {U : ℝ → Unitary H H} (hU : Stone S U) (m : ℕ)
    {B : ℕ → Op H} {C : ℝ}
    (hNorm : ∀ j ≤ m, ‖B j‖ ≤ C)
    (hOrbit : ∀ j < m, HasDerivAt (fun t => conjugate (U t) (B j)) (B (j+1)) 0)
    {v z : H.E} (h : Graph (S.power m) v z) :
    S.graphBound m (B 0 v) ((2 : ℝ)^m * C * ‖z‖) := by
  induction m generalizing B v z with
  | zero =>
    have hv : v = z := (powerZero S v z).mp (by simpa only [Nat.cast_zero] using h)
    refine ⟨B 0 v, ?_, ?_⟩
    · simpa only [Nat.cast_zero] using (powerZero S _ _).mpr rfl
    · simpa only [pow_zero, one_mul, ← hv] using
        (B 0).le_of_opNorm_le (hNorm 0 le_rfl) v
  | succ m ih =>
    have hC : 0 ≤ C := (norm_nonneg _).trans (hNorm 0 (Nat.zero_le _))
    have hSum : Graph (S.power (1 + m)) v z := by
      simpa only [Nat.cast_succ, add_comm] using h
    obtain ⟨v₁, hv₁, hTail⟩ := (powerAdd hS 1 (Nat.cast_nonneg m) v z).mp hSum
    obtain ⟨vₘ, hvₘ, hV⟩ := powerMono hS (show (m : ℝ) ≤ m+1 by linarith)
      (by simpa only [Nat.cast_succ] using h)
    have hFirst := conjugate_graph_one hU (hOrbit 0 (Nat.zero_lt_succ _)) hv₁
    obtain ⟨y₀, hy₀, hY₀⟩ := ih (B := B)
      (fun j hj => hNorm j (hj.trans (Nat.le_succ _)))
      (fun j hj => hOrbit j (hj.trans (Nat.lt_succ_self _))) hTail
    obtain ⟨y₁, hy₁, hY₁⟩ := ih (B := fun j => B (j+1))
      (fun j hj => hNorm (j+1) (Nat.succ_le_succ hj))
      (fun j hj => hOrbit (j+1) (Nat.succ_lt_succ hj)) hvₘ
    have hOut : Graph (S.power m) (B 0 v₁ - Complex.I • B 1 v) (y₀ - Complex.I • y₁) := by
      apply graphMem.mpr
      exact (S.power m).graph.sub_mem (graphMem.mp hy₀)
        ((S.power m).graph.smul_mem Complex.I (graphMem.mp hy₁))
    refine ⟨y₀ - Complex.I • y₁, ?_, ?_⟩
    · simpa only [Nat.cast_succ, add_comm] using (powerProduct hS hFirst m _).mp hOut
    · calc
        ‖y₀ - Complex.I • y₁‖ ≤ ‖y₀‖ + ‖Complex.I • y₁‖ := norm_sub_le _ _
        _ ≤ 2^m * C * ‖z‖ + 2^m * C * ‖z‖ := by
          rw [norm_smul, Complex.norm_I, one_mul]
          exact add_le_add hY₀ (hY₁.trans (mul_le_mul_of_nonneg_left hV (by positivity)))
        _ = _ := by rw [pow_succ]; ring

/-- Apply the domain estimate to the installed number spectrum. -/
theorem physical_number_graph_of_orbit_derivatives {hbar : ℝ} (F : Fock H hbar) (m : ℕ)
    {B : ℕ → Op H} {C : ℝ}
    (hNorm : ∀ j ≤ m, ‖B j‖ ≤ C)
    (hOrbit : ∀ j < m, HasDerivAt (fun t => conjugate (numberPhase F t) (B j)) (B (j+1)) 0)
    {v z : H.E} (h : Graph (F.number.power m) v z) :
    F.number.graphBound m (B 0 v) ((2 : ℝ)^m * C * ‖z‖) := by
  have hU : Stone F.number (numberPhase F) := stoneOfGroup F.number fun _ _ => rfl
  exact graph_of_conjugation_derivatives (number_nonnegative F) hU m hNorm hOrbit h

end QG.Scalar.Geometry.PhysicalNumberOrbitGraph
