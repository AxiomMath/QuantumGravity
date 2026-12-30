import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSoftShell
import QG.Scalar.Scattering.AnnularFrames.FittedTargetSymmetry
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Exact spatial and returning symmetries of the canonical soft multiplier. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical ComplexConjugate Polynomial Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion Canonical.CellFrame Canonical.RadialDelay QG.Scalar.Binding
open BindingSourceRotation (spinMix wave_boost_rest)
open private fittedEnergy_rotate fittedLegEnergy_rotate fittedWeightedEnergy_rotate fittedVectorV_rotate
  from QG.Scalar.Scattering.AnnularFrames.FittedTargetSymmetry
open private softAverage from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

private theorem trialSoftMultiplierWeight_rotate {c : Constants} {W : Windows} {F : Profiles}
    {a start : ℝ} {i n : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell n) :
    trialSoftMultiplierWeight c W F a start i (R ∘ k) =
      trialSoftMultiplierWeight c W F a start i k := by
  simp only [trialSoftMultiplierWeight, dyadRegion, windowSet, carrier, fastLegs,
    U, D, V, softAverage, mem_ofPred_eq, Function.comp_apply, fittedEnergy_rotate,
    fittedLegEnergy_rotate, fittedWeightedEnergy_rotate, fittedVectorV_rotate, R.norm_map]

/-- Arbitrary physical joint-charge cuts commute with the actual multiplier. -/
theorem trialSoftMultiplier_charge {c : Constants} (x : Realized c) {M : UpperMesh}
    (d : Design c M) (F : Profiles) {a : ℝ} (ha : 0 < a) (start : ℝ) (i : ℕ)
    {B : Set Four} (hB : MeasurableSet B) :
    Commute (trialSoftMultiplier x d F a start i) (x.F.charge.P B) := by
  apply ContinuousLinearMap.ext
  intro v
  let L := trialSoftMultiplier x d F a start i
  change L (x.F.charge.P B v) = x.F.charge.P B (L v)
  apply wave_extensionality x.F
  intro n
  filter_upwards [trialSoftMultiplier_wave x d F ha start i n (x.F.charge.P B v),
    trialSoftMultiplier_wave x d F ha start i n v, x.F.particles B hB n v,
    x.F.particles B hB n (L v)] with k hp hv h₁ h₂
  rw [hp, h₁, h₂, hv]
  split
  · rfl
  · simp

/-- The literal multiplier commutes with spatial charges, rotations, scalar
parity and the physical returning conjugation. -/
theorem trialSoftMultiplier_equivariant {c : Constants} (x : Realized c) {M : UpperMesh}
    (d : Design c M) (F : Profiles) {a : ℝ} (ha : 0 < a) (start : ℝ) (i : ℕ) :
    Canonical.CellFrame.spatiallyEquivariant x (trialSoftMultiplier x d F a start i) := by
  let L := trialSoftMultiplier x d F a start i
  have hL := trialSoftMultiplier_wave x d F ha start i
  refine ⟨fun _ h => trialSoftMultiplier_charge x d F ha start i (h.preimage measurable_snd), ?_, ?_, ?_⟩
  · intro A hA
    apply ContinuousLinearMap.ext
    intro v
    change L (x.F.boost A v) = x.F.boost A (L v)
    apply wave_extensionality x.F
    intro n
    let R := (vacancyLorentzRotation A hA).val
    let J := vacancyShellIsometry R.symm n
    have hJ := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving
    filter_upwards [hL n (x.F.boost A v), wave_boost_rest x.F A hA n v,
      wave_boost_rest x.F A hA n (L v), hJ.ae (hL n v)] with k hw hv hLv hpre
    rw [hw, funext hLv, funext hv]
    change _ = spinMix R (x.F.wave n (L v) (J k))
    change x.F.wave n (L v) (J k) = _ at hpre
    rw [hpre]
    change _ = spinMix R ((_ : ℂ) • x.F.wave n v (J k))
    have ht := trialSoftMultiplierWeight_rotate (c := c) (W := d.windows) (F := F)
      (a := a) (start := start) (i := i) R.symm k
    change trialSoftMultiplierWeight c d.windows F a start i (J k) = _ at ht
    rw [ht]
    funext σ
    simp only [spinMix, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · apply ContinuousLinearMap.ext
    intro v
    let U := x.θ.boundary.symmetry.sign
    change L (U v) = U (L v)
    apply wave_extensionality x.F
    intro n
    filter_upwards [hL n (U v), hL n v, RowSign.wave_sign x.θ.boundary.symmetry n v,
      RowSign.wave_sign x.θ.boundary.symmetry n (L v)] with k h₁ h₂ h₃ h₄
    funext σ
    rw [h₁, h₄ σ, h₂]
    have hsign : x.F.wave n (U v) k σ = RowSign.weight σ * x.F.wave n v k σ := h₃ σ
    simp only [Pi.smul_apply, smul_eq_mul, hsign]
    ring
  · intro v
    let J := x.θ.boundary.symmetry
    apply wave_extensionality x.F
    intro n
    have hneg : MeasurePreserving (Neg.neg : Shell n → Shell n) volume volume :=
      volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
        (fun _ => Measure.measurePreserving_neg _)
    filter_upwards [hL n (J.mate v), hneg.quasiMeasurePreserving.ae (hL n v),
      vacancyFock_wave_mate x.F J v n, vacancyFock_wave_mate x.F J (L v) n]
      with k h₁ h₂ h₃ h₄
    rw [h₁, h₃, h₄]
    funext σ
    change (_ : ℂ) * conj (x.F.wave n v (-k) σ) = conj (x.F.wave n (L v) (-k) σ)
    change x.F.wave n (L v) (-k) = _ at h₂
    rw [h₂]
    have ht := trialSoftMultiplierWeight_rotate (c := c) (W := d.windows) (F := F)
      (a := a) (start := start) (i := i) (LinearIsometryEquiv.neg ℝ) k
    change trialSoftMultiplierWeight c d.windows F a start i (-k) = _ at ht
    simp only [ht, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]

/-- The same bounded linear symmetries pass through both multipliers and
the polynomial in the compressed Wick row. -/
private theorem saturatedShell_commutes {H : Hilbert} (p : ℝ[X]) (r ε : ℝ)
    {N L B : Op H} (hN : IsSelfAdjoint N) (hNB : Commute N B) (hLB : Commute L B) :
    Commute (trialSaturatedSoftShell p r ε N L) B := by
  have hp : Commute (Polynomial.aeval N p) B := by
    rw [← cfc_polynomial p N hN]
    exact hNB.cfc_real p.eval
  exact ((hLB.mul_left hp).mul_left hLB).smul_left _

/-- Every physical charge cut preserved by the compressed Wick row is
preserved by the saturated sandwich. -/
theorem trialSoftShell_charge {c : Constants} (x : Realized c) {M : UpperMesh}
    (d : Design c M) {a : ℝ} {m : ℕ} (A : Canonical.CellRegion.Data x d.windows a m)
    (i : ℕ) (p : ℝ[X]) {N : Op x.H} (hN : IsSelfAdjoint N)
    {B : Set Four} (hB : MeasurableSet B) (hNB : Commute N (x.F.charge.P B)) :
    Commute (trialSoftShell x d A i p N) (x.F.charge.P B) :=
  saturatedShell_commutes p _ _ hN hNB
    (trialSoftMultiplier_charge x d A.profiles A.a_pos A.carrierStart i hB)

private theorem trialMate_real_smul {c : Constants} (x : Realized c) (b : ℝ) (v : x.H.E) :
    x.θ.boundary.symmetry.mate ((b : ℂ) • v) = (b : ℂ) • x.θ.boundary.symmetry.mate v := by
  have h := (RowMate.mateOp x.θ.boundary.symmetry).map_smulₛₗ (b : ℂ) v
  change x.θ.boundary.symmetry.mate ((b : ℂ) • v) =
    conj (b : ℂ) • x.θ.boundary.symmetry.mate v at h
  rwa [Complex.conj_ofReal] at h

private theorem trialPolynomial_mate {c : Constants} (x : Realized c)
    {N : Op x.H}
    (hN : ∀ v, N (x.θ.boundary.symmetry.mate v) = x.θ.boundary.symmetry.mate (N v))
    (p : ℝ[X]) (v : x.H.E) :
    Polynomial.aeval N p (x.θ.boundary.symmetry.mate v) =
      x.θ.boundary.symmetry.mate (Polynomial.aeval N p v) := by
  let J := x.θ.boundary.symmetry
  have hpow (n : ℕ) : ∀ u, (N ^ n) (J.mate u) = J.mate ((N ^ n) u) := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro u
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hN]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hm (u w : x.H.E) : J.mate (u + w) = J.mate u + J.mate w :=
      (RowMate.mateOp J).map_add u w
    rw [map_add, add_apply, add_apply, hm, hp, hq]
  | monomial n b =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    change (b : ℂ) • (N ^ n) (J.mate v) = J.mate ((b : ℂ) • (N ^ n) v)
    rw [hpow, trialMate_real_smul x]

/-- Spatial cuts, rest rotations, scalar parity and returning conjugation
reduce the saturated shell when they reduce the compressed Wick row. -/
theorem trialSoftShell_equivariant {c : Constants} (x : Realized c) {M : UpperMesh}
    (d : Design c M) {a : ℝ} {m : ℕ} (A : Canonical.CellRegion.Data x d.windows a m)
    (i : ℕ) (p : ℝ[X]) {N : Op x.H} (hN : IsSelfAdjoint N)
    (hrow : spatiallyEquivariant x N) :
    spatiallyEquivariant x (trialSoftShell x d A i p N) := by
  obtain ⟨hspace, hrot, hsign, hmate⟩ :=
    trialSoftMultiplier_equivariant x d A.profiles A.a_pos A.carrierStart i
  refine ⟨fun B hB => saturatedShell_commutes p _ _ hN (hrow.1 B hB) (hspace B hB),
    fun g hg => saturatedShell_commutes p _ _ hN (hrow.2.1 g hg) (hrot g hg),
    saturatedShell_commutes p _ _ hN hrow.2.2.1 hsign, ?_⟩
  intro v
  simp only [trialSoftShell, trialSaturatedSoftShell, smul_apply, mul_apply_eq_comp,
    hmate, trialPolynomial_mate x hrow.2.2.2, trialMate_real_smul x]

/-- The rounded coarse decision for the saturated shell family has both free
end limits. Only the compressed Wick rows supply the spatial reduction and
dispersion inputs used by this statement. -/
theorem coarseRoundedSoftShellTrialCut_free {c : Constants} (x : Realized c)
    {M : UpperMesh} (d : Design c M) {a : ℝ} {m : ℕ}
    (A : Canonical.CellRegion.Data x d.windows a m) (p : ℕ → ℝ[X]) (N : ℕ → Op x.H)
    {ζ : ℝ} (D : TrialShellBounds x.F.energy
      (fun i => if m ≤ i then trialSoftShell x d A i (p i) (N i) else 0) (c.mass * a) ζ)
    {b : ℝ} (hb : 0 < b) (s : ℝ)
    (hN : ∀ i, IsSelfAdjoint (N i))
    (hspace : ∀ i, Commute (N i) (coarseSpatialCut x b))
    (hdisp : ∀ i, decaysOnFree x (N i)) (hp0 : ∀ i, (p i).eval 0 = 0)
    (out : Bool) (v : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x
      (coarseRoundedTrialCut x hb (D.compression_selfAdjoint (32*b)) s) t v)
      (times out) (𝓝 (x.F.energy.P (Iio b) v)) := by
  apply coarseRoundedShellTrialCut_free x D hb s _ _ out v
  · intro i
    split_ifs
    · exact trialSoftShell_charge x d A i (p i) (hN i)
        (measurableSet_lt measurable_snd.norm measurable_const) (hspace i)
    · exact Commute.zero_left _
  · intro i
    split_ifs
    · exact trialSaturatedSoftShell_decaysOnFree x (p i) (hp0 i) _ _ (N i) _ (hdisp i)
        (trialSoftMultiplier_free x d A.profiles A.a_pos A.carrierStart i)
    · intro out v
      simpa only [zero_apply] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : x.H.E)) _ _)

end QG.Scalar.Scattering
