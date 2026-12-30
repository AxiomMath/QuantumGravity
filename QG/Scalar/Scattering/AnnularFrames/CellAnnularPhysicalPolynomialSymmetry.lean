import QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalPolynomialSpan
import QG.Scalar.Scattering.AnnularFrames.CellAnnularPolynomialSubstitution
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation
import QG.Boson.WhiteActions

/-! Physical symmetry of the finite polynomial spaces. -/

noncomputable section

open Filter Set MeasureTheory MvPolynomial QG.Scalar.Binding
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel Canonical Recognition
open BindingSourceRotation (spinMix spinWeight wave_boost_rest)
open private ShellIndex ShellPolynomial from QG.Scalar.Scattering.AnnularFrames.CellAnnularShellPolynomials
open private physicalPolynomialSeed_inner physicalShellCoordinate physicalShellCoordinate_ae occupationPolynomialSpan
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalPolynomialSpan
open private inverse_boost from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation
open private vacancyInverse_rest from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation
open private symmetryFockSectors symmetryFockMate_eq from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

variable {c : Constants} (x : Realized c)

private def physicalMate : x.H.E ≃ₛₗᵢ[starRingEnd ℂ] x.H.E :=
  (symmetryFockSectors x.F).mateEquiv

private theorem physicalMate_apply (v : x.H.E) : physicalMate x v = x.θ.boundary.symmetry.mate v :=
  (symmetryFockMate_eq x.F x.θ.boundary.symmetry v).symm

private theorem physicalPolynomialSeed_inner_integral (n r : ℕ) (s : Spins n)
    (p : ShellPolynomial n) (v : x.H.E) :
    ⟪physicalPolynomialSeed x n r s p, v⟫_ℂ =
      ∫ k, conj (shellPolynomialLp n r p k) * x.F.wave n v k s := by
  rw [physicalPolynomialSeed_inner, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [physicalShellCoordinate_ae x n s v] with k hk
  rw [RCLike.inner_apply', hk]

private theorem polynomial_seed_rotation (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (n r : ℕ) (s : Spins n) (p : ShellPolynomial n) :
    let B := Boson.inverseBoost A
    let R := (vacancyLorentzRotation B (vacancyInverse_rest A hA)).val
    let J := vacancyShellIsometry R.symm n
    let p' := shellPolynomialPullback J.symm.toLinearEquiv.toLinearMap p
    x.F.boost A (physicalPolynomialSeed x n r s p) =
      ∑ a : Spins n, conj (spinWeight R s a) • physicalPolynomialSeed x n r a p' := by
  intro B R J p'
  let T := x.F.boost A
  let hJ : MeasurePreserving J volume volume := vacancyShellIsometry_measurePreserving R.symm n
  let hJs : MeasurePreserving J.symm volume volume :=
    MeasurePreserving.symm J.toHomeomorph.toMeasurableEquiv hJ
  have hp : ∀ᵐ k ∂(volume : Measure (Shell n)),
      shellPolynomialLp n r p' (J k) = shellPolynomialLp n r p k := by
    have ha := hJ.quasiMeasurePreserving.ae
      (shellPolynomialLp_pullback_ae (r := r) J.symm hJs p)
    filter_upwards [ha] with k hk
    change shellPolynomialLp n r p' (J k) = shellPolynomialLp n r p (J.symm (J k)) at hk
    rwa [J.symm_apply_apply] at hk
  apply ext_inner_right ℂ
  intro v
  have hr : ⟪T (physicalPolynomialSeed x n r s p), v⟫_ℂ =
      ⟪physicalPolynomialSeed x n r s p, x.F.boost B v⟫_ℂ := by
    rw [← inverse_boost]
    calc
      _ = ⟪T (physicalPolynomialSeed x n r s p), T (T.symm v)⟫_ℂ := by rw [T.apply_symm_apply]
      _ = _ := T.inner_map_map _ _
  rw [hr, physicalPolynomialSeed_inner_integral, sum_inner]
  have he (a : Spins n) : ⟪conj (spinWeight R s a) • physicalPolynomialSeed x n r a p', v⟫_ℂ =
      ∫ k, conj (shellPolynomialLp n r p k) * (spinWeight R s a * x.F.wave n v (J k) a) := by
    rw [inner_smul_left, starRingEnd_self_apply, physicalPolynomialSeed_inner_integral, ← integral_const_mul]
    rw [← hJ.integral_comp J.toHomeomorph.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards [hp] with k hk
    change spinWeight R s a * (conj (shellPolynomialLp n r p' (J k)) * x.F.wave n v (J k) a) = _
    rw [hk]
    ring
  have hi (a : Spins n) : Integrable (fun k =>
      conj (shellPolynomialLp n r p k) * (spinWeight R s a * x.F.wave n v (J k) a)) volume := by
    have hL := L2.integrable_inner (𝕜 := ℂ) (shellPolynomialLp n r p')
      ((physicalShellCoordinate x n a) v)
    have ha := hJ.integrable_comp_of_integrable (hL.const_mul (spinWeight R s a))
    apply ha.congr
    filter_upwards [hp, hJ.quasiMeasurePreserving.ae (physicalShellCoordinate_ae x n a v)]
      with k hk hs
    change spinWeight R s a * ⟪shellPolynomialLp n r p' (J k), physicalShellCoordinate x n a v (J k)⟫_ℂ = _
    rw [RCLike.inner_apply', hk, show physicalShellCoordinate x n a v (J k) = _ from hs]
    ring
  simp only [he]
  rw [← integral_finsetSum _ fun a _ => hi a]
  apply integral_congr_ae
  filter_upwards [wave_boost_rest x.F B (vacancyInverse_rest A hA) n v] with k hk
  rw [hk s, spinMix, Finset.mul_sum]

private theorem polynomial_seed_sign (n r : ℕ) (s : Spins n) (p : ShellPolynomial n) :
    x.θ.boundary.symmetry.sign (physicalPolynomialSeed x n r s p) =
      conj (RowSign.weight s) • physicalPolynomialSeed x n r s p := by
  let U := x.θ.boundary.symmetry.sign
  have hi (v : x.H.E) : ⟪U (physicalPolynomialSeed x n r s p), v⟫_ℂ =
      ⟪physicalPolynomialSeed x n r s p, U v⟫_ℂ := by
    have h : U (U v) = v := RowSign.involutive x.θ.boundary.symmetry v
    calc
      _ = ⟪U (physicalPolynomialSeed x n r s p), U (U v)⟫_ℂ := by rw [h]
      _ = _ := U.inner_map_map _ _
  apply ext_inner_right ℂ
  intro v
  rw [hi, inner_smul_left, starRingEnd_self_apply, physicalPolynomialSeed_inner_integral,
    physicalPolynomialSeed_inner_integral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [RowSign.wave_sign x.θ.boundary.symmetry n v] with k hk
  rw [hk s]
  ring

private theorem polynomial_seed_mate (n r : ℕ) (s : Spins n) (p : ShellPolynomial n) :
    let J : Shell n ≃ₗᵢ[ℝ] Shell n := LinearIsometryEquiv.neg ℝ
    let p' := map (starRingEnd ℂ) (shellPolynomialPullback J.toLinearEquiv.toLinearMap p)
    x.θ.boundary.symmetry.mate (physicalPolynomialSeed x n r s p) =
      physicalPolynomialSeed x n r s p' := by
  intro J p'
  let S := x.θ.boundary.symmetry
  let hJ : MeasurePreserving J volume volume :=
    volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
      (fun _ => Measure.measurePreserving_neg _)
  have hp : ∀ᵐ k ∂(volume : Measure (Shell n)),
      shellPolynomialLp n r p' (J k) = conj (shellPolynomialLp n r p k) := by
    filter_upwards [(hJ.quasiMeasurePreserving.ae
      (shellPolynomialLp_conjugate_ae (r := r) (shellPolynomialPullback J.toLinearEquiv.toLinearMap p))),
      hJ.quasiMeasurePreserving.ae (shellPolynomialLp_pullback_ae (r := r) J hJ p)] with k h₁ h₂
    change shellPolynomialLp n r p' (J k) =
      conj (shellPolynomialLp n r (shellPolynomialPullback J.toLinearEquiv.toLinearMap p) (J k)) at h₁
    change shellPolynomialLp n r (shellPolynomialPullback J.toLinearEquiv.toLinearMap p) (J k) =
      shellPolynomialLp n r p (J (J k)) at h₂
    rw [h₁, h₂, show J (J k) = k from neg_neg k]
  apply ext_inner_right ℂ
  intro v
  have hi : ⟪S.mate (physicalPolynomialSeed x n r s p), v⟫_ℂ =
      conj ⟪physicalPolynomialSeed x n r s p, S.mate v⟫_ℂ := by
    rw [← S.anti, S.involutive]
  rw [hi, physicalPolynomialSeed_inner_integral, physicalPolynomialSeed_inner_integral, ← integral_conj]
  conv_rhs => rw [← hJ.integral_comp J.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [hp, vacancyFock_wave_mate x.F S v n] with k hk hm
  change conj (conj (shellPolynomialLp n r p k) * x.F.wave n (S.mate v) k s) =
    conj (shellPolynomialLp n r p' (J k)) * x.F.wave n v (J k) s
  rw [hk, congrFun hm s]
  simp only [Boson.mateSector, map_mul, starRingEnd_self_apply]
  rfl

private theorem polynomialSpan_invariant {σ : ℂ →+* ℂ} (T : x.H.E →ₛₗ[σ] x.H.E)
    (D : ℕ) (hT : ∀ n r s (p : ShellPolynomial n), p.totalDegree ≤ D →
      T (physicalPolynomialSeed x n r s p) ∈ occupationPolynomialSpan x n r D) :
    ∀ w ∈ physicalPolynomialSpan x D, T w ∈ physicalPolynomialSpan x D := by
  let H := physicalPolynomialSpan x D
  have hle : H ≤ H.comap T := by
    apply iSup_le
    intro n
    apply iSup_le
    intro r
    apply iSup_le
    intro s
    rintro _ ⟨p, hp, rfl⟩
    have hw := hT n r s p ((mem_restrictTotalDegree (ShellIndex n) D p).mp hp)
    exact (le_iSup (fun m : Fin (D+1) =>
      ⨆ b : Fin (D+1), occupationPolynomialSpan x m b D) n)
      ((le_iSup (fun b : Fin (D+1) => occupationPolynomialSpan x n b D) r) hw)
  exact fun w hw => hle hw

private theorem occupationPolynomialSeed_mem (n r D : ℕ) (s : Spins n) (p : ShellPolynomial n)
    (hp : p.totalDegree ≤ D) :
    physicalPolynomialSeed x n r s p ∈ occupationPolynomialSpan x n r D :=
  (le_iSup (fun a : Spins n => (restrictTotalDegree (ShellIndex n) ℂ D).map
    (physicalPolynomialSeed x n r a)) s) ⟨p, (mem_restrictTotalDegree (ShellIndex n) D p).mpr hp, rfl⟩

/-- A proper rest rotation preserves each finite physical polynomial span. -/
theorem physicalPolynomialSpan_rotation (D : ℕ) (A : Lorentz) (hA : A.L (1,0) = (1,0)) :
    ∀ w ∈ physicalPolynomialSpan x D, x.F.boost A w ∈ physicalPolynomialSpan x D := by
  apply polynomialSpan_invariant x (x.F.boost A).toLinearEquiv.toLinearMap
  intro n r s p hp
  change x.F.boost A (physicalPolynomialSeed x n r s p) ∈ _
  rw [polynomial_seed_rotation x A hA]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.smul_mem
  exact occupationPolynomialSeed_mem x n r D a _ ((shellPolynomialPullback_degree _ p).trans hp)

/-- Scalar sign preserves each finite physical polynomial span. -/
theorem physicalPolynomialSpan_sign (D : ℕ) : ∀ w ∈ physicalPolynomialSpan x D,
    x.θ.boundary.symmetry.sign w ∈ physicalPolynomialSpan x D := by
  apply polynomialSpan_invariant x x.θ.boundary.symmetry.sign.toLinearEquiv.toLinearMap
  intro n r s p hp
  change x.θ.boundary.symmetry.sign (physicalPolynomialSeed x n r s p) ∈ _
  rw [polynomial_seed_sign]
  exact Submodule.smul_mem _ _ (occupationPolynomialSeed_mem x n r D s p hp)

/-- Returning conjugation preserves each finite physical polynomial span. -/
theorem physicalPolynomialSpan_mate (D : ℕ) : ∀ w ∈ physicalPolynomialSpan x D,
    x.θ.boundary.symmetry.mate w ∈ physicalPolynomialSpan x D := by
  have h := polynomialSpan_invariant x (physicalMate x).toLinearEquiv.toLinearMap D
  simp only [LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe, physicalMate_apply] at h
  apply h
  intro n r s p hp
  change x.θ.boundary.symmetry.mate (physicalPolynomialSeed x n r s p) ∈ _
  rw [polynomial_seed_mate]
  apply occupationPolynomialSeed_mem
  have h (q : ShellPolynomial n) : (map (starRingEnd ℂ) q).totalDegree ≤ q.totalDegree :=
    Finset.sup_mono (support_map_subset _ _)
  exact (h _).trans ((shellPolynomialPullback_degree _ p).trans hp)

end QG.Scalar.Scattering.AnnularFrame
