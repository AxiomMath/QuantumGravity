import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestShapeMeasure
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationEntries
import QG.Scalar.Scattering.SoftLimits.Packets.HardBlocks
import QG.Scalar.Scattering.Collision.Angular.MixedChartPairing
import QG.Scalar.Scattering.Collision.Mixed.ScalarParity

/-! The scalar-first normalization of the physical zero-spectator Wick crossing. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.LogMass

private def exchangePair : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private theorem exchangePair_spin (a b : Component) :
    (![a,b] : Spins 2) ∘ exchangePair = ![b,a] := by
  funext k
  fin_cases k <;> rfl

private theorem sum_mixed_wick_slots (F : Spins 2 → ℂ)
    (hZero : ∀ i, ¬ mixedPair i → F i = 0)
    (hSwap : ∀ a : Hel, F ![Sum.inl a, sc] = F ![sc, Sum.inl a]) :
    (∑ i, F i) = 2 * ∑ a : Hel, F ![sc, Sum.inl a] := by
  classical
  let e := piFinTwoEquiv (fun _ => Component)
  have he (a b : Component) : e.symm (a,b) = ![a,b] := by
    funext j
    fin_cases j <;> rfl
  have hTT (a b : Hel) : F ![Sum.inl a, Sum.inl b] = 0 :=
    hZero _ (by simp [mixedPair, sc])
  have hSS (a b : Unit) : F ![Sum.inr a, Sum.inr b] = 0 := by
    cases a
    cases b
    exact hZero _ (by simp [mixedPair, sc])
  calc
    _ = ∑ p : Component × Component, F (e.symm p) := (e.symm.sum_comp F).symm
    _ = _ := by
      simp only [he, Fintype.sum_prod_type, Fintype.sum_sum_type, hTT, hSS,
        Finset.sum_const_zero, zero_add, add_zero]
      simp only [Fintype.sum_unique, PUnit.default_eq_unit, two_mul]
      change (∑ x : Axis, ∑ y : Axis, F ![Sum.inl (x,y), sc]) +
        (∑ x : Axis, ∑ y : Axis, F ![sc, Sum.inl (x,y)]) = _
      simp only [hSwap]

private theorem appendSpins_zero (n : ℕ) (i : Spins (2+n)) (k : Spins 0) :
    appendSpins n 0 i k = i := by
  funext j
  have hj : Fin.cast (Nat.add_assoc 2 n 0).symm j = j.castAdd 0 := Fin.ext rfl
  simp only [appendSpins, Function.comp_apply, hj, Fin.append_left]

/-- At zero spectators the Wick factorials cancel. Swapping the two incoming
legs gives the same integral, so the ordered scalar-first spin entries
account for the entire mixed incoming wave with a factor of two. -/
theorem fixedTotalLifted_scalarFirst_zeroSpectators (M : BlockLaw) (n : ℕ) {P : Four}
    (hP : P ∈ futureCone) (u v : FixedTotalOccupationSum P hP)
    (hMixed : ∀ᵐ p ∂occupationFibreMeasure 0 P,
      ∀ i : Spins 2, ¬ mixedPair i → fixedTotalOccupationWave (u 0) p i = 0)
    (hM : ∀ (i : Spins 2) (j : Spins (2+n)),
      Measurable (fun z : Shell 2 × Shell (2+n) => M 2 (2+n) z.1 z.2 i j))
    (hPerm : ∀ (σ : Equiv.Perm (Fin 2)) p q i j, M 2 (2+n) (p ∘ σ) q (i ∘ σ) j =
      M 2 (2+n) p q i j) :
    fixedTotalLifted M P 0 n 0 (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) =
      2 * ∑ a : Hel, ∑ j : Spins (2+n),
        ∫ z : Shell 2 × Shell (2+n),
          conj (fixedTotalOccupationWave (v n) z.2 j) *
            M 2 (2+n) z.1 z.2 ![sc, Sum.inl a] j *
            fixedTotalOccupationWave (u 0) z.1 ![sc, Sum.inl a]
          ∂((occupationFibreMeasure 0 P).prod (occupationFibreMeasure n P)) := by
  let μ := (occupationFibreMeasure 0 P).prod (occupationFibreMeasure n P)
  let F (i : Spins 2) (j : Spins (2+n)) (z : Shell 2 × Shell (2+n)) :=
    conj (fixedTotalOccupationWave (v n) z.2 j) * M 2 (2+n) z.1 z.2 i j *
      fixedTotalOccupationWave (u 0) z.1 i
  have hF (i j) : Measurable (F i j) :=
    ((Complex.continuous_conj.measurable.comp
      ((measurable_fixedTotalOccupationWave (v n) j).comp measurable_snd)).mul
      (hM i j)).mul ((measurable_fixedTotalOccupationWave (u 0) i).comp measurable_fst)
  have hZero (i : Spins 2) (hi : ¬ mixedPair i) (j : Spins (2+n)) :
      (∫ z, F i j z ∂μ) = 0 := by
    rw [← integral_zero (α := Shell 2 × Shell (2+n)) (G := ℂ) (μ := μ)]
    apply integral_congr_ae
    exact ((fixedTotalSpectatorMeasure_fst_quasi 0 n 0 P).ae hMixed).mono fun z hz => by
      simp only [F, hz i hi, mul_zero]
  have hSub :
      MeasurePreserving (fun z : Shell 2 × Shell (2+n) => (z.1 ∘ exchangePair, z.2)) μ μ :=
    (occupationFibreMeasure_perm_preserving 0 hP exchangePair).prod (MeasurePreserving.id _)
  have hSwap (a : Hel) (j : Spins (2+n)) :
      (∫ z, F ![Sum.inl a, sc] j z ∂μ) = ∫ z, F ![sc, Sum.inl a] j z ∂μ := by
    let i : Spins 2 := ![sc, Sum.inl a]
    have he (z : Shell 2 × Shell (2+n)) :
        F ![Sum.inl a, sc] j (z.1 ∘ exchangePair, z.2) = F i j z := by
      rw [← exchangePair_spin sc (Sum.inl a)]
      exact congrArg₂ (fun x y => conj (fixedTotalOccupationWave (v n) z.2 j) * x * y)
        (hPerm exchangePair z.1 z.2 i j) (fixedTotalOccupationWave_perm (u 0) exchangePair z.1 i)
    calc
      _ = ∫ z, F ![Sum.inl a, sc] j z ∂Measure.map
          (fun z : Shell 2 × Shell (2+n) => (z.1 ∘ exchangePair, z.2)) μ :=
        congrArg (fun ν => ∫ z, F ![Sum.inl a, sc] j z ∂ν) hSub.map_eq.symm
      _ = _ := (integral_map hSub.measurable.aemeasurable (hF _ _).aestronglyMeasurable).trans
        (integral_congr_ae (Eventually.of_forall he))
  calc
    _ = ∑ i, ∑ j, ∫ z, F i j z ∂μ := by
      have hFac : (Real.sqrt ((2 + (0 + 0)).factorial * (2+(n+0)).factorial : ℝ) /
          ((0 : ℕ).factorial * Real.sqrt ((2+0).factorial * (2+n).factorial : ℝ))) = 1 := by
        simp only [Nat.add_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
        exact div_self (Real.sqrt_ne_zero'.mpr (by positivity))
      unfold fixedTotalLifted
      rw [hFac, Complex.ofReal_one, one_mul]
      simp only [fixedTotalEntry, appendSpins_zero, F, μ, fixedTotalOccupationSumWave,
        spectatorActiveShell, fixedTotalSpectatorMeasure, Nat.add_zero, Fintype.sum_unique]
      rfl
    _ = _ := sum_mixed_wick_slots _ (fun i hi => Finset.sum_eq_zero fun j _ => hZero i hi j)
      (fun a => Finset.sum_congr rfl fun j _ => hSwap a j)

/-- In the physical angular coordinates the scalar-first value of a
normalized symmetric wave is the angular value divided by `√2`. -/
def fixedTotalMixedAngularWave {P : Four} {hP : P ∈ futureCone}
    (u : fixedTotalOccupation 0 P hP) (a : AngularIndex) : ℂ :=
  (Real.sqrt 2 : ℂ) * fixedTotalOccupationWave u (boostedRestPair P a.1) ![sc, Sum.inl a.2]

/-- One laboratory output spin's contribution to the rest crossing.
The coarea factor is the square root of the outgoing sector weight. -/
def fixedTotalMixedExitCoeff (M : BlockLaw) (n : ℕ) (P : Four)
    (a : AngularIndex) (v : OrdinaryRestIndex n) (j : Spins (2+n)) : ℂ :=
  (Real.sqrt 2 : ℂ) * ((invariantMass P ^ n : ℝ) : ℂ) *
    conj (fixedTotalSpinCoeff P v.1.val v.2 j) *
    M 2 (2+n) (boostedRestPair P a.1) (restShellAt (P,v.1)) ![sc, Sum.inl a.2] j

open private restShapes_embedding from QG.Scalar.Scattering.Collision.Generators.OrdinaryRestCoordinates

private theorem measurePreserving_mixedWickPhysicalChart (n : ℕ) {P : Four}
    (hP : P ∈ futureCone) :
    MeasurePreserving
      (fun z : Angle × RestShapes n => (boostedRestPair P z.1, restShellAt (P,z.2)))
      (restFibreWeight n P • (phaseTwo.prod (restShapeVolume n)))
      ((occupationFibreMeasure 0 P).prod (occupationFibreMeasure n P)) := by
  have hm : Measurable (Function.uncurry boostedRestPair) := measurable_boostedRestPair
  have hp : MeasurePreserving (boostedRestPair P) phaseTwo (occupationFibreMeasure 0 P) :=
    ⟨hm.of_uncurry_left, by simp only [occupationFibreMeasure, hP, ite_true]⟩
  have hqMeas : Measurable (fun q : RestShapes n => restShellAt (P,q)) :=
    (measurable_restShellAt n).comp (measurable_const.prodMk measurable_id)
  have hq : MeasurePreserving (fun q : RestShapes n => restShellAt (P,q))
      (restFibreWeight n P • restShapeVolume n) (occupationFibreMeasure n P) := by
    refine ⟨hqMeas, ?_⟩
    apply Measure.ext_of_lintegral
    intro F hF
    rw [lintegral_map hF hqMeas, lintegral_smul_measure]
    exact (lintegral_occupationFibreMeasure_restShape n hP hF).symm
  rw [← Measure.prod_smul_right]
  exact hp.prod hq

private theorem ae_transport_mixedExitWave (n : ℕ) {P : Four} (hP : P ∈ futureCone)
    (v : fixedTotalOccupation n (1,0) unitOccupationTotal_future) :
    ∀ᵐ q ∂restShapeVolume n, ∀ j,
      fixedTotalOccupationWave (fixedTotalOccupationUnitary n P hP v) (restShellAt (P,q)) j =
        (((invariantMass P ^ n)⁻¹ : ℝ) : ℂ) *
          ∑ r, fixedTotalSpinCoeff P q.val r j * fixedTotalOccupationWave v q.val r := by
  have h := ae_fixedTotalOccupationWave_shellEquiv n P hP v
  change ∀ᵐ q ∂occupationRestMeasure n, _ at h
  rw [← map_restShapeVolume n] at h
  have hm : Measurable (Subtype.val : RestShapes n → Shell (2+n)) :=
    (restShapes_embedding n).measurable
  filter_upwards [ae_of_ae_map hm.aemeasurable h] with q hq j
  have he := congrFun hq j
  rw [fixedTotalShellEquiv_apply] at he
  exact he

/-- The physical Wick pairing in the unit-rest shape chart, with the exact
outgoing spin transport and the scalar-first Bose normalization. -/
theorem fixedTotalLifted_scalarFirst_restExit (M : BlockLaw) (n : ℕ) {P : Four}
    (hP : P ∈ futureCone) (u : FixedTotalOccupationSum P hP)
    (v : FixedTotalOccupationSum (1,0) unitOccupationTotal_future)
    (hMixed : ∀ᵐ p ∂occupationFibreMeasure 0 P,
      ∀ i : Spins 2, ¬ mixedPair i → fixedTotalOccupationWave (u 0) p i = 0)
    (hM : ∀ (i : Spins 2) (j : Spins (2+n)),
      Measurable (fun z : Shell 2 × Shell (2+n) => M 2 (2+n) z.1 z.2 i j))
    (hPerm : ∀ (σ : Equiv.Perm (Fin 2)) p q i j, M 2 (2+n) (p ∘ σ) q (i ∘ σ) j =
      M 2 (2+n) p q i j) :
    fixedTotalLifted M P 0 n 0 (fixedTotalOccupationSumWave u)
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v)) =
      ∑ a : Hel, ∑ j : Spins (2+n),
        ∫ z : Angle × RestShapes n,
          (∑ r, conj (fixedTotalOccupationWave (v n) z.2.val r) *
              fixedTotalMixedExitCoeff M n P (z.1,a) (z.2,r) j) *
            fixedTotalMixedAngularWave (u 0) (z.1,a) ∂(phaseTwo.prod (restShapeVolume n)) := by
  rw [fixedTotalLifted_scalarFirst_zeroSpectators M n hP _ _ hMixed hM hPerm,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let i : Spins 2 := ![sc, Sum.inl a]
  let vp := fixedTotalOccupationUnitary n P hP (v n)
  let f (z : Shell 2 × Shell (2+n)) :=
    conj (fixedTotalOccupationWave vp z.2 j) * M 2 (2+n) z.1 z.2 i j *
      fixedTotalOccupationWave (u 0) z.1 i
  have hf : Measurable f := ((Complex.continuous_conj.measurable.comp
    ((measurable_fixedTotalOccupationWave vp j).comp measurable_snd)).mul (hM i j)).mul
      ((measurable_fixedTotalOccupationWave (u 0) i).comp measurable_fst)
  let μ := phaseTwo.prod (restShapeVolume n)
  let e (z : Angle × RestShapes n) := (boostedRestPair P z.1, restShellAt (P,z.2))
  have hme := measurePreserving_mixedWickPhysicalChart n hP
  change 2 * (∫ z, f z ∂((occupationFibreMeasure 0 P).prod (occupationFibreMeasure n P))) = _
  have hchange :
      (∫ z, f z ∂((occupationFibreMeasure 0 P).prod (occupationFibreMeasure n P))) =
        ∫ z, f (e z) ∂(restFibreWeight n P • μ) :=
    (congrArg (fun ν => ∫ z, f z ∂ν) hme.map_eq.symm).trans
      (integral_map hme.measurable.aemeasurable hf.aestronglyMeasurable)
  rw [hchange, integral_smul_measure]
  rw [show (restFibreWeight n P).toReal = invariantMass P ^ (2*n) by
    exact ENNReal.toReal_ofReal (pow_nonneg (invariantMass_pos_of_future P hP).le _)]
  rw [Complex.real_smul, ← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  have htr := (Measure.quasiMeasurePreserving_snd (μ := phaseTwo) (ν := restShapeVolume n)).ae
    (ae_transport_mixedExitWave n hP (v n))
  filter_upwards [htr] with z hz
  have hPos := pow_pos (invariantMass_pos_of_future P hP) n
  have hnz : ((invariantMass P ^ n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPos.ne'
  have hm : ((invariantMass P ^ (2*n) : ℝ) : ℂ) =
      ((invariantMass P ^ n : ℝ) : ℂ) ^ 2 := by
    rw [Nat.mul_comm, pow_mul, Complex.ofReal_pow]
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  dsimp only [f, e, vp, i]
  rw [hz j, hm, map_mul, Complex.conj_ofReal, Complex.ofReal_inv, pow_two, mul_assoc 2]
  simp only [map_sum, map_mul, fixedTotalMixedAngularWave, fixedTotalMixedExitCoeff]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  have he : ((invariantMass P ^ n : ℝ) : ℂ) *
      ((invariantMass P ^ n : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hnz
  have hscale : (2 : ℂ) * ((invariantMass P ^ n : ℝ) : ℂ) *
      ((invariantMass P ^ n : ℝ) : ℂ) * ((invariantMass P ^ n : ℝ) : ℂ)⁻¹ =
        ((Real.sqrt 2 : ℂ) ^ 2) * ((invariantMass P ^ n : ℝ) : ℂ) := by
    rw [mul_assoc (2 * _), he, mul_one, hs]
  linear_combination
    (conj (fixedTotalOccupationWave (v n) z.2.val r) *
      conj (fixedTotalSpinCoeff P z.2.val r j) *
      M 2 (2+n) (boostedRestPair P z.1) (restShellAt (P,z.2)) ![sc, Sum.inl a] j *
      fixedTotalOccupationWave (u 0) (boostedRestPair P z.1) ![sc, Sum.inl a]) * hscale

end QG.Scalar.Scattering
