import QG.Scalar.Scattering.LateTime.Groups.LateGroupScalar
import QG.Scalar.Scattering.LateTime.Groups.LateBoxSection
import QG.Scalar.Scattering.LowerClock.LowerClockColumnFree

/-! Scalar spin multipliers and the two-sided factorization of the physical
zero-time principal-value column. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private LowerClockCartesian lowerClock_cartesianMeasure
  from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private LowerClockCartesianL2 lowerClock_cartesianRow
  lowerClock_rawColumn lowerClock_conjugateColumn
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private norm_componentTransport_le_one
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpinCoefficients
open private SpectatorRest spectatorRestVolume restAssoc_preserving
  from QG.Scalar.Scattering.Radial.RadialSpectator
open private lateCartesianCoordinates lateCartesianCoordinates_quasi
  from QG.Scalar.Scattering.LateTime.Groups.LateCartesianPull
open private lowerClock_rawColumn_ae from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree
open private lowerClock_restInputCLM from QG.Scalar.Scattering.LowerClock.LowerClockRestInput
open private lowerClock_screenedConjugate from QG.Scalar.Scattering.LowerClock.LowerClockRestConjugate
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp

private theorem measurable_lateGroupTransport (c : Constants) (out : Bool)
    {m : ℕ} (i j : Spins (2+m)) : Measurable (lateGroupTransport c out i j) := by
  cases out
  · change Measurable (fun p : Shell (2+m) => lateRestSpin (total (c.hbar • p)) (c.hbar • p) i j)
    unfold lateRestSpin
    apply Finset.measurable_prod
    intro l _
    rcases hi : i l with ⟨a,b⟩ | u <;> rcases hj : j l with ⟨d,e⟩ | v <;>
      simp only [componentTransport, measurable_const]
    unfold screenTransport rest boostTo invariantMass minkowski total nullVec
    fun_prop
  · change Measurable (fun p : Shell (2+m) =>
      fixedTotalSpinCoeff (total (c.hbar • p)) (restShape (c.hbar • p)) i j)
    unfold fixedTotalSpinCoeff
    apply Finset.measurable_prod
    intro l _
    rcases hi : i l with ⟨a,b⟩ | u <;> rcases hj : j l with ⟨d,e⟩ | v <;>
      simp only [componentTransport, measurable_const]
    unfold screenTransport restShape rest boostTo invariantMass minkowski total nullVec
    fun_prop

private theorem ae_lateGroupCartesian_massShell (c : Constants) (m n : ℕ) :
    ∀ᵐ z ∂lowerClock_cartesianMeasure m n, massShell (c.hbar • z.2) :=
  Measure.quasiMeasurePreserving_snd.ae
    ((quasiMeasurePreserving_smul (volume : Measure (Shell (2+m))) c.quantum.ne').ae
      (ae_shell_massShell c (by omega)))

private theorem norm_lateGroupTransport_le (c : Constants) (out : Bool) {m : ℕ}
    (i j : Spins (2+m)) {p : Shell (2+m)} (hp : massShell (c.hbar • p)) :
    ‖lateGroupTransport c out i j p‖ ≤ 1 := by
  let q := c.hbar • p
  have hP := future_total_of_massShell hp
  cases out
  · change ‖lateRestSpin (total q) q i j‖ ≤ 1
    unfold lateRestSpin
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ =>
      norm_componentTransport_le_one (inverseBoost (pairBoost (total q) hP)) (hp.1 l) (i l) (j l)
  · exact norm_fixedTotalSpinCoeff_le_one hP (restShape_leg_ne_zero hp) i j

private theorem lateGroupTransport_conj (c : Constants) (out : Bool) {m : ℕ}
    (i j : Spins (2+m)) (p : Shell (2+m)) :
    conj (lateGroupTransport c out i j p) = lateGroupTransport c out i j p := by
  have h (B : Four → Four) (q : Shell (2+m)) :
      conj (∏ l, componentTransport B (q l) (i l) (j l)) =
        ∏ l, componentTransport B (q l) (i l) (j l) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    rcases i l with ⟨a,b⟩ | u <;> rcases j l with ⟨d,e⟩ | v <;>
      simp [componentTransport]
  cases out
  · exact h (rest (total (c.hbar • p))) (c.hbar • p)
  · exact h (boostTo (total (c.hbar • p))) (restShape (c.hbar • p))

private theorem memLp_lateGroupSpin (c : Constants) (out : Bool) {m n : ℕ}
    (i j : Spins (2+m)) (u : LowerClockCartesianL2 m n) :
    MemLp (fun z => lateGroupTransport c out i j z.2 * u z)
      2 (lowerClock_cartesianMeasure m n) := by
  refine (Lp.memLp u).of_le_mul (c := 1)
    (((measurable_lateGroupTransport c out i j).comp measurable_snd).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [ae_lateGroupCartesian_massShell c m n] with z hz
  rw [norm_mul, one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_lateGroupTransport_le c out i j hz)

private def lateGroupSpinValue (c : Constants) (out : Bool) {m n : ℕ}
    (i j : Spins (2+m)) (u : LowerClockCartesianL2 m n) : LowerClockCartesianL2 m n :=
  (memLp_lateGroupSpin c out i j u).toLp _

private theorem lateGroupSpinValue_ae (c : Constants) (out : Bool) {m n : ℕ}
    (i j : Spins (2+m)) (u : LowerClockCartesianL2 m n) :
    lateGroupSpinValue c out i j u =ᵐ[lowerClock_cartesianMeasure m n]
      fun z => lateGroupTransport c out i j z.2 * u z :=
  (memLp_lateGroupSpin c out i j u).coeFn_toLp

private def lateGroupSpinLinear (c : Constants) (out : Bool) (m n : ℕ) (i j : Spins (2+m)) :
    LowerClockCartesianL2 m n →ₗ[ℂ] LowerClockCartesianL2 m n where
  toFun := lateGroupSpinValue c out i j
  map_add' u v := by
    apply Lp.ext
    filter_upwards [lateGroupSpinValue_ae c out i j (u + v),
      lateGroupSpinValue_ae c out i j u, lateGroupSpinValue_ae c out i j v, Lp.coeFn_add u v,
      Lp.coeFn_add (lateGroupSpinValue c out i j u) (lateGroupSpinValue c out i j v)]
      with z hsum hu hv huv hsum'
    rw [hsum, hsum', huv, Pi.add_apply, Pi.add_apply, hu, hv]
    exact mul_add _ _ _
  map_smul' b u := by
    apply Lp.ext
    filter_upwards [lateGroupSpinValue_ae c out i j (b • u),
      lateGroupSpinValue_ae c out i j u, Lp.coeFn_smul b u,
      Lp.coeFn_smul b (lateGroupSpinValue c out i j u)] with z hsmul hu hbu hsmul'
    simp only [RingHom.id_apply]
    rw [hsmul, hsmul', hbu, Pi.smul_apply, Pi.smul_apply, hu]
    simp only [smul_eq_mul]
    ac_rfl

private theorem lateGroupSpinLinear_bound (c : Constants) (out : Bool) (m n : ℕ)
    (i j : Spins (2+m)) (u : LowerClockCartesianL2 m n) :
    ‖lateGroupSpinLinear c out m n i j u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [lateGroupSpinValue_ae c out i j u, ae_lateGroupCartesian_massShell c m n]
    with z hz hmass
  change ‖lateGroupSpinValue c out i j u z‖ ≤ ‖u z‖
  rw [hz, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_lateGroupTransport_le c out i j hmass)

/-- Multiply a Cartesian column by one spin transport entry. -/
def lateGroupSpin (c : Constants) (out : Bool) (m n : ℕ) (i j : Spins (2+m)) :
    LowerClockCartesianL2 m n →L[ℂ] LowerClockCartesianL2 m n :=
  (lateGroupSpinLinear c out m n i j).mkContinuous 1 (lateGroupSpinLinear_bound c out m n i j)

theorem lateGroupSpin_ae (c : Constants) (out : Bool) (m n : ℕ) (i j : Spins (2+m))
    (u : LowerClockCartesianL2 m n) :
    lateGroupSpin c out m n i j u =ᵐ[lowerClock_cartesianMeasure m n]
      fun z => lateGroupTransport c out i j z.2 * u z :=
  lateGroupSpinValue_ae c out i j u

theorem norm_lateGroupSpin_le (c : Constants) (out : Bool) (m n : ℕ) (i j : Spins (2+m)) :
    ‖lateGroupSpin c out m n i j‖ ≤ 1 :=
  (lateGroupSpinLinear c out m n i j).mkContinuous_norm_le zero_le_one
    (lateGroupSpinLinear_bound c out m n i j)

theorem lateGroupSpin_adjoint (c : Constants) (out : Bool) (m n : ℕ) (i j : Spins (2+m)) :
    (lateGroupSpin c out m n i j).adjoint = lateGroupSpin c out m n i j := by
  symm
  apply (eq_adjoint_iff _ _).mpr
  intro u v
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lateGroupSpin_ae c out m n i j u, lateGroupSpin_ae c out m n i j v]
    with z hu hv
  rw [hu, hv]
  simp only [RCLike.inner_apply, map_mul, lateGroupTransport_conj]
  ac_rfl

private theorem ae_lateGroupRest_total (m n : ℕ) :
    ∀ᵐ z ∂spectatorRestVolume m n, total z.1.2.2 = (1, 0) :=
  (restAssoc_preserving m n).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd.ae (ae_occupationLogMassProduct_restTotal m))

private theorem lateGroupSpin_input {c : Constants} {x : Realized c}
    (ϑ : Cutoff) (m n : ℕ) (a : Spins n) (u : x.H.E) (k : Spins (2+m)) :
    (lowerClock_restInputCLM ϑ m n a u).val k =
      ∑ j : Spins (2+m), lateCartesianPull c ϑ m n
        (lateGroupSpin c false m n j k (lowerClock_rawColumn ϑ m n a j u)) := by
  let U := lateCartesianPull c ϑ m n
  let r (j : Spins (2+m)) := lowerClock_rawColumn ϑ m n a j u
  let b (j : Spins (2+m)) := lateGroupSpin c false m n j k (r j)
  let q := lateCartesianCoordinates c ϑ (m := m) (n := n)
  have hq := lateCartesianCoordinates_quasi c ϑ m n
  let aRest : Lp ℂ 2 (spectatorRestVolume m n) := activeSpectatorRestHalfDensity ϑ m n u a k
  have haRest : ∀ᵐ z ∂spectatorRestVolume m n,
      aRest z = restWave ϑ z.1.2.1 z.1.2.2 (spectator x u z.1.1 a) z.2 k :=
    activeSpectatorRestHalfDensity_ae ϑ m n u a k
  change aRest = ∑ j, U (b j)
  apply Lp.ext
  filter_upwards [haRest,
    Lp.coeFn_fun_finsetSum Finset.univ (fun j => U (b j)),
    ae_all_iff.mpr (fun j => lateCartesianPull_ae c ϑ m n (b j)),
    ae_all_iff.mpr (fun j => hq.ae (lateGroupSpin_ae c false m n j k (r j))),
    ae_all_iff.mpr (fun j => hq.ae (lowerClock_rawColumn_ae ϑ m n a j u)),
    hq.ae (ae_lateGroupCartesian_massShell c m n), ae_lateGroupRest_total m n]
    with z hrest hsum hpull hspin hraw hmass htotal
  let p := occupationLogMassShell ϑ (z.1.2, z.2)
  let P := momentumAt ϑ z.1.2.1 z.2
  have hp : c.hbar • (q z).2 = p := smul_inv_smul₀ c.quantum.ne' p
  have hP : total p = P := total_shellAt_momentumAt ϑ z.1.2.2 htotal z.1.2.1 z.2
  change massShell (c.hbar • (q z).2) at hmass
  rw [hp] at hmass
  have hJac : (jac c p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (jac_pos_of_legs c hmass.1).ne'
  rw [hrest, hsum, restWave, transport, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (halfDensity (2+m) (massAt ϑ z.2) P.1 : ℂ) *
    (lateRestSpin P p j k * spectator x u z.1.1 a p j) = U (b j) z
  rw [hpull j]
  change _ = (halfDensity (2+m) (massAt ϑ z.2) P.1 : ℂ) *
    ((jac c p : ℂ) * b j (q z))
  have hj : b j (q z) = lateGroupTransport c false j k (q z).2 * r j (q z) := hspin j
  have hr : r j (q z) = cartesian c (spectator x u z.1.1 a) (q z).2 j := hraw j
  rw [hj, hr, cartesian, lateGroupTransport, hp, hP]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [mul_left_comm (jac c p : ℂ), mul_div_cancel₀ _ hJac]

private theorem lateGroupSpin_output (c : Constants) (ϑ : Cutoff) (m n : ℕ)
    (k i : Spins (2+m)) (v : LowerClockCartesianL2 m n) :
    lateCartesianPull c ϑ m n (lateGroupSpin c true m n k i v) =
      lateSpinPull ϑ m n k i (lateCartesianPull c ϑ m n v) := by
  let U := lateCartesianPull c ϑ m n
  let b := lateGroupSpin c true m n k i v
  let q := lateCartesianCoordinates c ϑ (m := m) (n := n)
  apply Lp.ext
  filter_upwards [lateCartesianPull_ae c ϑ m n b, lateCartesianPull_ae c ϑ m n v,
    lateSpinPull_ae ϑ m n k i (U v),
    (lateCartesianCoordinates_quasi c ϑ m n).ae (lateGroupSpin_ae c true m n k i v),
    ae_lateGroupRest_total m n] with z hb hv hspin hmul htotal
  let p := occupationLogMassShell ϑ (z.1.2, z.2)
  let P := momentumAt ϑ z.1.2.1 z.2
  have hp : c.hbar • (q z).2 = p := smul_inv_smul₀ c.quantum.ne' p
  have hP : total p = P := total_shellAt_momentumAt ϑ z.1.2.2 htotal z.1.2.1 z.2
  have hshape : restShape p = z.1.2.2 := by
    change restShape (shellAt z.1.2.2 (massAt ϑ z.2) P) = _
    rw [← invariantMass_momentumAt ϑ z.1.2.1 z.2]
    exact restShape_shellAt _ htotal P (momentumAt_future ϑ z.1.2.1 z.2)
  have hmul' : b (q z) = lateGroupTransport c true k i (q z).2 * v (q z) := hmul
  have hcoeff : lateGroupTransport c true k i (q z).2 =
      fixedTotalSpinCoeff P z.1.2.2 k i := by
    change fixedTotalSpinCoeff (total (c.hbar • (q z).2)) (restShape (c.hbar • (q z).2)) k i = _
    rw [hp, hP, hshape]
  have hreal := lateGroupTransport_conj c true k i (q z).2
  rw [hcoeff] at hreal
  change U b z = lateSpinPull ϑ m n k i (U v) z
  rw [hspin, hb, hv]
  change (halfDensity (2+m) (massAt ϑ z.2) P.1 : ℂ) * ((jac c p : ℂ) * b (q z)) =
    conj (fixedTotalSpinCoeff P z.1.2.2 k i) *
      ((halfDensity (2+m) (massAt ϑ z.2) P.1 : ℂ) * ((jac c p : ℂ) * v (q z)))
  rw [hreal, hmul', hcoeff]
  ac_rfl

/-- Factor the physical principal-value column through scalar Cartesian maps,
with a source and target spin multiplier for each summand. -/
theorem late_group_conjugate {c : Constants} {x : Realized c} (ϑ : Cutoff) (w : ℝ)
    (m n : ℕ) (a : Spins n) (i : Spins (2+m)) (u : x.H.E) :
    lowerClock_conjugateColumn ϑ w m n a i 0 u =
      ∑ k : Spins (2+m), ∑ j : Spins (2+m),
        lateGroupSpin c true m n k i (lateGroupScalar c ϑ w m n
          (lateGroupSpin c false m n j k (lowerClock_rawColumn ϑ m n a j u))) := by
  let U := lateCartesianPull c ϑ m n
  let T := fieldRestWidth ϑ (some w) m n
  let s (k : Spins (2+m)) := lateGroupSpin c true m n k i
  let f (j k : Spins (2+m)) := lateGroupSpin c false m n j k (lowerClock_rawColumn ϑ m n a j u)
  let y := lowerClock_screenedConjugate c ϑ w m n 0 (lowerClock_restInputCLM ϑ m n a u)
  apply ext_inner_right ℂ
  intro v
  calc
    ⟪lowerClock_conjugateColumn ϑ w m n a i 0 u, v⟫_ℂ =
        ⟪U (lowerClock_cartesianRow c ϑ m n i y), U v⟫_ℂ :=
      (U.inner_map_map _ _).symm
    _ = ∑ k, ⟪y.val k, lateSpinPull ϑ m n k i (U v)⟫_ℂ :=
      lateSpinPull_inner ϑ m n i y.val _ _ (lateCartesianPull_row c ϑ m n i y)
    _ = ∑ k : Spins (2+m), ∑ j : Spins (2+m),
        ⟪s k (lateGroupScalar c ϑ w m n (f j k)), v⟫_ℂ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hout : lateSpinPull ϑ m n k i (U v) = U (s k v) :=
        (lateGroupSpin_output c ϑ m n k i v).symm
      rw [hout]
      simp only [y, fieldRestConjugate_zero, lateGroupSpin_input, _root_.map_sum, sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ⟪T (U (f j k)), U (s k v)⟫_ℂ =
        ⟪s k (lateGroupScalar c ϑ w m n (f j k)), v⟫_ℂ
      calc
        _ = ⟪lateGroupScalar c ϑ w m n (f j k), s k v⟫_ℂ :=
          (U.toContinuousLinearMap.adjoint_inner_left (s k v) (T (U (f j k)))).symm
        _ = _ := by
          rw [← (s k).adjoint_inner_left]
          simp only [s, lateGroupSpin_adjoint]
    _ = _ := by simp only [s, f, sum_inner]

end QG.Scalar.Scattering
