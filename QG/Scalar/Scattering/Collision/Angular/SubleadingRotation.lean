import QG.Scalar.Scattering.Collision.Angular.SubleadingNarrow
import QG.Scalar.Scattering.Collision.Angular.SubleadingMollifier
import QG.Scalar.Scattering.PhaseSpace.CollisionBoostWaves
import QG.Scalar.Scattering.UpperClock.Operators.CellReferenceSymmetry
import QG.Scalar.Scattering.Reserves.ReserveHalfRotation

/-! Rotation covariance of the scalar packets and their narrow collision matrix element. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel QG.Scalar.Binding
open BindingSourceRotation (spinMix wave_boost_rest)

open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private SubleadingMollifier.antipode SubleadingMollifier.angleOf_neg_eq_antipode
  from QG.Scalar.Scattering.Collision.Angular.SubleadingMollifierCap
open private AnnularFrame.spatialRotationLorentz
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleOrientation
open private AnnularFrame.spatialRotationLorentz_rest AnnularFrame.spatialRotationLorentz_rotation
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleSpin
open private reserveRotateFour reserve_total_rotate reserve_mass_rotate reserve_boost_rotate
  from QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private narrowBand_bounds narrowBand_zero from QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredDeflection
open private ReferencePair.spinMix_scalar from QG.Scalar.Scattering.UpperClock.Operators.CellReferenceSymmetry

theorem symmetricAngle_rotation (R : VacancyRotation) (u : C(Angle, ℂ))
    (hu : symmetricAngle u) : symmetricAngle (u.comp (subleadingAngleRotation R)) := by
  refine ⟨(u.comp (subleadingAngleRotation R)).continuous, fun a => ?_⟩
  have h : angleIsometry R.val (SubleadingMollifier.antipode a) =
      SubleadingMollifier.antipode (angleIsometry R.val a) := Subtype.ext (R.val.map_neg a.val)
  change u (angleIsometry R.val (angleOf (-a.val))) = u (angleIsometry R.val a)
  rw [SubleadingMollifier.angleOf_neg_eq_antipode, h, ← SubleadingMollifier.angleOf_neg_eq_antipode]
  exact hu.2 _

private theorem boostedRestPair_rotation (R : Space3 ≃ₗᵢ[ℝ] Space3) (P : Four) (a : Angle) :
    R ∘ boostedRestPair P a =
      boostedRestPair (reserveRotateFour R P) (angleIsometry R a) := by
  funext j
  have hop : opposite (invariantMass P) (R a.val) j = R (opposite (invariantMass P) a.val j) := by
    fin_cases j <;> simp [opposite, map_smul]
  have hn (k : Space3) : nullVec (R k) = reserveRotateFour R (nullVec k) := by
    simp [reserveRotateFour, nullVec]
  change R (boostTo P (nullVec (opposite (invariantMass P) a.val j))).2 =
    (boostTo (reserveRotateFour R P) (nullVec
      (opposite (invariantMass (reserveRotateFour R P)) (R a.val) j))).2
  rw [reserve_mass_rotate, hop, hn, reserve_boost_rotate]
  rfl

private theorem scalarTest_rotate (R : VacancyRotation) (u : C(Angle, ℂ))
    {m δ : ℝ} (hm : 0 < m) (hδm : δ < m/4) (k : Shell 2) (i : Spins 2) :
    scalarTest m δ (u.comp (subleadingAngleRotation R)) k i =
      scalarTest m δ u (R.val ∘ k) i := by
  have hw : restWeight m δ (total (R.val ∘ k)) = restWeight m δ (total k) := by
    rw [reserve_total_rotate]
    simp [restWeight, reserveRotateFour, Prod.norm_def]
  by_cases hP : total k ∈ futureCone
  · have hRP : reserveRotateFour R.val (total k) ∈ futureCone := by
      simpa [futureCone, reserveRotateFour] using hP
    obtain ⟨a, ha⟩ := pair_has_restAngle k hP
    have ha' : mixedScalarAngle k = a := by
      have h : mixedScalarAngle (boostedRestPair (total k) a) = a :=
        mixedTest_angle_boostedRestPair (total k) hP a
      rwa [← ha] at h
    have hRot : R.val ∘ k =
        boostedRestPair (reserveRotateFour R.val (total k)) (angleIsometry R.val a) :=
      congrArg (fun q => R.val ∘ q) ha |>.trans (boostedRestPair_rotation R.val (total k) a)
    have hb' : mixedScalarAngle (R.val ∘ k) = angleIsometry R.val a := by
      rw [hRot]
      exact mixedTest_angle_boostedRestPair _ hRP _
    by_cases hi : ScalarModel.allScalar i
    · simp only [scalarTest, ite_eq_left hi, hw]
      change (restWeight m δ (total k) : ℂ) * u (angleIsometry R.val (mixedScalarAngle k)) =
        (restWeight m δ (total k) : ℂ) * u (mixedScalarAngle (R.val ∘ k))
      rw [ha', hb']
    · simp [scalarTest, hi]
  · have hz : restWeight m δ (total k) = 0 :=
      narrowBand_zero (fun hmem => hP (narrowBand_bounds hm hδm hmem).1)
    simp [scalarTest, hw, hz]

private theorem symmetrize_cartesian_scalarTest_rotate (c : Constants)
    (R : VacancyRotation) (u : C(Angle, ℂ)) {m δ : ℝ} (hm : 0 < m) (hδm : δ < m/4)
    (k : Shell 2) : symmetrize (cartesian c (scalarTest m δ (u.comp (subleadingAngleRotation R)))) k =
      symmetrize (cartesian c (scalarTest m δ u)) (R.val ∘ k) := by
  have hc (q : Shell 2) (i : Spins 2) :
      cartesian c (scalarTest m δ (u.comp (subleadingAngleRotation R))) q i =
        cartesian c (scalarTest m δ u) (R.val ∘ q) i := by
    have hscale : c.hbar • (R.val ∘ q) = R.val ∘ (c.hbar • q) := by
      funext j
      simp [Pi.smul_apply]
    have hj : jac c (R.val ∘ (c.hbar • q)) = jac c (c.hbar • q) := by
      simp only [jac, Function.comp_apply, LinearIsometryEquiv.norm_map]
    rw [cartesian, cartesian, hscale, hj, scalarTest_rotate R u hm hδm]
  funext i
  unfold symmetrize
  simp_rw [hc]
  rfl

private theorem spinMix_symmetrize_scalarTest (c : Constants) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (m δ : ℝ) (u : Angle → ℂ) (k : Shell 2) (i : Spins 2) :
    spinMix R (symmetrize (cartesian c (scalarTest m δ u)) k) i =
      symmetrize (cartesian c (scalarTest m δ u)) k i := by
  let f := symmetrize (cartesian c (scalarTest m δ u)) k
  have he : f = fun j => if j = ReferencePair.scalarSpin then f ReferencePair.scalarSpin else 0 := by
    funext j
    by_cases hj : j = ReferencePair.scalarSpin
    · simp [hj]
    · have hz (σ : Equiv.Perm (Fin 2)) : ¬ ScalarModel.allScalar (j ∘ σ) := by
        intro h
        apply hj
        funext l
        change j l = sc
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm l)
      simp [f, hj, symmetrize, cartesian, scalarTest, hz]
  change spinMix R f i = f i
  rw [he, ReferencePair.spinMix_scalar]

private theorem scalarTest_inject_rotation {c : Constants} {x : Realized c}
    (p : Packets x) {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδm : δ < m/4)
    (R : VacancyRotation) (u : C(Angle, ℂ)) (hu : symmetricAngle u) :
    x.F.boost (AnnularFrame.spatialRotationLorentz R)
      (p.inject 2 (scalarTest m δ (u.comp (subleadingAngleRotation R)))) =
        p.inject 2 (scalarTest m δ u) := by
  let A := AnnularFrame.spatialRotationLorentz R
  let ur := u.comp (subleadingAngleRotation R)
  let v := p.inject 2 (scalarTest m δ ur)
  have hA := AnnularFrame.spatialRotationLorentz_rest R
  have hR := AnnularFrame.spatialRotationLorentz_rotation R
  have hO := scalarTest_ordered c hm hδ hδm hu
  have hOR := scalarTest_ordered c hm hδ hδm (symmetricAngle_rotation R u hu)
  apply wave_extensionality x.F
  intro n
  let J (n : ℕ) := vacancyShellIsometry R.val.symm n
  have hboost (n : ℕ) : ∀ᵐ k ∂volume, ∀ i : Spins n,
      x.F.wave n (x.F.boost A v) k i = spinMix R.val (x.F.wave n v (J n k)) i := by
    simpa only [A, J, hR] using wave_boost_rest x.F A hA n v
  by_cases hn : 2 = n
  · subst n
    have hJ := (vacancyShellIsometry_measurePreserving R.val.symm 2).quasiMeasurePreserving
    filter_upwards [hboost 2, hJ.ae (p.same 2 (scalarTest m δ ur) hOR),
      p.same 2 (scalarTest m δ u) hO] with k hk hrot hplain
    have hJk : R.val ∘ J 2 k = k := funext fun i => R.val.apply_symm_apply (k i)
    funext i
    rw [hk i, show x.F.wave 2 v (J 2 k) = _ from hrot, hplain,
      spinMix_symmetrize_scalarTest, symmetrize_cartesian_scalarTest_rotate c R u hm hδm, hJk]
  · have hJ := (vacancyShellIsometry_measurePreserving R.val.symm n).quasiMeasurePreserving
    filter_upwards [hboost n, hJ.ae (p.others 2 (scalarTest m δ ur) hOR n hn),
      p.others 2 (scalarTest m δ u) hO n hn] with k hk hrot hplain
    funext i
    rw [hk i, show x.F.wave n v (J n k) = _ from hrot, hplain]
    simp [spinMix]

namespace SmoothMixedCollision

/-- The fixed-total scalar collision form is invariant under simultaneous
proper rotations of both angular tests. -/
theorem scalarTest_rotation {c : Constants} {A : CollisionData} {T : ℝ}
    (D : SmoothMixedCollision c A T) {x : Realized c} {p : Packets x}
    (h : FullCollisionCoreBounds p (adjusted A D.adjustment))
    (g : GeneratorLaw p (adjusted A D.adjustment) true) {ξ : ℝ} (hξ : 0 < ξ)
    (s : ℝ) (R : VacancyRotation) (u v : C(Angle, ℂ))
    (hu : symmetricAngle u) (hv : symmetricAngle v) :
    let P := physicalRestCentre c ⟨ξ,hξ⟩
    let G := (fixedTotalRestGroup P P.property (D.groups P)).U s
    ⟪subleadingRest (v.comp (subleadingAngleRotation R)),
      G (subleadingRest (u.comp (subleadingAngleRotation R)))⟫_ℂ =
      ⟪subleadingRest v, G (subleadingRest u)⟫_ℂ := by
  intro P G
  let m := c.mass * Real.sqrt ξ
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.mpr hξ)
  have hplain := D.tendsto_scalarTest_collision g hξ s hu hv
  have hrot := D.tendsto_scalarTest_collision g hξ s
    (symmetricAngle_rotation R u hu) (symmetricAngle_rotation R v hv)
  refine tendsto_nhds_unique (hrot.congr' ?_) hplain
  filter_upwards [Ioo_mem_nhdsGT (show 0 < m/4 by positivity)] with δ hδ
  let L := AnnularFrame.spatialRotationLorentz R
  let z := p.inject 2 (scalarTest m δ (v.comp (subleadingAngleRotation R)))
  let y := p.inject 2 (scalarTest m δ (u.comp (subleadingAngleRotation R)))
  change ⟪z, collision x s y⟫_ℂ =
    ⟪p.inject 2 (scalarTest m δ v), collision x s (p.inject 2 (scalarTest m δ u))⟫_ℂ
  rw [← (x.F.boost L).inner_map_map z (collision x s y),
    ← collision_boost_of_graph (h.generator_boost g) s L y]
  rw [scalarTest_inject_rotation p hm hδ.1 hδ.2 R v hv,
    scalarTest_inject_rotation p hm hδ.1 hδ.2 R u hu]

end SmoothMixedCollision

end QG.Scalar.Scattering
