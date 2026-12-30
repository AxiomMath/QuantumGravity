import QG.Scalar.Scattering.Reserves.ReserveAxialHalfLane
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation

/-! Joint rotations of the Cartesian momenta and both physical tensor indices. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay CellProfiles
open QG.Scalar.Binding
open BindingSourceRotation (spinMix spinWeight spinEntry wave_boost_rest transportFibre_rest)
open private spinAction_componentTransport spinAction_comp spinProduct_comp spinMatrixComp
  from QG.Scalar.Scattering.LateTime.Groups.LogMassSpin
open private transport_const_mul boostTo_scaled_restShape from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}

private theorem reserve_transport_compose (A B : Lorentz) {q : Shell n}
    (hq : ∀ i, q i ≠ 0) (u : Spins n → ℂ) :
    transport A.L (fun i => momentumMap B (q i)) (transport B.L q u) =
      transport (composeBoost A B).L q u := by
  let C (l : Fin n) := componentTransport B.L (q l)
  let D (l : Fin n) := componentTransport A.L (momentumMap B (q l))
  let E (l : Fin n) := componentTransport (composeBoost A B).L (q l)
  change spinProduct D (spinProduct C u) = spinProduct E u
  rw [spinProduct_comp]
  congr 1
  funext l b a
  let d : Component → ℂ := fun i => if i = b then 1 else 0
  have he : spinAction (D l) (spinAction (C l) d) = spinAction (E l) d := by
    simp only [C, D, E, spinAction_componentTransport]
    exact transportFibre_compose A B (hq l) d
  rw [spinAction_comp] at he
  simpa [spinAction, d, mul_ite] using congrFun he a

private theorem reserve_spinMix_transport (A : Lorentz) (hA : A.L (1,0) = (1,0))
    {k : Shell n} {u : Spins n → ℂ} (hu : SpinScreened k u) :
    spinMix (vacancyLorentzRotation A hA).val u = transport A.L k u := by
  refine (spinProduct_congr_screen (fun _ b a => spinEntry (vacancyLorentzRotation A hA).val a b)
    (fun l => componentTransport A.L (k l)) hu ?_)
  intro l g hg
  rw [spinAction_componentTransport]
  funext a
  exact (transportFibre_rest A hA hg a).symm

private def reserveRotateFour (R : Space3 ≃ₗᵢ[ℝ] Space3) (P : Four) : Four := (P.1, R P.2)

private theorem reserve_total_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell n) :
    total (R ∘ k) = reserveRotateFour R (total k) := by
  apply Prod.ext <;> simp [total, reserveRotateFour, nullVec, Prod.fst_sum, Prod.snd_sum, map_sum]

private theorem reserve_mass_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (P : Four) :
    invariantMass (reserveRotateFour R P) = invariantMass P := by
  simp [invariantMass, minkowski, reserveRotateFour]

private theorem reserve_boost_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (P k : Four) :
    boostTo (reserveRotateFour R P) (reserveRotateFour R k) = reserveRotateFour R (boostTo P k) := by
  unfold boostTo
  rw [reserve_mass_rotate R P]
  apply Prod.ext <;> simp [reserveRotateFour, R.inner_map_map, map_add, map_smul]

private theorem reserve_restShape_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell n) :
    restShape (R ∘ k) = R ∘ restShape k := by
  funext i
  have hrest : rest (reserveRotateFour R (total k)) (reserveRotateFour R (nullVec (k i))) =
      reserveRotateFour R (rest (total k) (nullVec (k i))) := by
    simpa only [rest, reserveRotateFour, map_neg] using
      reserve_boost_rotate R ((total k).1, -(total k).2) (nullVec (k i))
  have hn : nullVec ((R ∘ k) i) = reserveRotateFour R (nullVec (k i)) := by
    simp [nullVec, reserveRotateFour]
  simp only [restShape, Function.comp_apply]
  rw [reserve_total_rotate, reserve_mass_rotate, show nullVec (R (k i)) = _ from hn, hrest]
  simp [reserveRotateFour]

private theorem reserve_massShell_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell n) :
    massShell (R ∘ k) ↔ massShell k := by
  unfold massShell
  rw [reserve_total_rotate, reserve_mass_rotate]
  simp

private theorem reserve_boost_transport_rotate (A : Lorentz) (hA : A.L (1,0) = (1,0))
    {k : Shell n} (hk : massShell k) (u : Spins n → ℂ) :
    let R := (vacancyLorentzRotation A hA).val
    transport A.L k (transport (boostTo (total k)) (restShape k) u) =
      transport (boostTo (total (R ∘ k))) (restShape (R ∘ k)) (transport A.L (restShape k) u) := by
  let R := (vacancyLorentzRotation A hA).val
  let k' := R ∘ k
  let P := total k
  let P' := total k'
  let q := restShape k
  let B := pairBoost P (future_total_of_massShell hk)
  let B' := pairBoost P' (future_total_of_massShell ((reserve_massShell_rotate R k).2 hk))
  have hcomp : (composeBoost A B).L = (composeBoost B' A).L := by
    ext z : 1
    change A.L (boostTo P z) = boostTo P' (A.L z)
    rw [vacancyLorentzRotation_apply A hA, vacancyLorentzRotation_apply A hA,
      show P' = reserveRotateFour R P from reserve_total_rotate R k]
    exact (reserve_boost_rotate R P z).symm
  have hq : ∀ i, q i ≠ 0 := restShape_leg_ne_zero hk
  have hm : 0 < invariantMass P := hk.2
  have hmomentum : (fun i => momentumMap B ((invariantMass P • q) i)) = k := boostTo_scaled_restShape hk
  have hrot : (fun i => momentumMap A ((invariantMass P • q) i)) =
      invariantMass P • (R ∘ q) := by
    funext i
    simp [momentumMap, vacancyLorentzRotation_apply A hA, R, nullVec]
  change transport A.L k (transport B.L q u) =
    transport B'.L (restShape k') (transport A.L q u)
  rw [reserve_restShape_rotate]
  calc
    _ = transport A.L (fun i => momentumMap B ((invariantMass P • q) i))
        (transport B.L (invariantMass P • q) u) := by
      rw [hmomentum, transport_lorentz_smul_momenta _ hm]
    _ = transport (composeBoost A B).L (invariantMass P • q) u :=
      reserve_transport_compose A B (fun i => smul_ne_zero hm.ne' (hq i)) u
    _ = transport B'.L (fun i => momentumMap A ((invariantMass P • q) i))
        (transport A.L (invariantMass P • q) u) := by
      rw [reserve_transport_compose B' A (q := invariantMass P • q) (fun i => smul_ne_zero hm.ne' (hq i)), hcomp]
    _ = _ := by rw [hrot, transport_lorentz_smul_momenta _ hm, transport_lorentz_smul_momenta _ hm]

private def reserveRotateShape (A : Lorentz) (hA : A.L (1,0) = (1,0)) (u : ShapeField n) :
    ShapeField n :=
  let R := (vacancyLorentzRotation A hA).val
  fun P q => transport A.L (R.symm ∘ q) (u (R.symm P) (R.symm ∘ q))

private theorem reserve_profile_rotate_forward (A : Lorentz) (hA : A.L (1,0) = (1,0))
    (p : Profile c M ϑ j) (u : ShapeField n) (k : Shell n)
    (hp : ∀ P, p.value ((vacancyLorentzRotation A hA).val P) = p.value P) :
    let R := (vacancyLorentzRotation A hA).val
    transport A.L k (transportedProfile p u k) =
      transportedProfile p (reserveRotateShape A hA u) (R ∘ k) := by
  let R := (vacancyLorentzRotation A hA).val
  change _ = transportedProfile p (reserveRotateShape A hA u) (R ∘ k)
  by_cases hk : massShell k
  · have hpr : transportedProfile p u k = fun i =>
        (p.value (total k).2 (logCoordinate ϑ (total k)) : ℂ) *
          transport (boostTo (total k)) (restShape k) (u (total k).2 (restShape k)) i /
            (halfDensity n (invariantMass (total k)) (total k).1 : ℂ) := by
      funext i
      simp only [transportedProfile, ite_eq_left hk]
    rw [hpr]
    funext i
    simp only [transportedProfile, ite_eq_left ((reserve_massShell_rotate R k).2 hk)]
    rw [reserve_total_rotate, reserve_mass_rotate, reserve_restShape_rotate]
    have hq := reserve_boost_transport_rotate A hA hk (u (total k).2 (restShape k))
    dsimp only at hq
    rw [reserve_total_rotate, reserve_restShape_rotate] at hq
    have hq' : R.symm ∘ (R ∘ restShape k) = restShape k :=
      funext fun i => R.symm_apply_apply (restShape k i)
    have hlog : logCoordinate ϑ (reserveRotateFour R (total k)) = logCoordinate ϑ (total k) := by
      unfold logCoordinate
      rw [reserve_mass_rotate]
    rw [hlog]
    change _ = (p.value (R (total k).2) (logCoordinate ϑ (total k)) : ℂ) *
        transport (boostTo (reserveRotateFour R (total k))) (R ∘ restShape k)
          (transport A.L (R.symm ∘ (R ∘ restShape k))
            (u (R.symm (R (total k).2)) (R.symm ∘ (R ∘ restShape k)))) i /
        (halfDensity n (invariantMass (total k)) (total k).1 : ℂ)
    have hpR := hp (total k).2
    change p.value (R (total k).2) = p.value (total k).2 at hpR
    rw [hpR, R.symm_apply_apply, hq']
    let a := (p.value (total k).2 (logCoordinate ϑ (total k)) : ℂ)
    let d := (halfDensity n (invariantMass (total k)) (total k).1 : ℂ)
    let w := transport (boostTo (total k)) (restShape k) (u (total k).2 (restShape k))
    have hform : (fun i => a * w i / d) = fun i => (a / d) * w i := by funext i; ring
    change transport A.L k (fun i => a * w i / d) i = _
    rw [hform, transport_const_mul]
    have he := congrFun hq i
    change (a / d) * transport A.L k w i = _
    rw [he]
    change (a / d) * _ = a * _ / d
    ring
  · have hk' := mt (reserve_massShell_rotate R k).1 hk
    funext i
    simp [transportedProfile, hk, hk', transport]

private theorem reserve_cartesian_rotate_forward (A : Lorentz) (hA : A.L (1,0) = (1,0))
    (p : Profile c M ϑ j) (u : ShapeField n) (k : Shell n)
    (hp : ∀ P, p.value ((vacancyLorentzRotation A hA).val P) = p.value P)
    (hs : SpinScreened k (cartesian c (transportedProfile p u) k)) :
    let R := (vacancyLorentzRotation A hA).val
    spinMix R (cartesian c (transportedProfile p u) k) =
      cartesian c (transportedProfile p (reserveRotateShape A hA u)) (R ∘ k) := by
  let R := (vacancyLorentzRotation A hA).val
  have hscale : c.hbar • (R ∘ k) = R ∘ (c.hbar • k) := by funext i; simp [Pi.smul_apply]
  have hj : jac c (R ∘ (c.hbar • k)) = jac c (c.hbar • k) := by simp [jac, norm_smul]
  change spinMix R _ = cartesian c _ (R ∘ k)
  rw [reserve_spinMix_transport A hA hs]
  unfold cartesian
  rw [hscale, hj]
  have hmul {w : Spins n → ℂ} : (fun i => w i / (jac c (c.hbar • k) : ℂ)) =
      fun i => (jac c (c.hbar • k) : ℂ)⁻¹ * w i := by funext i; rw [div_eq_inv_mul]
  rw [hmul, hmul]
  funext i
  rw [transport_const_mul]
  have h := transport_lorentz_smul_momenta A c.quantum k
    (transportedProfile p u (c.hbar • k))
  rw [← h, reserve_profile_rotate_forward A hA p u _ hp]

/-- The actual Fock rotation preserves the closed tensor-profile lane. -/
theorem reserveTensorRange_rotate (x : Realized c) (p : Profile c M ϑ j)
    (A : Lorentz) (hA : A.L (1,0) = (1,0))
    (hp : ∀ P, p.value ((vacancyLorentzRotation A hA).val P) = p.value P)
    {U : Space3 → Set (Shell n)}
    (hU : ∀ P q, (vacancyLorentzRotation A hA).val ∘ q ∈ U ((vacancyLorentzRotation A hA).val P) ↔ q ∈ U P)
    {v : x.H.E} (hv : tensorRange x p U v) : tensorRange x p U (x.F.boost A v) := by
  let R := (vacancyLorentzRotation A hA).val
  obtain ⟨hz,u,hu,hw⟩ := hv
  refine ⟨?_, reserveRotateShape A hA u, ?_, ?_⟩
  · intro l hl
    let J := vacancyShellIsometry R.symm l
    have he := (vacancyShellIsometry_measurePreserving R.symm l).quasiMeasurePreserving.ae (hz l hl)
    filter_upwards [wave_boost_rest x.F A hA l v, he] with k hk hzero
    change x.F.wave l v (J k) = 0 at hzero
    funext i
    rw [hk, hzero]
    simp [spinMix]
  · intro P q hq
    have hU' := hU (R.symm P) (R.symm ∘ q)
    have he : R ∘ (R.symm ∘ q) = q := funext fun i => R.apply_symm_apply (q i)
    change R ∘ (R.symm ∘ q) ∈ U (R (R.symm P)) ↔ _ at hU'
    rw [he, R.apply_symm_apply] at hU'
    funext i
    simp [reserveRotateShape, R, hu _ _ (mt hU'.2 hq), transport]
  · let J := vacancyShellIsometry R.symm n
    let hJ := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving
    filter_upwards [wave_boost_rest x.F A hA n v, hJ.ae hw, hJ.ae (x.F.valid n v).2.2]
      with k hk he hs
    change x.F.wave n v (J k) = cartesian c (transportedProfile p u) (J k) at he
    have hs' : SpinScreened (J k) (cartesian c (transportedProfile p u) (J k)) := by
      rw [← he]
      exact fun l i => hs i l
    have hrot := reserve_cartesian_rotate_forward A hA p u (J k) hp hs'
    have hJk : R ∘ J k = k := funext fun i => R.apply_symm_apply (k i)
    change spinMix R (cartesian c (transportedProfile p u) (J k)) =
      cartesian c (transportedProfile p (reserveRotateShape A hA u)) (R ∘ J k) at hrot
    rw [hJk] at hrot
    funext i
    rw [hk, he]
    exact congrFun hrot i

theorem reserveHalfLane_rotate (x : Realized c) (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (right : Bool)
    (A : Lorentz) (hA : A.L (1,0) = (1,0)) {v : x.H.E}
    (hv : v ∈ (reserveHalfLane x C ϑ j m hfloor right).range) :
    x.F.boost A v ∈ (reserveHalfLane x C ϑ j m hfloor right).range :=
  let R := (vacancyLorentzRotation A hA).val
  let lane := reserveHalfLane x C ϑ j m hfloor right
  (lane.exactRange _).mpr (reserveTensorRange_rotate x _ A hA
    (fun P => largeProfile_radial c M ϑ j m (R P) P (R.norm_map P))
    (reserveHalfShapes_joint_rotate C R right) ((lane.exactRange v).mp hv))

end QG.Scalar.Scattering
