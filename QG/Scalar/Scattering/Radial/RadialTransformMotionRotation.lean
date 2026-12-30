import QG.Scalar.Scattering.Radial.RadialTransformMotionScalar
import QG.Scalar.Scattering.Reserves.ReserveHalfRotation

/-! Equivariance of the sharp excision under rest-fixing Lorentz transformations. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel hiding transform
open Boson Canonical.LogMass QG.Scalar.Binding
open BindingSourceRotation (spinMix spinWeight)
open private reserveRotateFour reserve_total_rotate reserve_mass_rotate reserve_boost_rotate
  reserve_restShape_rotate reserve_massShell_rotate reserve_transport_compose
  reserve_spinMix_transport reserve_boost_transport_rotate from
    QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private transport_const_mul spinScreened_integral nullVec_pos_smul from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
open private ae_occupationPacket_of_cartesian from QG.Scalar.Scattering.Radial.OccupationRadialValid
open private ae_physical principal_physical from QG.Scalar.Scattering.Radial.RadialTransformMotionScalar

private theorem spinMix_mul {n : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3) (z : ℂ) (u : Spins n → ℂ) :
    spinMix R (fun i => z * u i) = fun i => z * spinMix R u i := by
  funext i
  simp only [spinMix, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem rotate_rest (R : Space3 ≃ₗᵢ[ℝ] Space3) (P k : Four) :
    rest (reserveRotateFour R P) (reserveRotateFour R k) = reserveRotateFour R (rest P k) := by
  simpa only [rest, reserveRotateFour, map_neg] using reserve_boost_rotate R (P.1, -P.2) k

private theorem shellAt_rotate {n : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3) (q : Shell n)
    (m : ℝ) (P : Four) :
    shellAt (R ∘ q) m (reserveRotateFour R P) = R ∘ shellAt q m P := by
  funext l
  have h : m • nullVec ((R ∘ q) l) = reserveRotateFour R (m • nullVec (q l)) := by
    simp [reserveRotateFour, nullVec, Prod.smul_mk, map_smul]
  rw [shellAt, h, reserve_boost_rotate]
  rfl

private theorem rest_transport_rotate (A : Lorentz) (hA : A.L (1,0) = (1,0))
    (P : Four) (hP : P ∈ futureCone) {n : ℕ} {k : Shell n} (hk : ∀ l, k l ≠ 0)
    (u : Spins n → ℂ) :
    let R := (vacancyLorentzRotation A hA).val
    transport (rest (reserveRotateFour R P)) (R ∘ k) (transport A.L k u) =
      transport A.L (fun l => (rest P (nullVec (k l))).2) (transport (rest P) k u) := by
  let R := (vacancyLorentzRotation A hA).val
  let P' := reserveRotateFour R P
  have hP' : P' ∈ futureCone := by
    change ‖R P.2‖ < P.1
    rwa [R.norm_map]
  let B := inverseBoost (pairBoost P hP)
  let B' := inverseBoost (pairBoost P' hP')
  have hm : (fun l => momentumMap A (k l)) = R ∘ k := by
    funext l
    simp only [momentumMap, vacancyLorentzRotation_apply A hA, Function.comp_apply, R]
    rfl
  have hcomp : (composeBoost B' A).L = (composeBoost A B).L := by
    ext z : 1
    change rest P' (A.L z) = A.L (rest P z)
    rw [vacancyLorentzRotation_apply A hA z, vacancyLorentzRotation_apply A hA (rest P z)]
    exact rotate_rest R P z
  change transport B'.L (R ∘ k) (transport A.L k u) =
    transport A.L (fun l => momentumMap B (k l)) (transport B.L k u)
  rw [← hm, reserve_transport_compose B' A hk, reserve_transport_compose A B hk, hcomp]

private theorem restWave_rotate (A : Lorentz) (hA : A.L (1,0) = (1,0))
    (c : Constants) (ϑ : Cutoff) (P : Space3) {n : ℕ} (q : Shell n) (hq : ∀ i, q i ≠ 0)
    (u : Sector n) (y : ℝ)
    (hu : let k := shellAt q (massAt ϑ y) (momentumAt ϑ P y); SpinScreened k (u k)) :
    let R := (vacancyLorentzRotation A hA).val
    restWave ϑ (R P) (R ∘ q) ((RadialMotion.rotate A hA).onSector c u) y =
      spinMix R (restWave ϑ P q u y) := by
  let R := (vacancyLorentzRotation A hA).val
  let Y := momentumAt ϑ P y
  let m := massAt ϑ y
  let k := shellAt q m Y
  have hm : 0 < m := mul_pos ϑ.massUnit_pos (Real.exp_pos y)
  have hY := momentumAt_future ϑ P y
  have hk (l : Fin n) : k l ≠ 0 := by
    change (boostTo Y (m • nullVec (q l))).2 ≠ 0
    rw [← nullVec_pos_smul hm]
    exact momentum_ne_zero (pairBoost Y hY) (smul_ne_zero hm.ne' (hq l))
  have hY' : momentumAt ϑ (R P) y = reserveRotateFour R Y := by
    simp [momentumAt, reserveRotateFour, Y, R.norm_map]
  have hi : vacancyShellIsometry R.symm n (R ∘ k) = k :=
    funext fun l => R.symm_apply_apply (k l)
  have htr := rest_transport_rotate A hA Y hY hk (u k)
  change transport (rest (reserveRotateFour R Y)) (R ∘ k) (transport A.L k (u k)) =
    transport A.L (fun l => (rest Y (nullVec (k l))).2) (transport (rest Y) k (u k)) at htr
  rw [← reserve_spinMix_transport A hA hu,
    ← reserve_spinMix_transport A hA (transport_rest_screen Y hY hk hu)] at htr
  funext i
  change restWave ϑ (R P) (R ∘ q) ((RadialMotion.rotate A hA).onSector c u) y i =
    spinMix R (restWave ϑ P q u y) i
  simp only [restWave, hY', shellAt_rotate]
  change (halfDensity n m Y.1 : ℂ) * transport (rest (reserveRotateFour R Y)) (R ∘ k)
    (spinMix R (u (vacancyShellIsometry R.symm n (R ∘ k)))) i =
      spinMix R (fun j => (halfDensity n m Y.1 : ℂ) * transport (rest Y) k (u k) j) i
  rw [hi, spinMix_mul, htr]

private theorem reconstruct_rotate (A : Lorentz) (hA : A.L (1,0) = (1,0))
    {n : ℕ} {p : Shell n} (hp : massShell p) {a : Spins n → ℂ}
    (ha : SpinScreened (restShape p) a) :
    let R := (vacancyLorentzRotation A hA).val
    radialReconstruct (R ∘ p) (spinMix R a) = spinMix R (radialReconstruct p a) := by
  let R := (vacancyLorentzRotation A hA).val
  have h := reserve_boost_transport_rotate A hA hp a
  change transport A.L p (transport (boostTo (total p)) (restShape p) a) =
    transport (boostTo (total (R ∘ p))) (restShape (R ∘ p)) (transport A.L (restShape p) a) at h
  rw [← reserve_spinMix_transport A hA ha] at h
  rw [reserve_total_rotate, reserve_restShape_rotate] at h
  funext i
  change radialReconstruct (R ∘ p) (spinMix R a) i = spinMix R (radialReconstruct p a) i
  rw [reserve_spinMix_transport A hA (radialReconstruct_screen hp ha)]
  let d : ℂ := halfDensity n (invariantMass (total p)) (total p).1
  have he : radialReconstruct p a =
      fun j => d⁻¹ * transport (boostTo (total p)) (restShape p) a j :=
    funext fun j => div_eq_inv_mul _ _
  rw [he, transport_const_mul, h]
  simp only [radialReconstruct, reserve_total_rotate, reserve_mass_rotate, reserve_restShape_rotate,
    d, div_eq_inv_mul]
  rfl

private theorem slice_input_screen (c : Constants) (ϑ : Cutoff)
    {n : ℕ} {u : Sector (2+n)} (hu : Ordered (cartesian c u)) :
    ∀ᵐ p ∂volume, ∀ᵐ y : ℝ ∂volume,
      let k := shellAt (restShape p) (massAt ϑ y) (momentumAt ϑ (total p).2 y)
      SpinScreened k (u k) := by
  have hs : ∀ᵐ k ∂volume, SpinScreened k (cartesian c u k) :=
    hu.2.mono fun _ hk l i => hk i l
  have hp : ∀ᵐ p ∂occupationPacketMeasure n, SpinScreened p (u p) := by
    filter_upwards [ae_occupationPacket_of_cartesian c n hs, ae_invariant_cartesian c n u]
      with p h he
    rw [← he]
    exact spinScreened_const_mul _ ((spinScreened_smul_momenta_iff (inv_ne_zero c.quantum.ne')).mp h)
  have h : ∀ᵐ z : OccupationLogMassSpace n ∂occupationLogMassProduct n, ∀ᵐ y : ℝ ∂volume,
      let k := shellAt z.1.2 (massAt ϑ y) (momentumAt ϑ z.1.1 y)
      SpinScreened k (u k) := quasiMeasurePreserving_fst.ae
    (ae_ae_of_ae_prod ((quasiMeasurePreserving_occupationLogMassShell ϑ n).ae hp))
  exact ae_physical c (ae_occupationLogMassCoordinates_cartesian c ϑ n h)

private theorem truncated_rotate (A : Lorentz) (hA : A.L (1,0) = (1,0))
    (c : Constants) (ϑ : Cutoff) (w : Option ℝ) {n : ℕ} (u : Sector n) {p : Shell n}
    (hp : 2 ≤ n ∧ massShell p) (ε : ℝ)
    (hi : ∀ j, IntegrableOn (radialIntegrand ϑ w u p j) (excision (logCoordinate ϑ (total p)) ε))
    (hs : ∀ᵐ y ∂volume.restrict (excision (logCoordinate ϑ (total p)) ε),
      let k := shellAt (restShape p) (massAt ϑ y) (momentumAt ϑ (total p).2 y)
      SpinScreened k (u k)) :
    let R := (vacancyLorentzRotation A hA).val
    truncated ϑ w ε ((RadialMotion.rotate A hA).onSector c u) (R ∘ p) =
      spinMix R (truncated ϑ w ε u p) := by
  let R := (vacancyLorentzRotation A hA).val
  have hp' : 2 ≤ n ∧ massShell (R ∘ p) := ⟨hp.1, (reserve_massShell_rotate R p).2 hp.2⟩
  have hlog : logCoordinate ϑ (total (R ∘ p)) = logCoordinate ϑ (total p) := by
    simp only [logCoordinate, reserve_total_rotate, reserve_mass_rotate]
  have ha : SpinScreened (restShape p) (radialSliceIntegral ϑ w u p ε) := by
    apply spinScreened_integral _ hi
    filter_upwards [hs] with y hy
    exact spinScreened_const_mul _ (restWave_screen ϑ (total p).2
      (restShape_leg_ne_zero hp.2) u y hy)
  have he : radialSliceIntegral ϑ w ((RadialMotion.rotate A hA).onSector c u) (R ∘ p) ε =
      spinMix R (radialSliceIntegral ϑ w u p ε) := by
    funext i
    simp only [radialSliceIntegral, hlog]
    trans ∫ y in excision (logCoordinate ϑ (total p)) ε,
        spinMix R (fun j => radialIntegrand ϑ w u p j y) i
    · apply integral_congr_ae
      filter_upwards [hs] with y hy
      have hlog' : logCoordinate ϑ (reserveRotateFour R (total p)) = logCoordinate ϑ (total p) := by
        simp only [logCoordinate, reserve_mass_rotate]
      simp only [radialIntegrand, reserve_total_rotate, hlog', reserve_restShape_rotate]
      change (kernel ϑ w (logCoordinate ϑ (total p)) y : ℂ) *
        restWave ϑ (R (total p).2) (R ∘ restShape p)
          ((RadialMotion.rotate A hA).onSector c u) y i = _
      rw [restWave_rotate A hA c ϑ _ _ (restShape_leg_ne_zero hp.2) u y hy, spinMix_mul]
    · simp only [spinMix]
      rw [integral_finsetSum _ (fun j _ => (hi j).const_mul _)]
      simp only [integral_const_mul, radialSliceIntegral]
  change truncated ϑ w ε ((RadialMotion.rotate A hA).onSector c u) (R ∘ p) =
    spinMix R (truncated ϑ w ε u p)
  rw [truncated_eq_radialReconstruct ϑ w hp', truncated_eq_radialReconstruct ϑ w hp, he]
  exact reconstruct_rotate A hA hp.2 ha

private theorem transform_rotate (c : Constants) (ϑ : Cutoff) {w : Option ℝ}
    (hw : WidthValid w) {n : ℕ} {u : Sector (2+n)} (hu : Ordered (cartesian c u))
    (A : Lorentz) (hA : A.L (1,0) = (1,0)) :
    transform ϑ w ((RadialMotion.rotate A hA).onSector c u) =ᵐ[volume]
      (RadialMotion.rotate A hA).onSector c (transform ϑ w u) := by
  let R := (vacancyLorentzRotation A hA).val
  let U := (RadialMotion.rotate A hA).onSector c u
  have he : ∀ᵐ p ∂volume, transform ϑ w U (R ∘ p) = spinMix R (transform ϑ w u p) := by
    filter_upwards [principal_physical c ϑ hw hu, ae_shell_massShell c (n := 2+n) (by omega),
      slice_input_screen c ϑ hu] with p hv hp hs
    have hgood : 2 ≤ 2+n ∧ massShell p := ⟨by omega, hp⟩
    have hp' : 2 ≤ 2+n ∧ massShell (R ∘ p) :=
      ⟨hgood.1, (reserve_massShell_rotate R p).2 hp⟩
    funext i
    have ht : Tendsto (fun ε => spinMix R (truncated ϑ w ε u p) i) (𝓝[>] 0)
        (𝓝 (spinMix R (transform ϑ w u p) i)) :=
      tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hv.2 j)
    have ht' : Tendsto (fun ε => truncated ϑ w ε U (R ∘ p) i) (𝓝[>] 0) _ :=
      ht.congr' ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).mono fun ε hε =>
        (congrFun (truncated_rotate A hA c ϑ w u hgood ε (hv.1 hgood ε hε)
          (ae_restrict_of_ae hs)) i).symm)
    exact (ite_eq_left hp').trans ht'.limUnder_eq
  filter_upwards [(vacancyShellIsometry_measurePreserving R.symm (2+n)).quasiMeasurePreserving.ae he]
    with p hp
  have h : R ∘ vacancyShellIsometry R.symm (2+n) p = p := funext fun i => R.apply_symm_apply (p i)
  rw [h] at hp
  exact hp

end QG.Scalar.Scattering.RadialMotion
