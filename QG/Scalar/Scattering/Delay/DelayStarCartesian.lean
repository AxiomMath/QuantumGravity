import QG.Scalar.Scattering.Delay.DelayStarReturn

/-! Identification of the signed active-star conjugates on physical Cartesian columns. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay Canonical.LogMass

variable {c : Constants} {x : Realized c}

open private RestBase SpectatorRest spectatorRestVolume restBaseVolume restAssoc
  append_swap_volume_preserving append_update_left from QG.Scalar.Scattering.Radial.RadialSpectator
open private maskedSpectator from QG.Scalar.Scattering.Delay.DelayStarSections
open private maskedStarRestLp from QG.Scalar.Scattering.Delay.DelayStarPhase
open private PairWithSpectators activeCartesianVolume activeRestCoordinates activeRestCoordinates_quasi
  spectatorRestReturn spectatorRestReturnLp spectatorRestReturn_memLp
  maskedStarRestEvolution maskedStarRestDifference maskedStarRestDifference_screen from QG.Scalar.Scattering.Delay.DelayStarReturn
open private radialReconstruct_pointwise_add radialReconstruct_pointwise_smul
  from QG.Scalar.Scattering.Radial.OccupationRadialValid

set_option maxHeartbeats 1500000

private theorem maskedSpectator_physical_screen (W : Windows) (n : ℕ)
    (v : x.H.E) (a : Spins n) :
    ∀ᵐ z : PairWithSpectators n ∂activeCartesianVolume n,
      SpinScreened (c.hbar • z.2) (maskedSpectator W n v a z.1 (c.hbar • z.2)) := by
  have ha := (append_swap_volume_preserving 2 n).quasiMeasurePreserving.ae (x.F.valid (2+n) v).2.2
  filter_upwards [ha] with z hz
  by_cases hm : Q₂ c W (2+n) (c.hbar • z.2)
  · have hh : SpinScreened z.2
        (fun i => x.F.wave (2+n) v (Fin.append z.2 z.1) (Fin.append i a)) := by
      intro j i
      have h := hz (Fin.append i a) (Fin.castAdd n j)
      simpa only [Fin.append_left, append_update_left] using h
    have hsc := (spinScreened_smul_momenta_iff c.quantum.ne').mpr hh
    have ht : maskedSpectator W n v a z.1 (c.hbar • z.2) = fun i =>
        (jac c (c.hbar • z.2) : ℂ) * x.F.wave (2+n) v (Fin.append z.2 z.1) (Fin.append i a) := by
      funext i
      simp only [maskedSpectator, restrictPair, hm, ite_true, spectator, invariant,
        inv_smul_smul₀ c.quantum.ne']
    rw [ht]
    exact spinScreened_const_mul _ hsc
  · have h : maskedSpectator W n v a z.1 (c.hbar • z.2) = 0 := by
      funext i
      simp only [maskedSpectator, restrictPair, hm, ite_false, Pi.zero_apply]
    rw [h]
    intro j i
    exact Boson.screen_zero _

private theorem activeCartesian_massShell (c : Constants) (n : ℕ) :
    ∀ᵐ z : PairWithSpectators n ∂activeCartesianVolume n, massShell (c.hbar • z.2) :=
  quasiMeasurePreserving_snd.ae
    ((quasiMeasurePreserving_smul (volume : Measure (Shell 2)) c.quantum.ne').ae
      (ae_shell_massShell c (n := 2) (by decide)))

private theorem maskedStarRestLp_return (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (v : x.H.E) (a : Spins n) :
    ∀ᵐ z : PairWithSpectators n ∂activeCartesianVolume n,
      radialReconstruct (c.hbar • z.2)
        (fun i => maskedStarRestLp ϑ W n v a i (activeRestCoordinates c ϑ n z)) =
      maskedSpectator W n v a z.1 (c.hbar • z.2) := by
  let f := maskedStarRestLp ϑ W n v a
  have hf : ∀ᵐ z ∂spectatorRestVolume 0 n, ∀ i : Spins 2,
      f i z = delayMaskedSpectatorRestWave ϑ W n v a z i :=
    ae_all_iff.mpr fun i => (delayMaskedSpectatorRestWave_memLp ϑ W n v a i).coeFn_toLp
  filter_upwards [(activeRestCoordinates_quasi c ϑ n).ae hf, activeCartesian_massShell c n,
    maskedSpectator_physical_screen W n v a] with z hz hp hs
  change radialReconstruct (c.hbar • z.2) (fun i => f i (activeRestCoordinates c ϑ n z)) = _
  rw [funext hz]
  exact radialReconstruct_restWave_at_total ϑ hp _ hs

private theorem maskedStarRestOp_return (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (v : x.H.E) (a : Spins n) :
    let μ := (volume : Measure (Shell n)).prod (restBaseVolume 0)
    ∀ᵐ z : PairWithSpectators n ∂activeCartesianVolume n,
      radialReconstruct (c.hbar • z.2) (fun i =>
        radialProductOperator μ (starRadialOperator ϑ) (maskedStarRestLp ϑ W n v a i)
          (activeRestCoordinates c ϑ n z)) =
      transform ϑ none (maskedSpectator W n v a z.1) (c.hbar • z.2) := by
  let μ := (volume : Measure (Shell n)).prod (restBaseVolume 0)
  let F (i : Spins 2) := radialProductOperator μ (starRadialOperator ϑ) (maskedStarRestLp ϑ W n v a i)
  have hexc : ∀ᵐ y ∂spectatorRestVolume 0 n, ∀ i : Spins 2,
      Tendsto (fun ε => productExcision ϑ none (fun z => delayMaskedSpectatorRestWave ϑ W n v a z i) ε y)
        (𝓝[>] 0) (𝓝 (F i y)) := by
    rw [ae_all_iff]
    intro i
    exact (ae_productExcision ϑ (show WidthValid none from trivial)
      (delayMaskedSpectatorRestWave_memLp ϑ W n v a i)).mono fun _ h => h.2
  filter_upwards [(activeRestCoordinates_quasi c ϑ n).ae hexc, activeCartesian_massShell c n]
    with z hz hp
  exact (transform_eq_radialReconstruct ϑ none ⟨by decide, hp⟩ (maskedSpectator W n v a z.1)
    (fun i => F i (activeRestCoordinates c ϑ n z)) hz).1.symm

private theorem maskedStarRestEvolution_return (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (v : x.H.E) (a : Spins n) (t : ℝ) :
    ∀ᵐ z : PairWithSpectators n ∂activeCartesianVolume n,
      radialReconstruct (c.hbar • z.2)
        (fun i => maskedStarRestEvolution ϑ W n v a t i (activeRestCoordinates c ϑ n z)) =
        forward c.hbar (-t) (total (c.hbar • z.2) + freeTotal c.hbar z.1).1 •
          transform ϑ none (maskedSpectator W n (x.F.free t v) a z.1) (c.hbar • z.2) := by
  have he := ae_all_iff.mpr fun i : Spins 2 => delayMaskedStar_rest_conjugate_ae ϑ W n v a i t
  filter_upwards [(activeRestCoordinates_quasi c ϑ n).ae he,
    maskedStarRestOp_return ϑ W n (x.F.free t v) a, activeCartesian_massShell c n] with z hz ho hp
  let q := c.hbar • z.2
  have hm : momentumAt ϑ (total q).2 (logCoordinate ϑ (total q)) = total q :=
    momentumAt_logCoordinate ϑ (total q) (future_total_of_massShell hp)
  let μ := (volume : Measure (Shell n)).prod (restBaseVolume 0)
  let u (i : Spins 2) := radialProductOperator μ (starRadialOperator ϑ)
    (maskedStarRestLp ϑ W n (x.F.free t v) a i) (activeRestCoordinates c ϑ n z)
  have hcol (i : Spins 2) : maskedStarRestEvolution ϑ W n v a t i (activeRestCoordinates c ϑ n z) =
      forward c.hbar (-t) (total q + freeTotal c.hbar z.1).1 * u i := by
    specialize hz i
    change maskedStarRestEvolution ϑ W n v a t i (activeRestCoordinates c ϑ n z) =
      forward c.hbar (-t)
        ((momentumAt ϑ (total q).2 (logCoordinate ϑ (total q))).1 + (freeTotal c.hbar z.1).1) * u i at hz
    rwa [hm] at hz
  rw [funext hcol]
  funext i
  rw [show radialReconstruct q (fun j => forward c.hbar (-t)
      (total q + freeTotal c.hbar z.1).1 * u j) i =
      forward c.hbar (-t) (total q + freeTotal c.hbar z.1).1 * radialReconstruct q u i from
    radialReconstruct_pointwise_smul _ _ _ _]
  exact congrArg (_ * ·) (congrFun ho i)

private theorem maskedStarRestDifference_return (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (v : x.H.E) (a : Spins n) (out : Bool) (t : ℝ) (i : Spins 2) :
    ∀ᵐ z : PairWithSpectators n ∂activeCartesianVolume n,
      spectatorRestReturn c ϑ n (maskedStarRestDifference ϑ W n v a out t) z i =
      forward c.hbar (-t) (total (c.hbar • z.2) + freeTotal c.hbar z.1).1 *
        cartesian c (transform ϑ none (maskedSpectator W n (x.F.free t v) a z.1)) z.2 i -
      (if out then Complex.I else -Complex.I) *
        cartesian c (maskedSpectator W n v a z.1) z.2 i := by
  let A := maskedStarRestEvolution ϑ W n v a t
  let B := maskedStarRestLp ϑ W n v a
  let σ : ℂ := if out then Complex.I else -Complex.I
  have hh := ae_all_iff.mpr fun j : Spins 2 => (Lp.coeFn_sub (A j) (σ • B j)).trans
    ((Lp.coeFn_smul σ (B j)).mono fun _ h => by rw [Pi.sub_apply, h, Pi.smul_apply])
  filter_upwards [(activeRestCoordinates_quasi c ϑ n).ae hh,
    maskedStarRestEvolution_return ϑ W n v a t, maskedStarRestLp_return ϑ W n v a]
    with z hz hg hf
  let p := c.hbar • z.2
  let U (j : Spins 2) := A j (activeRestCoordinates c ϑ n z)
  let V (j : Spins 2) := B j (activeRestCoordinates c ϑ n z)
  have hcol (j : Spins 2) : maskedStarRestDifference ϑ W n v a out t j
      (activeRestCoordinates c ϑ n z) = (U + (-σ) • V) j := by
    change (A j - σ • B j) (activeRestCoordinates c ϑ n z) = _
    rw [hz j]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, sub_eq_add_neg, U, V]
  unfold spectatorRestReturn cartesian
  rw [funext hcol, radialReconstruct_pointwise_add, radialReconstruct_pointwise_smul]
  rw [show radialReconstruct p U = _ from hg, show radialReconstruct p V = _ from hf]
  simp only [Pi.smul_apply, smul_eq_mul, neg_mul, ← sub_eq_add_neg, sub_div, mul_div_assoc, σ]

/-- The actual free-conjugated active-star column converges to the signed
masked Cartesian input in the joint spectator and active-pair (L^2) space. -/
theorem delayMaskedStar_cartesian_tendsto (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (v : x.H.E) (a : Spins n) (out : Bool) (i : Spins 2) :
    ∃ R : ℝ → Lp ℂ 2 (activeCartesianVolume n),
      (∀ t, R t =ᵐ[activeCartesianVolume n] fun z =>
        forward c.hbar (-t) (total (c.hbar • z.2) + freeTotal c.hbar z.1).1 *
          cartesian c (transform ϑ none (maskedSpectator W n (x.F.free t v) a z.1)) z.2 i -
        (if out then Complex.I else -Complex.I) * cartesian c (maskedSpectator W n v a z.1) z.2 i) ∧
      Tendsto R (times out) (𝓝 0) := by
  refine ⟨fun t => spectatorRestReturnLp c ϑ n _ (maskedStarRestDifference_screen ϑ W n v a out t) i,
    fun t => ?_, delayMaskedStar_return_tendsto ϑ W n v a out i⟩
  exact ((spectatorRestReturn_memLp c ϑ n _ (maskedStarRestDifference_screen ϑ W n v a out t) i).coeFn_toLp).trans
    (maskedStarRestDifference_return ϑ W n v a out t i)

end QG.Scalar.Scattering
