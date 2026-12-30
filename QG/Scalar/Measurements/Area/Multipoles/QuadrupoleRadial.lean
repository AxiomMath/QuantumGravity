import QG.Scalar.Measurements.Area.Multipoles.DipolePairing

/-! Fixed-mark radial calculation for the scalar degree-two centrifugal equation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null

private def rayExp (j : ℂ) (r : ℝ) : ℂ := Complex.exp (j * (r : ℂ))

private theorem rayExp_hasDerivAt (j : ℂ) (r : ℝ) :
    HasDerivAt (rayExp j) (j * rayExp j r) r := by
  unfold rayExp
  convert ((hasDerivAt_id' r).ofReal_comp.const_mul j).cexp using 1
  simp [mul_comm]

private def rayIntegral (j : ℂ) (r : ℝ) : ℂ := (rayExp j r - 1) / j

private theorem rayIntegral_hasDerivAt {j : ℂ} (hj : j ≠ 0) (r : ℝ) :
    HasDerivAt (rayIntegral j) (rayExp j r) r := by
  unfold rayIntegral
  exact (((rayExp_hasDerivAt j r).sub_const 1).div_const j).congr_deriv
    (mul_div_cancel_left₀ _ hj)

private theorem rayIntegral_zero (j : ℂ) : rayIntegral j 0 = 0 := by
  simp [rayIntegral, rayExp]

private def rayMomentOne (j : ℂ) (r : ℝ) : ℂ :=
  ((r : ℂ) * rayExp j r - rayIntegral j r) / j

private def rayMomentTwo (j : ℂ) (r : ℝ) : ℂ :=
  ((r : ℂ)^2 * rayExp j r - 2 * rayMomentOne j r) / j

private theorem rayMomentOne_hasDerivAt {j : ℂ} (hj : j ≠ 0) (r : ℝ) :
    HasDerivAt (rayMomentOne j) ((r : ℂ) * rayExp j r) r := by
  unfold rayMomentOne
  refine ((((hasDerivAt_id' r).ofReal_comp.mul (rayExp_hasDerivAt j r)).sub
    (rayIntegral_hasDerivAt hj r)).div_const j).congr_deriv ?_
  simp only [Complex.ofReal_one]
  field_simp
  ring

private theorem rayMomentTwo_hasDerivAt {j : ℂ} (hj : j ≠ 0) (r : ℝ) :
    HasDerivAt (rayMomentTwo j) ((r : ℂ)^2 * rayExp j r) r := by
  unfold rayMomentTwo
  refine (((((hasDerivAt_id' r).ofReal_comp.pow 2).mul (rayExp_hasDerivAt j r)).sub
    ((rayMomentOne_hasDerivAt hj r).const_mul 2)).div_const j).congr_deriv ?_
  simp only [Complex.ofReal_one, Pi.pow_apply]
  field_simp
  ring

/-- The twice-raised regular monopole cone solution after removing the
constant angular factor and the phase at the fixed signed endpoint.
For physical momentum magnitude s, the parameter j is 2 i s. -/
def scalarQuadrupoleRadialCone (j : ℂ) (r : ℝ) : ℂ :=
  -(3 : ℂ) * rayExp j r / (r : ℂ) +
    (j^2 / 4 + 3*j/(2*(r : ℂ)) + 3/(r : ℂ)^2) * rayIntegral j r

/-- The two radial moments in the quadrupole cone derivative, with their
primitives taken from the cone tip. -/
theorem scalarQuadrupoleRadialCone_hasDerivAt {j : ℂ} (hj : j ≠ 0) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (scalarQuadrupoleRadialCone j)
      (j^2 / 4 * (rayExp j r + 6 * rayMomentOne j r / (r : ℂ)^2 -
        12 * rayMomentTwo j r / (r : ℂ)^3)) r := by
  let x := (r : ℂ)
  have hx : x ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hR : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r := by
    simpa using (hasDerivAt_id' r).ofReal_comp
  have h₁ := ((rayExp_hasDerivAt j r).const_mul (-3 : ℂ)).div hR hx
  have h₂ := (hasDerivAt_const r (3*j)).div (hR.const_mul 2) (mul_ne_zero (by norm_num) hx)
  have h₃ := (hasDerivAt_const r (3 : ℂ)).div (hR.pow 2) (pow_ne_zero _ hx)
  have h := h₁.add (((h₂.const_add (j^2 / 4)).add h₃).mul (rayIntegral_hasDerivAt hj r))
  refine h.congr_deriv ?_
  dsimp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, rayMomentOne, rayMomentTwo,
    rayIntegral]
  field_simp [show (r : ℂ) ≠ 0 from hx]
  ring

/-- The compact-profile transform for the scalar degree-two radial pairing.
The two upper tails are taken to the same rim T as the original profile. -/
def scalarQuadrupoleRadialProfile (T : ℝ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  g r + 6*r*(∫ t in r..T, g t / t^2) - 12*r^2*(∫ t in r..T, g t / t^3)

private theorem quadrupole_moment_pairing (j : ℂ) (T : ℝ)
    (p : ℝ → ℝ) (hp : Continuous p) (n : ℕ) (J : ℝ → ℂ) (hJ0 : J 0 = 0)
    (hJ : ∀ r : ℝ, HasDerivAt J ((r : ℂ)^n * rayExp j r) r) :
    (∫ r in 0..T, (p r : ℂ) * J r) =
      ∫ r in 0..T, (∫ t in r..T, (p t : ℂ)) * ((r : ℂ)^n * rayExp j r) := by
  let P (r : ℝ) : ℂ := ∫ t in r..T, (p t : ℂ)
  have hc : Continuous (fun r => (p r : ℂ)) := Complex.continuous_ofReal.comp hp
  have hP (r : ℝ) : HasDerivAt P (-(p r : ℂ)) r :=
    intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable r T)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun r => (hP r).continuousAt
  have hJc : Continuous J := continuous_iff_continuousAt.mpr fun r => (hJ r).continuousAt
  have he : Continuous (rayExp j) := continuous_iff_continuousAt.mpr
    fun r => (rayExp_hasDerivAt j r).continuousAt
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hPc.continuousOn hJc.continuousOn (fun r _ => hP r) (fun r _ => hJ r)
    (hc.neg.intervalIntegrable 0 T)
    (((Complex.continuous_ofReal.pow n).mul he).intervalIntegrable 0 T)
  have hPT : P T = 0 := intervalIntegral.integral_same
  simpa only [hPT, hJ0, zero_mul, mul_zero, sub_self, zero_sub, neg_mul,
    intervalIntegral.integral_neg, neg_neg] using hIBP.symm

private theorem quadrupole_profile_div_continuous {I : Band} {g : ℝ → ℝ}
    (hg : Continuous g) (hs : tsupport g ⊆ I.range) (n : ℕ) :
    Continuous (fun r => g r / r^n) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r = 0
  · subst r
    have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
    have h0 (t : ℝ) (ht : t < I.A) : g t = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => ht.not_gt (hs hm).1)
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [Iio_mem_nhds hA] with t ht
    rw [h0 t ht, zero_div]
  · exact hg.continuousAt.div (continuous_id.pow n).continuousAt (pow_ne_zero _ hr)

/-- The scalar degree-two radial flux at the same fixed mark. The primitives
start at the tip, retaining the endpoint contributions even for profiles that
cross the band center. The integration measures are ordinary Lebesgue. -/
theorem scalarQuadrupoleRadialCone_flux {j : ℂ} (hj : j ≠ 0)
    (I : Band) {g : ℝ → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ I.range) :
    let T := 2 * I.center
    (∫ r in Ioi (0 : ℝ), deriv (scalarQuadrupoleRadialCone j) r * (g r : ℂ)) =
      j^2 / 4 * ∫ r in 0..T, rayExp j r * (scalarQuadrupoleRadialProfile T g r : ℂ) := by
  let T := 2 * I.center
  let p (n : ℕ) (r : ℝ) : ℝ := g r / r^n
  let P (n : ℕ) (r : ℝ) : ℂ := ∫ t in r..T, (p n t : ℂ)
  let E := rayExp j
  let J₁ := rayMomentOne j
  let J₂ := rayMomentTwo j
  have hT : 0 < T := by dsimp [T]; linarith [I.inside.1, I.inside.2]
  have hB : I.B < T := by unfold T Band.B; linarith [I.inside.2]
  have hJ₁0 : J₁ 0 = 0 := by simp [J₁, rayMomentOne, rayIntegral_zero]
  have hJ₂0 : J₂ 0 = 0 := by simp [J₂, rayMomentTwo, hJ₁0, ← show J₁ = rayMomentOne j from rfl]
  have hc (n : ℕ) : Continuous (p n) := quadrupole_profile_div_continuous hg hs n
  have hPc (n : ℕ) : Continuous (P n) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    have h := Complex.continuous_ofReal.comp (hc n)
    exact (intervalIntegral.integral_hasDerivAt_left (h.intervalIntegrable r T)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).continuousAt
  have he : Continuous E :=
    continuous_iff_continuousAt.mpr fun r => (rayExp_hasDerivAt j r).continuousAt
  have hi₀ : IntervalIntegrable (fun r => E r * (g r : ℂ)) volume 0 T := (he.mul (Complex.continuous_ofReal.comp hg)).intervalIntegrable 0 T (μ := volume)
  have hi₁ : IntervalIntegrable (fun r => (p 2 r : ℂ) * J₁ r) volume 0 T := ((Complex.continuous_ofReal.comp (hc 2)).mul
    (continuous_iff_continuousAt.mpr fun r => (rayMomentOne_hasDerivAt hj r).continuousAt :
      Continuous J₁)).intervalIntegrable 0 T (μ := volume)
  have hi₂ : IntervalIntegrable (fun r => (p 3 r : ℂ) * J₂ r) volume 0 T := ((Complex.continuous_ofReal.comp (hc 3)).mul
    (continuous_iff_continuousAt.mpr fun r => (rayMomentTwo_hasDerivAt hj r).continuousAt :
      Continuous J₂)).intervalIntegrable 0 T (μ := volume)
  have hi₁' : IntervalIntegrable (fun r => P 2 r * ((r : ℂ) * E r)) volume 0 T := ((hPc 2).mul (Complex.continuous_ofReal.mul he)).intervalIntegrable 0 T (μ := volume)
  have hi₂' : IntervalIntegrable (fun r => P 3 r * ((r : ℂ)^2 * E r)) volume 0 T := ((hPc 3).mul ((Complex.continuous_ofReal.pow 2).mul he)).intervalIntegrable 0 T
    (μ := volume)
  have hCut : (∫ r in Ioi (0 : ℝ), deriv (scalarQuadrupoleRadialCone j) r * (g r : ℂ)) =
      ∫ r in 0..T, deriv (scalarQuadrupoleRadialCone j) r * (g r : ℂ) := by
    rw [intervalIntegral.integral_of_le hT.le]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro r hr
    have hrT : T < r := lt_of_not_ge fun h => hr.2 ⟨hr.1, h⟩
    have h0 : g r = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => (hB.trans hrT).not_gt (hs hm).2)
    simp [h0]
  change _ = j^2 / 4 * ∫ r in 0..T, E r * (scalarQuadrupoleRadialProfile T g r : ℂ)
  rw [hCut]
  calc
    _ = (j^2 / 4) * ∫ r in 0..T, E r * (g r : ℂ) +
          6 * ((p 2 r : ℂ) * J₁ r) - 12 * ((p 3 r : ℂ) * J₂ r) := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT.le,
        intervalIntegral.integral_of_le hT.le]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      dsimp only
      rw [(scalarQuadrupoleRadialCone_hasDerivAt hj hr.1).deriv]
      simp only [E, J₁, J₂, p, Complex.ofReal_div, Complex.ofReal_pow]
      ring
    _ = (j^2 / 4) * ∫ r in 0..T, E r * (g r : ℂ) +
          6 * (P 2 r * ((r : ℂ) * E r)) - 12 * (P 3 r * ((r : ℂ)^2 * E r)) := by
      have hPair1 : (∫ r in 0..T, (p 2 r : ℂ) * J₁ r) =
          ∫ r in 0..T, P 2 r * ((r : ℂ) * E r) := by
        simpa only [pow_one] using quadrupole_moment_pairing j T (p 2) (hc 2) 1 J₁ hJ₁0
          (fun r => by simpa only [pow_one] using rayMomentOne_hasDerivAt hj r)
      rw [intervalIntegral.integral_sub (hi₀.add (hi₁.const_mul 6)) (hi₂.const_mul 12),
        intervalIntegral.integral_add hi₀ (hi₁.const_mul 6),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hPair1,
        quadrupole_moment_pairing j T (p 3) (hc 3) 2 J₂ hJ₂0 (rayMomentTwo_hasDerivAt hj),
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hi₀ (hi₁'.const_mul 6),
        ← intervalIntegral.integral_sub (hi₀.add (hi₁'.const_mul 6)) (hi₂'.const_mul 12)]
    _ = _ := by
      congr 1
      apply intervalIntegral.integral_congr
      intro r _
      dsimp only
      have hP (n : ℕ) : P n r = ((∫ t in r..T, p n t : ℝ) : ℂ) := by
        unfold P
        simp only [intervalIntegral, Complex.ofReal_sub]
        exact congrArg₂ (· - ·)
          (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioc r T)) (f := p n))
          (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioc T r)) (f := p n))
      rw [hP, hP]
      simp only [scalarQuadrupoleRadialProfile, p, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
      ring

open private radialPlane radialPlaneD dipoleRaise dipoleRaiseD dipoleRaise_hasDeriv
  dipole_monopole_cone_eq dipole_mark_characteristic_eq dipoleMonopoleCone dipole_mark_shift
  radialCharacteristic cis_add_arg from QG.Scalar.Measurements.Area.Modular.AreaFlux

/-- Apply the two regular centrifugal raising operations to the same
monopole radial plane wave used by the physical flat-cone calculation. -/
def scalarQuadrupoleRaisedPlane (k : Space3) (r : ℝ) : ℂ :=
  dipoleRaiseD k r - 2 * dipoleRaise k r / (r : ℂ)

/-- The second raising operation is (d/dr - 2/r) on the first raised wave. -/
theorem scalarQuadrupoleRaisedPlane_eq (k : Space3) {r : ℝ} (hr : 0 < r) :
    scalarQuadrupoleRaisedPlane k r =
      deriv (dipoleRaise k) r - 2 * dipoleRaise k r / (r : ℂ) := by
  rw [(dipoleRaise_hasDeriv k hr).deriv]
  rfl

private def markFrequency (k : Space3) : ℂ := 2 * (Complex.I * (‖k‖ : ℂ))

private theorem markFrequency_ne_zero {k : Space3} (hk : k ≠ 0) : markFrequency k ≠ 0 :=
  mul_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)))

private theorem markFrequency_rayExp (k : Space3) (r : ℝ) :
    rayExp (markFrequency k) r = cis (‖k‖ * (2*r)) := by
  unfold rayExp markFrequency cis
  congr 1
  push_cast
  ring

/-- The normalized kernel is the twice-raised physical monopole, up to
its fixed mark phase and the full solid-angle mass. -/
theorem scalarQuadrupoleRaisedPlane_onCone {k : Space3} (hk : k ≠ 0) (T : ℝ) {r : ℝ} :
    cis (-‖k‖ * (T-r)) * scalarQuadrupoleRaisedPlane k r =
      scalarDipoleMarkCharacteristic k (-T) * scalarQuadrupoleRadialCone (markFrequency k) r := by
  let A := scalarDipoleMarkCharacteristic k (-T)
  let E := rayExp (markFrequency k)
  let V := rayIntegral (markFrequency k)
  let J := Complex.I * (‖k‖ : ℂ)
  let P := cis (-‖k‖ * (T-r))
  have hE : scalarDipoleMarkCharacteristic k (2*r-T) = A * E r := by
    rw [show E r = _ from markFrequency_rayExp k r]
    dsimp only [A]
    rw [dipole_mark_characteristic_eq, dipole_mark_characteristic_eq, mul_assoc, ← cis_add_arg]
    congr 2
    ring
  have hV : P * radialPlane k r = A * V r := by
    change dipoleMonopoleCone k T r = _
    rw [dipole_monopole_cone_eq k hk, hE]
    change (A * E r - A) / markFrequency k = A * ((E r - 1) / markFrequency k)
    ring
  have hC : P * radialPlaneD k r = A * E r - J * (A * V r) := by
    have h := dipole_mark_shift k T r r
    rw [show r - T + r = 2*r-T by ring, hE] at h
    change P * (radialPlaneD k r + J * radialPlane k r) = A * E r at h
    linear_combination h - J * hV
  calc
    _ = (-(‖k‖ : ℂ)^2 + 3/(r : ℂ)^2) * (P * radialPlane k r) -
        (3/(r : ℂ)) * (P * radialPlaneD k r) := by
      unfold scalarQuadrupoleRaisedPlane dipoleRaiseD dipoleRaise
      change P * _ = _
      ring
    _ = _ := by
      rw [hV, hC]
      unfold scalarQuadrupoleRadialCone J E V markFrequency
      ring_nf
      rw [Complex.I_sq]
      ring

/-- The full positive-ray pairing of the twice-raised plane kernel, in
physical frequency. The test has support in the original open band. -/
theorem scalarQuadrupoleRaisedPlane_flux {k : Space3} (hk : k ≠ 0)
    (I : Band) {g : ℝ → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ I.range) :
    let T := 2 * I.center
    (∫ r in Ioi (0 : ℝ),
      deriv (fun t => cis (-‖k‖ * (T-t)) * scalarQuadrupoleRaisedPlane k t) r * (g r : ℂ)) =
      (-(‖k‖ : ℂ)^2 * scalarDipoleMarkCharacteristic k (-T)) *
        ∫ r in 0..T, cis (‖k‖ * (2*r)) * (scalarQuadrupoleRadialProfile T g r : ℂ) := by
  let T := 2 * I.center
  let A := scalarDipoleMarkCharacteristic k (-T)
  have hF : (fun t => cis (-‖k‖ * (T-t)) * scalarQuadrupoleRaisedPlane k t) =
      fun t => A * scalarQuadrupoleRadialCone (markFrequency k) t :=
    funext fun t => scalarQuadrupoleRaisedPlane_onCone hk T
  have hJ := markFrequency_ne_zero hk
  have he (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      deriv (fun t => cis (-‖k‖ * (T-t)) * scalarQuadrupoleRaisedPlane k t) r =
        A * deriv (scalarQuadrupoleRadialCone (markFrequency k)) r := by
    rw [hF]
    exact (((scalarQuadrupoleRadialCone_hasDerivAt hJ hr).const_mul A).deriv).trans
      (congrArg (A * ·) (scalarQuadrupoleRadialCone_hasDerivAt hJ hr).deriv.symm)
  change _ = _ * ∫ r in 0..T, _
  calc
    _ = A * ∫ r in Ioi (0 : ℝ), deriv (scalarQuadrupoleRadialCone (markFrequency k)) r *
          (g r : ℂ) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [he r hr]
      ring
    _ = _ := by
      rw [scalarQuadrupoleRadialCone_flux hJ I hg hs]
      simp only [markFrequency_rayExp]
      have hq : markFrequency k ^ 2 / 4 = -(‖k‖ : ℂ)^2 := by
        unfold markFrequency
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hq]
      dsimp only [A, T]
      ring

/-- The exact degree-two characteristic energy in the Lebesgue radial
norm. No vanishing tip moment is required for this first-energy identity. -/
theorem scalarQuadrupoleRadialProfile_energy (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ I.range) :
    let T := 2 * I.center
    (∫ r in 0..T, (deriv (scalarQuadrupoleRadialProfile T g) r)^2) =
      ∫ r in 0..T, (deriv g r)^2 + 6*(g r/r)^2 := by
  let T := 2 * I.center
  let f (r : ℝ) := g r / r
  let a (r : ℝ) := ∫ t in r..T, g t / t^2
  let p (r : ℝ) := ∫ t in r..T, g t / t^3
  let b (r : ℝ) := r * p r
  let W := scalarQuadrupoleRadialProfile T g
  let F (r : ℝ) := 6*(g r*f r) + 12*(g r*a r) - 48*(g r*b r) +
    36*(r*a r^2) + 192*(r*b r^2) - 144*(r*a r*b r)
  have hg₁ (r : ℝ) : HasDerivAt g (deriv g r) r := (hg.differentiable (by decide) r).hasDerivAt
  have hf : Continuous f := by
    simpa only [f, pow_one] using quadrupole_profile_div_continuous hg.continuous hs 1
  have hpₙ (n : ℕ) : Continuous (fun r => g r / r^n) :=
    quadrupole_profile_div_continuous hg.continuous hs n
  have ha₁ (r : ℝ) : HasDerivAt a (-(g r / r^2)) r :=
    intervalIntegral.integral_hasDerivAt_left ((hpₙ 2).intervalIntegrable r T)
      (hpₙ 2).stronglyMeasurable.stronglyMeasurableAtFilter (hpₙ 2).continuousAt
  have hp₁ (r : ℝ) : HasDerivAt p (-(g r / r^3)) r :=
    intervalIntegral.integral_hasDerivAt_left ((hpₙ 3).intervalIntegrable r T)
      (hpₙ 3).stronglyMeasurable.stronglyMeasurableAtFilter (hpₙ 3).continuousAt
  have ha := continuous_iff_continuousAt.mpr fun r => (ha₁ r).continuousAt
  have hp := continuous_iff_continuousAt.mpr fun r => (hp₁ r).continuousAt
  have hb : Continuous b := continuous_id.mul hp
  have hW : ContDiff ℝ 1 W := by
    have hA : ContDiff ℝ 1 a := contDiff_one_iff_deriv.mpr
      ⟨fun r => (ha₁ r).differentiableAt, by
        rw [show deriv a = _ from funext (fun r => (ha₁ r).deriv)]
        exact (hpₙ 2).neg⟩
    have hP : ContDiff ℝ 1 p := contDiff_one_iff_deriv.mpr
      ⟨fun r => (hp₁ r).differentiableAt, by
        rw [show deriv p = _ from funext (fun r => (hp₁ r).deriv)]
        exact (hpₙ 3).neg⟩
    change ContDiff ℝ 1 (fun r => g r + 6*r*a r - 12*r^2*p r)
    fun_prop
  have hW₁ (r : ℝ) (hr : 0 < r) :
      deriv W r = deriv g r + 6*f r + 6*a r - 24*b r := by
    have hR := hasDerivAt_id' r
    have h := ((hg₁ r).add ((hR.const_mul 6).mul (ha₁ r))).sub
      (((hR.pow 2).const_mul 12).mul (hp₁ r))
    change HasDerivAt W _ r at h
    rw [h.deriv]
    simp only [f, b, Pi.pow_apply]
    field_simp [hr.ne']
    ring
  have hcont : Continuous F :=
    (((((hg.continuous.mul hf).const_mul 6).add ((hg.continuous.mul ha).const_mul 12)).sub
      ((hg.continuous.mul hb).const_mul 48)).add
      ((continuous_id.mul (ha.pow 2)).const_mul 36)).add
      ((continuous_id.mul (hb.pow 2)).const_mul 192) |>.sub
      (((continuous_id.mul ha).mul hb).const_mul 144)
  have hDer (r : ℝ) (hr : 0 < r) :
      HasDerivAt F ((deriv W r)^2 - ((deriv g r)^2 + 6 * f r^2)) r := by
    have hR := hasDerivAt_id' r
    have hfa := (hg₁ r).div hR hr.ne'
    have hba := hR.mul (hp₁ r)
    have h₁ := (((hg₁ r).mul hfa).const_mul 6).add (((hg₁ r).mul (ha₁ r)).const_mul 12)
    have h₂ := (((h₁.sub (((hg₁ r).mul hba).const_mul 48)).add
      ((hR.mul ((ha₁ r).pow 2)).const_mul 36)).add
      ((hR.mul (hba.pow 2)).const_mul 192)).sub
      (((hR.mul (ha₁ r)).mul hba).const_mul 144)
    refine h₂.congr_deriv ?_
    rw [hW₁ r hr]
    simp only [f, b, Pi.pow_apply, Pi.div_apply, Pi.mul_apply]
    field_simp [hr.ne']
    ring
  have hT : 0 < T := by dsimp [T]; linarith [I.inside.1, I.inside.2]
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hB : I.B < T := by unfold T Band.B; linarith [I.inside.2]
  have h0 : g 0 = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hA.not_gt (hs hm).1)
  have ht : g T = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hB.not_gt (hs hm).2)
  have hFT : F T = 0 := by simp [F, ht, a, b, p]
  have hF0 : F 0 = 0 := by simp [F, h0]
  have hWi := ((contDiff_one_iff_deriv.mp hW).2.pow 2).intervalIntegrable 0 T (μ := volume)
  have hGi := (((contDiff_one_iff_deriv.mp hg).2.pow 2).add
    ((hf.pow 2).const_mul 6)).intervalIntegrable 0 T (μ := volume)
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hcont.continuousOn
    (fun r hr => hDer r hr.1) (hWi.sub hGi)
  rw [hFT, hF0, sub_zero] at hEq
  change (∫ r in 0..T, (deriv W r)^2) = ∫ r in 0..T, (deriv g r)^2 + 6*f r^2
  apply sub_eq_zero.mp
  convert hEq using 1
  exact (intervalIntegral.integral_sub hWi hGi).symm

open private plane phaseSlope sphereMoment sphereMoment_hasDeriv radialPlaneD_hasDeriv
  plane_continuous
  from QG.Scalar.Measurements.Area.Modular.AreaFlux

/-- The actual solid-angle projection of a plane mode against the degree-two
Legendre harmonic whose axis is the momentum direction. -/
def scalarQuadrupoleZonalPlane (k : Space3) (r : ℝ) : ℂ :=
  ∫ n : Angle,
    ((3 * ⟪k, n.val⟫_ℝ^2 / ‖k‖^2 - 1) / 2 : ℝ) * plane k (r • n.val) ∂solid

/-- The angularly integrated plane wave has exactly the twice-raised radial
factor in the zonal harmonic. The minus sign is the degree-two Fourier phase. -/
theorem scalarQuadrupoleZonalPlane_eq {k : Space3} (hk : k ≠ 0) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * scalarQuadrupoleZonalPlane k r =
      -scalarQuadrupoleRaisedPlane k r / (‖k‖ : ℂ)^2 := by
  let M (n : ℕ) := sphereMoment n k r
  let q := (‖k‖ : ℂ)
  have hq : q ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  have hx : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hmoment : 2 * M 1 + (r : ℂ) * M 2 = -q^2 * ((r : ℂ) * M 0) := by
    have h := (sphereMoment_hasDeriv 0 k r).add
      ((hasDerivAt_id' r).ofReal_comp.mul (sphereMoment_hasDeriv 1 k r))
    change HasDerivAt (radialPlaneD k) _ r at h
    have hd := h.deriv.symm.trans (radialPlaneD_hasDeriv k hr).deriv
    simp only [radialPlane, Nat.zero_add, Complex.ofReal_one, one_mul] at hd
    convert hd using 1
    ring
  let K (n : Angle) : ℂ := plane k (r • n.val)
  have hc : Continuous K := (plane_continuous k).comp
    (continuous_const_smul r |>.comp continuous_subtype_val)
  have hphase : Continuous (phaseSlope k) := by unfold phaseSlope; fun_prop
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  have h1 : Integrable (fun n : Angle => (-3/(2*q^2)) * (phaseSlope k n ^ 2 * K n)) solid :=
    ((hphase.pow 2).mul hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) |>.const_mul _
  have h0 : Integrable (fun n : Angle => (1/2 : ℂ) * K n) solid :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) |>.const_mul _
  have hZ : scalarQuadrupoleZonalPlane k r = (-3/(2*q^2)) * M 2 - (1/2) * M 0 := by
    unfold scalarQuadrupoleZonalPlane M
    simp only [sphereMoment, pow_zero, one_mul]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub h1 h0]
    apply integral_congr_ae
    exact ae_of_all _ fun n => by
      simp only [K, phaseSlope, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow]
      field_simp [q, show (‖k‖ : ℂ) ≠ 0 from hq]
      rw [Complex.I_sq]
      dsimp only [q]
      ring
  rw [hZ]
  unfold scalarQuadrupoleRaisedPlane dipoleRaiseD dipoleRaise radialPlaneD radialPlane
  change (r : ℂ) * _ = -(-(q)^2 * ((r : ℂ) * M 0) -
    (M 0 + (r : ℂ) * M 1 - (r : ℂ) * M 0 / (r : ℂ)) / (r : ℂ) -
    2 * (M 0 + (r : ℂ) * M 1 - (r : ℂ) * M 0 / (r : ℂ)) / (r : ℂ)) / q^2
  field_simp [hx, hq]
  linear_combination -3 * (r : ℂ) * hmoment

/-- Exact full positive-ray flux for the actual degree-two zonal plane
projection at the physical mark. -/
theorem scalarQuadrupoleZonalPlane_flux {k : Space3} (hk : k ≠ 0)
    (I : Band) {g : ℝ → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ I.range) :
    let T := 2 * I.center
    (∫ r in Ioi (0 : ℝ),
      deriv (fun t => cis (-‖k‖ * (T-t)) * ((t : ℂ) * scalarQuadrupoleZonalPlane k t)) r *
        (g r : ℂ)) =
      scalarDipoleMarkCharacteristic k (-T) *
        ∫ r in 0..T, cis (‖k‖ * (2*r)) * (scalarQuadrupoleRadialProfile T g r : ℂ) := by
  let T := 2 * I.center
  let C : ℂ := -1 / (‖k‖ : ℂ)^2
  let U (t : ℝ) := cis (-‖k‖ * (T-t)) * ((t : ℂ) * scalarQuadrupoleZonalPlane k t)
  let V (t : ℝ) := cis (-‖k‖ * (T-t)) * scalarQuadrupoleRaisedPlane k t
  have he (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : deriv U r = C * deriv V r := by
    have hr' : 0 < r := hr
    have hEq : U =ᶠ[𝓝 r] fun t => C * V t := by
      filter_upwards [Ioi_mem_nhds hr'] with t ht
      dsimp only [U, V]
      rw [scalarQuadrupoleZonalPlane_eq hk ht]
      dsimp only [C]
      ring
    rw [hEq.deriv_eq]
    have hF : V = fun t => scalarDipoleMarkCharacteristic k (-T) *
        scalarQuadrupoleRadialCone (markFrequency k) t :=
      funext (fun _ => scalarQuadrupoleRaisedPlane_onCone hk T)
    have hD : DifferentiableAt ℝ V r := by
      rw [hF]
      exact ((scalarQuadrupoleRadialCone_hasDerivAt (markFrequency_ne_zero hk) hr').const_mul
        (scalarDipoleMarkCharacteristic k (-T))).differentiableAt
    exact (hD.hasDerivAt.const_mul C).deriv
  change (∫ r in Ioi (0 : ℝ), deriv U r * (g r : ℂ)) =
    scalarDipoleMarkCharacteristic k (-T) * ∫ r in 0..T, _
  calc
    _ = C * ∫ r in Ioi (0 : ℝ), deriv V r * (g r : ℂ) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [he r hr, mul_assoc]
    _ = _ := by
      change C * (∫ r in Ioi (0 : ℝ), deriv (fun t => cis (-‖k‖ * (T-t)) *
        scalarQuadrupoleRaisedPlane k t) r * (g r : ℂ)) = _
      rw [scalarQuadrupoleRaisedPlane_flux hk I hg hs]
      dsimp only [C, T]
      field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)]

/-- On the empty tip collar the reconstructed radial profile is exactly a
linear and quadratic polynomial. Its coefficients are independent moments of
the original profile, with no boundary value of the profile at the band. -/
theorem scalarQuadrupoleRadialProfile_tip (I : Band) {g : ℝ → ℝ}
    (hg : Continuous g) (hs : tsupport g ⊆ I.range) {r : ℝ} (hr : r ≤ I.A) :
    let T := 2 * I.center
    scalarQuadrupoleRadialProfile T g r =
      6*r*(∫ t in 0..T, g t/t^2) - 12*r^2*(∫ t in 0..T, g t/t^3) := by
  let T := 2 * I.center
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hzero (x : ℝ) (hx : x ≤ I.A) : g x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hx.not_gt (hs hm).1)
  have hTail (n : ℕ) : (∫ t in r..T, g t/t^n) = ∫ t in 0..T, g t/t^n := by
    let F (t : ℝ) := g t/t^n
    have hc : Continuous F := quadrupole_profile_div_continuous hg hs n
    have hz : (∫ t in r..0, F t) = 0 := by
      calc
        _ = ∫ t in r..0, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [show F t = g t / t^n from rfl, hzero t (ht.2.trans (max_le hr hA.le)), zero_div]
        _ = _ := by simp
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable r 0 (μ := volume)) (hc.intervalIntegrable 0 T (μ := volume))
    rw [hz, zero_add] at h
    exact h.symm
  change scalarQuadrupoleRadialProfile T g r = _
  unfold scalarQuadrupoleRadialProfile
  rw [hzero r hr, zero_add, hTail 2, hTail 3]

end QG.Scalar.Laboratory
