import QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates
import QG.Scalar.Scattering.LateTime.Groups.LogMassSpin
import QG.Scalar.Scattering.PhaseSpace.Invariance
import QG.Scalar.Scattering.SoftLimits.Packets.Dilation
import QG.Boson.Sectors

/-! Return of the scalar log-mass principal values to the physical spin screen. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Classical
namespace QG.Scalar.Scattering
open ScalarModel QG.Boson QG.Canonical.LogMass

private theorem nullVec_pos_smul {m : ℝ} (hm : 0 < m) (k : Space3) :
    nullVec (m • k) = m • nullVec k := by
  simp [nullVec, norm_smul, Real.norm_of_nonneg hm.le, Prod.smul_mk]

private theorem screenTransport_lorentz_smul (A : Lorentz) {m : ℝ} (hm : 0 < m)
    (k : Space3) (a : Axis) :
    screenTransport A.L (m • k) a = screenTransport A.L k a := by
  have he (s t : ℝ) : s / (m * t) * m = s / t := by
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    calc
      _ = s * t⁻¹ * (m⁻¹ * m) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hm.ne', mul_one]
  simp only [screenTransport, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hm.le,
    nullVec_pos_smul hm, map_smul, Prod.smul_fst, Prod.smul_snd, smul_smul]
  rw [mul_pow, sq m, mul_assoc m m, mul_div_mul_left _ _ hm.ne', he, he]

/-- A common positive rescaling of the incoming momenta does not change
the canonical spin-transport matrix. -/
theorem transport_lorentz_smul_momenta (A : Lorentz) {m : ℝ} (hm : 0 < m) {n : ℕ}
    (p : Shell n) (v : Spins n → ℂ) :
    transport A.L (m • p) v = transport A.L p v := by
  have hc (k : Space3) (i j : Component) :
      componentTransport A.L (m • k) i j = componentTransport A.L k i j := by
    rcases i with ⟨i, r⟩ | ⟨⟩ <;> rcases j with ⟨j, s⟩ | ⟨⟩ <;>
      simp only [componentTransport, screenTransport_lorentz_smul A hm]
  funext i
  simp only [transport, Pi.smul_apply, hc]

theorem spinScreened_smul_momenta_iff {n : ℕ} {m : ℝ} (hm : m ≠ 0)
    {p : Shell n} {v : Spins n → ℂ} : SpinScreened (m • p) v ↔ SpinScreened p v := by
  constructor
  · exact fun h l i => screen_of_smul hm (h l i)
  · intro h l i
    apply screen_of_smul (inv_ne_zero hm)
    change Screen (m⁻¹ • (m • p l)) _
    rw [inv_smul_smul₀ hm]
    exact h l i

theorem spinScreened_const_mul {n : ℕ} {p : Shell n} {v : Spins n → ℂ}
    (a : ℂ) (hv : SpinScreened p v) : SpinScreened p (fun i => a * v i) :=
  fun l i => screen_smul a (hv l i)

theorem halfDensity_total_pos {n : ℕ} {p : Shell n} (hp : massShell p) :
    0 < halfDensity n (invariantMass (total p)) (total p).1 := by
  have hP : ‖(total p).2‖ < (total p).1 := future_total_of_massShell hp
  have hE := (norm_nonneg _).trans_lt hP
  have hm := hp.2
  unfold halfDensity
  positivity

/-- The linear return map from the common rest spin column at a physical
shell, including the canonical inverse half density. -/
def radialReconstruct {n : ℕ} (p : Shell n) (a : Spins n → ℂ) (i : Spins n) : ℂ :=
  transport (boostTo (total p)) (restShape p) a i /
    (halfDensity n (invariantMass (total p)) (total p).1 : ℂ)

theorem radialReconstruct_eq_inverse_transport {n : ℕ} {p : Shell n} (hp : massShell p)
    (a : Spins n → ℂ) (i : Spins n) :
    radialReconstruct p a i =
      transport (boostTo (total p)) (fun l => (rest (total p) (nullVec (p l))).2) a i /
        (halfDensity n (invariantMass (total p)) (total p).1 : ℂ) := by
  let P := total p
  have hP : ‖P.2‖ < P.1 := future_total_of_massShell hp
  have hm : 0 < invariantMass P := hp.2
  have he : invariantMass P • restShape p = fun l => (rest P (nullVec (p l))).2 := by
    funext l
    change invariantMass P • ((invariantMass P)⁻¹ • (rest P (nullVec (p l))).2) = _
    rw [smul_inv_smul₀ hm.ne']
  have ht := transport_lorentz_smul_momenta (pairBoost P hP) hm (restShape p) a
  change transport (boostTo P) (invariantMass P • restShape p) a =
    transport (boostTo P) (restShape p) a at ht
  rw [he] at ht
  unfold radialReconstruct
  change transport (boostTo P) (restShape p) a i / _ =
    transport (boostTo P) (fun l => (rest P (nullVec (p l))).2) a i / _
  rw [ht]

theorem restShape_leg_ne_zero {n : ℕ} {p : Shell n} (hp : massShell p) (l : Fin n) :
    restShape p l ≠ 0 := by
  have hP : ‖(total p).2‖ < (total p).1 := future_total_of_massShell hp
  have he : (rest (total p) (nullVec (p l))).2 ≠ 0 :=
    momentum_ne_zero (inverseBoost (pairBoost (total p) hP)) (hp.1 l)
  exact smul_ne_zero (inv_ne_zero hp.2.ne') he

private theorem boostTo_scaled_restShape {n : ℕ} {p : Shell n} (hp : massShell p) :
    (fun l => (boostTo (total p)
      (nullVec ((invariantMass (total p) • restShape p) l))).2) = p := by
  funext l
  rw [Pi.smul_apply, nullVec_pos_smul hp.2]
  exact congrFun (shellAt_restShape p (future_total_of_massShell hp)) l

/-- Inverse spin transport returns a screened rest column to the physical screen. -/
theorem radialReconstruct_screen {n : ℕ} {p : Shell n} (hp : massShell p)
    {a : Spins n → ℂ} (ha : SpinScreened (restShape p) a) :
    SpinScreened p (radialReconstruct p a) := by
  let P := total p
  let m := invariantMass P
  have hP : ‖P.2‖ < P.1 := future_total_of_massShell hp
  have hm : 0 < m := hp.2
  have hs : SpinScreened (m • restShape p) a := (spinScreened_smul_momenta_iff hm.ne').mpr ha
  have hq (l : Fin n) : (m • restShape p) l ≠ 0 := smul_ne_zero hm.ne' (restShape_leg_ne_zero hp l)
  have hscreen := transport_boostTo_screen P hP hq hs
  have he : (fun l => (boostTo P (nullVec ((m • restShape p) l))).2) = p :=
    boostTo_scaled_restShape hp
  rw [he] at hscreen
  have ht := transport_lorentz_smul_momenta (pairBoost P hP) hm (restShape p) a
  change transport (boostTo P) (m • restShape p) a = transport (boostTo P) (restShape p) a at ht
  rw [ht] at hscreen
  have hr : radialReconstruct p a = fun i =>
      (halfDensity n m P.1 : ℂ)⁻¹ * transport (boostTo P) (restShape p) a i := by
    funext i
    exact div_eq_inv_mul _ _
  rw [hr]
  exact spinScreened_const_mul _ hscreen

/-- On screened columns, reconstruction changes the squared spin norm
only by the inverse squared half density. -/
theorem radialReconstruct_norm_sq {n : ℕ} {p : Shell n} (hp : massShell p)
    {a : Spins n → ℂ} (ha : SpinScreened (restShape p) a) :
    (∑ i, ‖radialReconstruct p a i‖ ^ 2) =
      (∑ i, ‖a i‖ ^ 2) / halfDensity n (invariantMass (total p)) (total p).1 ^ 2 := by
  have ht := transport_boostTo_norm_sq (total p) (future_total_of_massShell hp)
    (restShape_leg_ne_zero hp) ha
  unfold radialReconstruct
  simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg (halfDensity_total_pos hp).le,
    div_pow, ← Finset.sum_div, ht]

private theorem restWave_at_logCoordinate {n : ℕ} (ϑ : Cutoff) {p : Shell n}
    (hp : massShell p) (u : Sector n) :
    restWave ϑ (total p).2 (restShape p) u (logCoordinate ϑ (total p)) = fun i =>
      (halfDensity n (invariantMass (total p)) (total p).1 : ℂ) *
        transport (rest (total p)) p (u p) i := by
  let P := total p
  let q := restShape p
  let x := logCoordinate ϑ P
  have hP : ‖P.2‖ < P.1 := future_total_of_massShell hp
  have hPy : momentumAt ϑ P.2 x = P := momentumAt_logCoordinate ϑ P hP
  have hm : massAt ϑ x = invariantMass P := by rw [← invariantMass_momentumAt ϑ P.2 x, hPy]
  have hpy : shellAt q (massAt ϑ x) (momentumAt ϑ P.2 x) = p := shellAt_logCoordinate_restShape ϑ p hP
  funext i
  change restWave ϑ P.2 q u x i = _
  dsimp only [restWave]
  rw [hpy, hPy, hm]

private theorem transport_const_mul {n : ℕ} (B : Four → Four) (p : Shell n)
    (d : ℂ) (a : Spins n → ℂ) (i : Spins n) :
    transport B p (fun j => d * a j) i = d * transport B p a i := by
  simp only [transport, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- At the physical log mass the rest-wave conversion and reconstruction
cancel on an already screened physical spin column. -/
theorem radialReconstruct_restWave_at_total {n : ℕ} (ϑ : Cutoff) {p : Shell n}
    (hp : massShell p) (u : Sector n) (hu : SpinScreened p (u p)) :
    radialReconstruct p
      (restWave ϑ (total p).2 (restShape p) u (logCoordinate ϑ (total p))) = u p := by
  let d : ℂ := (halfDensity n (invariantMass (total p)) (total p).1 : ℂ)
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (halfDensity_total_pos hp).ne'
  funext i
  rw [restWave_at_logCoordinate ϑ hp, radialReconstruct_eq_inverse_transport hp,
    transport_const_mul, transport_boostTo_rest_inverse (total p) (future_total_of_massShell hp) hp.1 hu]
  exact mul_comm d (u p i) ▸ mul_div_cancel_right₀ (u p i) hd

/-- Taking the canonical rest wave of a reconstructed screened spin
column at the same physical log mass recovers the original rest column. -/
theorem restWave_radialReconstruct_at_total {n : ℕ} (ϑ : Cutoff) {p : Shell n}
    (hp : massShell p) {u : Sector n} {a : Spins n → ℂ}
    (ha : SpinScreened (restShape p) a) (hu : u p = radialReconstruct p a) :
    restWave ϑ (total p).2 (restShape p) u (logCoordinate ϑ (total p)) = a := by
  let P := total p
  let m := invariantMass P
  let d : ℂ := halfDensity n m P.1
  have hP : ‖P.2‖ < P.1 := future_total_of_massShell hp
  have hm : 0 < m := hp.2
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (halfDensity_total_pos hp).ne'
  have hq (l : Fin n) : (m • restShape p) l ≠ 0 :=
    smul_ne_zero hm.ne' (restShape_leg_ne_zero hp l)
  have hs : SpinScreened (m • restShape p) a := (spinScreened_smul_momenta_iff hm.ne').mpr ha
  have hi := transport_rest_boostTo_inverse P hP hq hs
  have he : (fun l => (boostTo P (nullVec ((m • restShape p) l))).2) = p :=
    boostTo_scaled_restShape hp
  have ht := transport_lorentz_smul_momenta (pairBoost P hP) hm (restShape p) a
  change transport (boostTo P) (m • restShape p) a = transport (boostTo P) (restShape p) a at ht
  rw [he, ht] at hi
  have hr : radialReconstruct p a = fun i => d⁻¹ * transport (boostTo P) (restShape p) a i := by
    funext i
    exact div_eq_inv_mul _ _
  rw [restWave_at_logCoordinate ϑ hp, hu, hr]
  funext i
  change d * transport (rest P) p (fun j => d⁻¹ * transport (boostTo P) (restShape p) a j) i = a i
  rw [transport_const_mul, hi, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]

/-- The scalar sharp-excision integrals over all rest spin components. -/
def radialSliceIntegral {n : ℕ} (ϑ : Cutoff) (width : Option ℝ) (u : Sector n)
    (p : Shell n) (ε : ℝ) (i : Spins n) : ℂ :=
  ∫ y in excision (logCoordinate ϑ (total p)) ε, radialIntegrand ϑ width u p i y

theorem truncated_eq_radialReconstruct {n : ℕ} (ϑ : Cutoff) (width : Option ℝ)
    {p : Shell n} (hp : 2 ≤ n ∧ massShell p) (u : Sector n) (ε : ℝ) :
    truncated ϑ width ε u p = radialReconstruct p (radialSliceIntegral ϑ width u p ε) := by
  funext i
  simp only [truncated, hp, true_and, ite_true]
  rfl

private theorem radialReconstruct_tendsto {X : Type*} {f : Filter X} {n : ℕ} {p : Shell n}
    {a : X → Spins n → ℂ} {b : Spins n → ℂ}
    (h : ∀ i, Tendsto (fun t => a t i) f (𝓝 (b i))) (i : Spins n) :
    Tendsto (fun t => radialReconstruct p (a t) i) f (𝓝 (radialReconstruct p b i)) := by
  unfold radialReconstruct transport
  exact (tendsto_finsetSum _ (fun j _ => tendsto_const_nhds.mul (h j))).div_const _

/-- Componentwise scalar sharp convergence identifies the physical radial limit. -/
theorem transform_eq_radialReconstruct {n : ℕ} (ϑ : Cutoff) (width : Option ℝ)
    {p : Shell n} (hp : 2 ≤ n ∧ massShell p) (u : Sector n) (a : Spins n → ℂ)
    (h : ∀ i, Tendsto (fun ε => radialSliceIntegral ϑ width u p ε i) (𝓝[>] 0) (𝓝 (a i))) :
    Canonical.LogMass.transform ϑ width u p = radialReconstruct p a ∧
      ∀ i, Tendsto (fun ε => truncated ϑ width ε u p i) (𝓝[>] 0)
        (𝓝 (Canonical.LogMass.transform ϑ width u p i)) := by
  have hlim (i : Spins n) :
      Tendsto (fun ε => truncated ϑ width ε u p i) (𝓝[>] 0) (𝓝 (radialReconstruct p a i)) := by
    simpa only [truncated_eq_radialReconstruct ϑ width hp] using radialReconstruct_tendsto h i
  have he : Canonical.LogMass.transform ϑ width u p = radialReconstruct p a := by
    funext i
    simp only [Canonical.LogMass.transform, hp, true_and, ite_true, (hlim i).limUnder_eq]
  refine ⟨he, fun i => ?_⟩
  rw [he]
  exact hlim i

/-- Componentwise absolute integrability and sharp convergence on the scalar
fibres supply the canonical almost-everywhere principal-value contract. -/
theorem hasPrincipalValue_of_radialSlices {n : ℕ} (c : Constants)
    (ϑ : Cutoff) (width : Option ℝ) (u : Sector n)
    (h : ∀ᵐ k ∂(volume : Measure (Shell n)),
      let p : Shell n := c.hbar • k
      2 ≤ n ∧ massShell p →
        (∀ ε > (0 : ℝ), ∀ i,
          IntegrableOn (radialIntegrand ϑ width u p i) (excision (logCoordinate ϑ (total p)) ε)) ∧
        ∃ a : Spins n → ℂ, ∀ i, Tendsto (fun ε => radialSliceIntegral ϑ width u p ε i)
          (𝓝[>] 0) (𝓝 (a i))) :
    HasPrincipalValue c ϑ width u := by
  filter_upwards [h] with k hk
  let p : Shell n := c.hbar • k
  by_cases hp : 2 ≤ n ∧ massShell p
  · obtain ⟨hi, a, hlim⟩ := hk hp
    exact ⟨fun _ => hi, (transform_eq_radialReconstruct ϑ width hp u a hlim).2⟩
  · refine ⟨fun hgood => (hp hgood).elim, fun i => ?_⟩
    change Tendsto (fun ε => truncated ϑ width ε u p i) (𝓝[>] 0)
      (𝓝 (Canonical.LogMass.transform ϑ width u p i))
    simpa only [truncated, Canonical.LogMass.transform, hp, ite_false] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[>] 0) (𝓝 0))

/-- The spin column of a physical input at any log mass lies in the common
unit-rest screen. -/
theorem restWave_screen {n : ℕ} (ϑ : Cutoff) (P : Space3) {q : Shell n}
    (hq : ∀ l, q l ≠ 0) (u : Sector n) (y : ℝ)
    (hu : SpinScreened (shellAt q (massAt ϑ y) (momentumAt ϑ P y))
      (u (shellAt q (massAt ϑ y) (momentumAt ϑ P y)))) :
    SpinScreened q (restWave ϑ P q u y) := by
  let Y := momentumAt ϑ P y
  let m := massAt ϑ y
  let p := shellAt q m Y
  have hY : ‖Y.2‖ < Y.1 := momentumAt_future ϑ P y
  have hm : 0 < m := mul_pos ϑ.massUnit_pos (Real.exp_pos y)
  have hp (l : Fin n) : p l ≠ 0 := by
    change (boostTo Y (m • nullVec (q l))).2 ≠ 0
    rw [← nullVec_pos_smul hm]
    exact momentum_ne_zero (pairBoost Y hY) (smul_ne_zero hm.ne' (hq l))
  have ha := transport_rest_screen Y hY hp hu
  have he : (fun l => (rest Y (nullVec (p l))).2) = m • q := by
    funext l
    rw [nullVec_shellAt q hm.le Y hY, rest_boostTo Y hY]
    rfl
  rw [he] at ha
  exact spinScreened_const_mul _ ((spinScreened_smul_momenta_iff hm.ne').mp ha)

private theorem spinScreened_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} {q : Shell n} {a : X → Spins n → ℂ}
    (ha : ∀ᵐ y ∂μ, SpinScreened q (a y))
    (hi : ∀ i, Integrable (fun y => a y i) μ) :
    SpinScreened q (fun i => ∫ y, a y i ∂μ) := by
  intro l i
  refine ⟨fun r s => integral_congr_ae (ha.mono fun y hy => (hy l i).1 r s), ?_, fun s => ?_⟩
  · rw [← integral_finsetSum _ (fun r _ => hi (Function.update i l (tt r r)))]
    exact integral_eq_zero_of_ae (ha.mono fun y hy => (hy l i).2.1)
  · simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun r _ => (hi (Function.update i l (tt r s))).const_mul _)]
    exact integral_eq_zero_of_ae (ha.mono fun y hy => (hy l i).2.2 s)

private theorem spinScreened_tendsto {X : Type*} {f : Filter X} [NeBot f] {n : ℕ}
    {q : Shell n} {a : X → Spins n → ℂ} {b : Spins n → ℂ}
    (ha : ∀ᶠ y in f, SpinScreened q (a y))
    (hb : ∀ i, Tendsto (fun y => a y i) f (𝓝 (b i))) : SpinScreened q b := by
  intro l i
  refine ⟨fun r s => ?_, ?_, fun s => ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (hb _) (hb _)
      (ha.mono fun y hy => (hy l i).1 r s)
  · exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_finsetSum _ fun r _ => hb (Function.update i l (tt r r))) tendsto_const_nhds
      (ha.mono fun y hy => (hy l i).2.1)
  · exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_finsetSum _ fun r _ =>
        tendsto_const_nhds.mul (hb (Function.update i l (tt r s)))) tendsto_const_nhds
      (ha.mono fun y hy => (hy l i).2.2 s)

/-- The scalar excision and reconstruction preserve the physical screen
when the rest-wave slice is screened almost everywhere on the excision. -/
theorem truncated_screen_of_restWave {n : ℕ} (ϑ : Cutoff) (width : Option ℝ)
    {p : Shell n} (hp : 2 ≤ n ∧ massShell p) (u : Sector n) (ε : ℝ)
    (hi : ∀ i, IntegrableOn (radialIntegrand ϑ width u p i)
      (excision (logCoordinate ϑ (total p)) ε))
    (hs : ∀ᵐ y ∂volume.restrict (excision (logCoordinate ϑ (total p)) ε),
      SpinScreened (restShape p) (restWave ϑ (total p).2 (restShape p) u y)) :
    SpinScreened p (truncated ϑ width ε u p) := by
  rw [truncated_eq_radialReconstruct ϑ width hp]
  apply radialReconstruct_screen hp.2
  exact spinScreened_integral
    (hs.mono fun y hy => spinScreened_const_mul (kernel ϑ width (logCoordinate ϑ (total p)) y) hy) hi

/-- The physical screen is closed under the componentwise canonical limit. -/
theorem transform_screen_of_truncated {n : ℕ} (ϑ : Cutoff) (width : Option ℝ)
    (p : Shell n) (u : Sector n)
    (hs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SpinScreened p (truncated ϑ width ε u p))
    (h : ∀ i, Tendsto (fun ε => truncated ϑ width ε u p i) (𝓝[>] 0)
      (𝓝 (Canonical.LogMass.transform ϑ width u p i))) :
    SpinScreened p (Canonical.LogMass.transform ϑ width u p) :=
  spinScreened_tendsto hs h

/-- The canonical principal-value contract and almost-everywhere screen
control along each rest slice imply screen control in Cartesian coordinates. -/
theorem transform_screen_ae_of_restWave {n : ℕ} (c : Constants)
    (ϑ : Cutoff) (width : Option ℝ) (u : Sector n) (hpv : HasPrincipalValue c ϑ width u)
    (hs : ∀ᵐ k ∂(volume : Measure (Shell n)),
      let p : Shell n := c.hbar • k
      2 ≤ n ∧ massShell p → ∀ᵐ y ∂(volume : Measure ℝ),
        SpinScreened (restShape p) (restWave ϑ (total p).2 (restShape p) u y)) :
    ∀ᵐ k ∂(volume : Measure (Shell n)),
      SpinScreened k (cartesian c (Canonical.LogMass.transform ϑ width u) k) := by
  filter_upwards [hpv, hs] with k hk hscreen
  let p : Shell n := c.hbar • k
  have hc : c.hbar ≠ 0 := c.quantum.ne'
  apply (spinScreened_smul_momenta_iff hc).mp
  have he : cartesian c (Canonical.LogMass.transform ϑ width u) k = fun i =>
      (jac c p : ℂ)⁻¹ * Canonical.LogMass.transform ϑ width u p i := by
    funext i
    exact div_eq_inv_mul _ _
  rw [he]
  apply spinScreened_const_mul
  by_cases hp : 2 ≤ n ∧ massShell p
  · apply transform_screen_of_truncated ϑ width p u _ hk.2
    have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    exact hε.mono fun ε hpos => truncated_screen_of_restWave ϑ width hp u ε
      (hk.1 hp ε hpos) (ae_restrict_of_ae (hscreen hp))
  · intro l i
    simp only [Canonical.LogMass.transform, ite_eq_right hp]
    exact screen_zero (p l)

private theorem transport_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (B : Four → Four)
    (p : Shell n) (v : Spins n → ℂ) (i : Spins n) :
    transport B (p ∘ σ) v (i ∘ σ) = transport B p (fun j => v (j ∘ σ)) i := by
  let e : Spins n ≃ Spins n := Equiv.piCongrLeft (fun _ => Component) σ.symm
  have he (j : Spins n) : e j = j ∘ σ := by
    funext l
    simp [e, Equiv.piCongrLeft_apply_eq_cast]
  unfold transport
  refine (e.sum_comp _).symm.trans ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [he]
  exact congrArg (fun z => z * v (j ∘ σ))
    (Equiv.prod_comp σ fun l => componentTransport B (p l) (j l) (i l))

private theorem restShape_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Shell n) :
    restShape (p ∘ σ) = restShape p ∘ σ := by
  funext l
  simp only [restShape, total_perm, Function.comp_apply]

private theorem shellAt_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : Shell n) (m : ℝ)
    (P : Four) : shellAt (q ∘ σ) m P = shellAt q m P ∘ σ := rfl

theorem restWave_perm {n : ℕ} (ϑ : Cutoff) (σ : Equiv.Perm (Fin n)) (P : Space3)
    (q : Shell n) (u : Sector n) (y : ℝ) (i : Spins n) :
    restWave ϑ P (q ∘ σ) u y (i ∘ σ) =
      restWave ϑ P q (fun p j => u (p ∘ σ) (j ∘ σ)) y i := by
  simp only [restWave, shellAt_perm, transport_perm]

theorem radialIntegrand_perm {n : ℕ} (ϑ : Cutoff) (width : Option ℝ)
    (σ : Equiv.Perm (Fin n)) (p : Shell n) (u : Sector n) (i : Spins n) (y : ℝ) :
    radialIntegrand ϑ width u (p ∘ σ) (i ∘ σ) y =
      radialIntegrand ϑ width (fun q j => u (q ∘ σ) (j ∘ σ)) p i y := by
  simp only [radialIntegrand, total_perm, restShape_perm, restWave_perm]

private theorem radialSliceIntegral_perm {n : ℕ} (ϑ : Cutoff) (width : Option ℝ)
    (σ : Equiv.Perm (Fin n)) (p : Shell n) (u : Sector n) (ε : ℝ) (i : Spins n) :
    radialSliceIntegral ϑ width u (p ∘ σ) ε (i ∘ σ) =
      radialSliceIntegral ϑ width (fun q j => u (q ∘ σ) (j ∘ σ)) p ε i := by
  simp only [radialSliceIntegral, total_perm, radialIntegrand_perm]

theorem radialReconstruct_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Shell n)
    (a : Spins n → ℂ) (i : Spins n) :
    radialReconstruct (p ∘ σ) a (i ∘ σ) = radialReconstruct p (fun j => a (j ∘ σ)) i := by
  simp only [radialReconstruct, total_perm, restShape_perm, transport_perm]

/-- Simultaneously relabeling the momentum and spin legs commutes with
the canonical excisions at every shell, including the zero branch. -/
theorem truncated_perm {n : ℕ} (ϑ : Cutoff) (width : Option ℝ) (ε : ℝ)
    (σ : Equiv.Perm (Fin n)) (p : Shell n) (u : Sector n) (i : Spins n) :
    truncated ϑ width ε u (p ∘ σ) (i ∘ σ) =
      truncated ϑ width ε (fun q j => u (q ∘ σ) (j ∘ σ)) p i := by
  by_cases hp : 2 ≤ n ∧ massShell p
  · have hperm : 2 ≤ n ∧ massShell (p ∘ σ) := ⟨hp.1, (massShell_perm σ p).mpr hp.2⟩
    rw [truncated_eq_radialReconstruct ϑ width hperm, truncated_eq_radialReconstruct ϑ width hp,
      radialReconstruct_perm]
    congr 1
    funext j
    exact radialSliceIntegral_perm ϑ width σ p u ε j
  · have hperm : ¬ (2 ≤ n ∧ massShell (p ∘ σ)) := by simpa only [massShell_perm] using hp
    simp only [truncated, ite_eq_right hp, ite_eq_right hperm]

/-- The canonical physical transform commutes with simultaneous relabeling. -/
theorem transform_perm {n : ℕ} (ϑ : Cutoff) (width : Option ℝ)
    (σ : Equiv.Perm (Fin n)) (p : Shell n) (u : Sector n) (i : Spins n) :
    Canonical.LogMass.transform ϑ width u (p ∘ σ) (i ∘ σ) =
      Canonical.LogMass.transform ϑ width (fun q j => u (q ∘ σ) (j ∘ σ)) p i := by
  simp only [Canonical.LogMass.transform, massShell_perm, truncated_perm]

/-- The Cartesian wave used by the radial carrier is equivariant under
the same simultaneous relabeling of momentum and spin legs. -/
theorem cartesian_transform_invariant_perm {n : ℕ} (c : Constants) (ϑ : Cutoff)
    (width : Option ℝ) (σ : Equiv.Perm (Fin n)) (k : Shell n) (u : Sector n) (i : Spins n) :
    cartesian c (Canonical.LogMass.transform ϑ width (invariant c u)) (k ∘ σ) (i ∘ σ) =
      cartesian c (Canonical.LogMass.transform ϑ width
        (invariant c (fun q j => u (q ∘ σ) (j ∘ σ)))) k i := by
  have hjac (p : Shell n) : jac c (p ∘ σ) = jac c p := by
    unfold jac
    exact Equiv.prod_comp σ (fun l => Real.sqrt ((2 * Real.pi) ^ 3 * 2 * ‖p l‖ / c.hbar ^ 3))
  have hu : (fun p j => invariant c u (p ∘ σ) (j ∘ σ)) =
      invariant c (fun q j => u (q ∘ σ) (j ∘ σ)) := by
    funext p j
    simp only [invariant, hjac]
    rfl
  unfold cartesian
  change Canonical.LogMass.transform ϑ width (invariant c u) ((c.hbar • k) ∘ σ) (i ∘ σ) /
      jac c ((c.hbar • k) ∘ σ) = _
  rw [transform_perm, hu, hjac]

end QG.Scalar.Scattering
