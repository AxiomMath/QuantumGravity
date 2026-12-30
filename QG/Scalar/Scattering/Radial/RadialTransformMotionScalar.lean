import QG.Scalar.Scattering.Radial.RadialTransformMotionWave
import QG.Scalar.Scattering.Radial.OccupationRadialValid

/-! Scalar sign, spatial characters and conjugation of the radial excisions. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate Topology

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel hiding transform
open Recognition Canonical.LogMass QG.Scalar.Binding
open private transport_const_mul from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
open private reverseFour reserve_total_neg reserve_mass_reverse reserve_boost_reverse
  reserve_restShape_neg reserve_component_reverse from QG.Scalar.Scattering.Reserves.ReserveMate

private theorem ae_physical {n : ℕ} (c : Constants) {P : Shell n → Prop}
    (h : ∀ᵐ k ∂volume, P (c.hbar • k)) :
    ∀ᵐ p ∂volume, P p := by
  have hs := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
    (inv_ne_zero c.quantum.ne')).ae h
  simpa only [smul_inv_smul₀ c.quantum.ne'] using hs

private theorem principal_physical (c : Constants) (ϑ : Cutoff) {w : Option ℝ}
    (hw : WidthValid w) {n : ℕ} {u : Sector (2+n)} (hu : Ordered (cartesian c u)) :
    ∀ᵐ p ∂volume,
      (2 ≤ 2+n ∧ massShell p → ∀ ε > (0 : ℝ), ∀ i,
        IntegrableOn (radialIntegrand ϑ w u p i) (excision (logCoordinate ϑ (total p)) ε)) ∧
      ∀ i, Tendsto (fun ε => truncated ϑ w ε u p i) (𝓝[>] 0) (𝓝 (transform ϑ w u p i)) :=
  ae_physical c (occupationRadialProduct_principal c ϑ hw u
    (memLp_occupationRestWave_of_ordered c ϑ n hu)).1

private theorem transport_sign {n : ℕ} (B : Four → Four) (p : Shell n)
    (u : Spins n → ℂ) (i : Spins n) :
    transport B p (fun j => RowSign.weight j * u j) i = RowSign.weight i * transport B p u i := by
  simp only [transport, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun j _ => congrArg (· * u j) ?_
  simp only [RowSign.weight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rcases j l with ⟨r,s⟩ | ⟨⟩ <;> rcases i l with ⟨t,u⟩ | ⟨⟩ <;>
    simp [componentTransport, sc]

private theorem truncated_sign {n : ℕ} (c : Constants) (ϑ : Cutoff) (w : Option ℝ)
    (ε : ℝ) (u : Sector n) {p : Shell n} (hp : 2 ≤ n ∧ massShell p) (i : Spins n) :
    truncated ϑ w ε (RadialMotion.sign.onSector c u) p i = RowSign.weight i * truncated ϑ w ε u p i := by
  have h (j : Spins n) (y : ℝ) :
      radialIntegrand ϑ w (RadialMotion.sign.onSector c u) p j y =
        RowSign.weight j * radialIntegrand ϑ w u p j y := by
    simp only [radialIntegrand, restWave, onSector, transport_sign]
    ring
  simp only [truncated, hp.1, hp.2, true_and, ite_true, h, integral_const_mul, transport_sign, mul_div_assoc]

private theorem spatial_character (c : Constants) (y : Space3) (P Q : Four) (h : P.2 = Q.2) :
    character c.hbar (0,y) P = character c.hbar (0,y) Q := by
  simp [character, h]

private theorem truncated_spatial {n : ℕ} (c : Constants) (ϑ : Cutoff) (w : Option ℝ)
    (ε : ℝ) (u : Sector n) {p : Shell n} (hp : 2 ≤ n ∧ massShell p) (y : Space3) (i : Spins n) :
    truncated ϑ w ε ((RadialMotion.spatial y).onSector c u) p i =
      character c.hbar (0,y) (total p) * truncated ϑ w ε u p i := by
  let z := character c.hbar (0,y) (total p)
  have h (j : Spins n) (t : ℝ) :
      radialIntegrand ϑ w ((RadialMotion.spatial y).onSector c u) p j t =
        z * radialIntegrand ϑ w u p j t := by
    have ht := total_shellAt_momentumAt ϑ (restShape p)
      (total_restShape p (future_total_of_massShell hp.2)) (total p).2 t
    simp only [radialIntegrand, restWave, onSector, ht,
      spatial_character c y (momentumAt ϑ (total p).2 t) (total p) rfl,
      transport_const_mul]
    ring
  simp only [truncated, hp.1, hp.2, true_and, ite_true, h, integral_const_mul, transport_const_mul, mul_div_assoc, z]

private theorem massShell_neg {n : ℕ} (p : Shell n) : massShell (-p) ↔ massShell p := by
  simp [massShell, reserve_total_neg, reserve_mass_reverse]

private theorem transport_conj_reverse {n : ℕ} (P : Four) (p : Shell n) (u : Spins n → ℂ)
    (i : Spins n) :
    transport (boostTo P) p (fun j => conj (u j)) i =
      conj (transport (boostTo (reverseFour P)) (-p) u i) := by
  simp only [transport, map_sum, map_mul, map_prod, Pi.neg_apply, reserve_component_reverse,
    starRingEnd_self_apply]

private theorem momentumAt_neg (ϑ : Cutoff) (P : Space3) (y : ℝ) :
    momentumAt ϑ (-P) y = reverseFour (momentumAt ϑ P y) := by
  simp [momentumAt, reverseFour]

private theorem shellAt_neg {n : ℕ} (q : Shell n) (m : ℝ) (P : Four) :
    shellAt (-q) m (reverseFour P) = -shellAt q m P := by
  funext i
  have h : m • nullVec ((-q) i) = reverseFour (m • nullVec (q i)) := by
    simp [reverseFour, nullVec, Prod.smul_mk, smul_neg]
  rw [shellAt, h, reserve_boost_reverse]
  rfl

private theorem restWave_mate {n : ℕ} (c : Constants) (ϑ : Cutoff) (P : Space3)
    (q : Shell n) (u : Sector n) (y : ℝ) (i : Spins n) :
    restWave ϑ P q (RadialMotion.mate.onSector c u) y i = conj (restWave ϑ (-P) (-q) u y i) := by
  let Y := momentumAt ϑ P y
  let k := shellAt q (massAt ϑ y) Y
  simp only [restWave, onSector, momentumAt_neg, shellAt_neg, map_mul, Complex.conj_ofReal]
  congr 1
  change transport (boostTo (Y.1, -Y.2)) k (fun j => conj (u (-k) j)) i =
    conj (transport (boostTo (reverseFour (Y.1, -Y.2))) (-k) (u (-k)) i)
  exact transport_conj_reverse _ _ _ _

private theorem truncated_mate {n : ℕ} (c : Constants) (ϑ : Cutoff) (w : Option ℝ)
    (ε : ℝ) (u : Sector n) {p : Shell n} (hp : 2 ≤ n ∧ massShell p) (i : Spins n) :
    truncated ϑ w ε (RadialMotion.mate.onSector c u) p i = conj (truncated ϑ w ε u (-p) i) := by
  have hn : 2 ≤ n ∧ massShell (-p) := ⟨hp.1, (massShell_neg p).2 hp.2⟩
  have hlog : logCoordinate ϑ (reverseFour (total p)) = logCoordinate ϑ (total p) := by
    simp only [logCoordinate, reserve_mass_reverse]
  have h (j : Spins n) (y : ℝ) :
      radialIntegrand ϑ w (RadialMotion.mate.onSector c u) p j y = conj (radialIntegrand ϑ w u (-p) j y) := by
    simp only [radialIntegrand, restWave_mate, reserve_total_neg, reserve_restShape_neg,
      hlog, map_mul, Complex.conj_ofReal]
    rfl
  simp only [truncated, hp.1, hp.2, hn.2, true_and, ite_true, h, integral_conj, reserve_total_neg,
    hlog, reserve_mass_reverse, reserve_restShape_neg, map_div₀, Complex.conj_ofReal]
  exact congrArg (· / (halfDensity n (invariantMass (total p)) (total p).1 : ℂ))
    (transport_conj_reverse _ _ _ _)

private theorem transform_sign (c : Constants) (ϑ : Cutoff) {w : Option ℝ}
    (hw : WidthValid w) {n : ℕ} {u : Sector (2+n)} (hu : Ordered (cartesian c u)) :
    transform ϑ w (RadialMotion.sign.onSector c u) =ᵐ[volume] RadialMotion.sign.onSector c (transform ϑ w u) := by
  filter_upwards [principal_physical c ϑ hw hu, ae_shell_massShell c (n := 2+n) (by omega)]
    with p h hp
  funext i
  have hgood : 2 ≤ 2+n ∧ massShell p := ⟨by omega, hp⟩
  have ht := (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => RowSign.weight i) (𝓝[>] (0 : ℝ)) (𝓝 (RowSign.weight i))).mul (h.2 i)
  rw [show (fun ε => RowSign.weight i * truncated ϑ w ε u p i) =
    fun ε => truncated ϑ w ε (RadialMotion.sign.onSector c u) p i from
    funext fun ε => (truncated_sign c ϑ w ε u hgood i).symm] at ht
  exact (ite_eq_left hgood).trans ht.limUnder_eq

private theorem transform_spatial (c : Constants) (ϑ : Cutoff) {w : Option ℝ}
    (hw : WidthValid w) {n : ℕ} {u : Sector (2+n)} (hu : Ordered (cartesian c u)) (y : Space3) :
    transform ϑ w ((RadialMotion.spatial y).onSector c u) =ᵐ[volume] (RadialMotion.spatial y).onSector c (transform ϑ w u) := by
  filter_upwards [principal_physical c ϑ hw hu, ae_shell_massShell c (n := 2+n) (by omega)]
    with p h hp
  funext i
  have hgood : 2 ≤ 2+n ∧ massShell p := ⟨by omega, hp⟩
  have ht := (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => character c.hbar (0,y) (total p)) (𝓝[>] (0 : ℝ)) _).mul (h.2 i)
  rw [show (fun ε => character c.hbar (0,y) (total p) * truncated ϑ w ε u p i) =
    fun ε => truncated ϑ w ε ((RadialMotion.spatial y).onSector c u) p i from
    funext fun ε => (truncated_spatial c ϑ w ε u hgood y i).symm] at ht
  exact (ite_eq_left hgood).trans ht.limUnder_eq

private theorem transform_mate (c : Constants) (ϑ : Cutoff) {w : Option ℝ}
    (hw : WidthValid w) {n : ℕ} {u : Sector (2+n)} (hu : Ordered (cartesian c u)) :
    transform ϑ w (RadialMotion.mate.onSector c u) =ᵐ[volume] RadialMotion.mate.onSector c (transform ϑ w u) := by
  have hneg : MeasurePreserving (fun p : Shell (2+n) => -p) volume volume :=
    volume_preserving_pi (f := fun _ : Fin (2+n) => (Neg.neg : Space3 → Space3))
      (fun _ => Measure.measurePreserving_neg volume)
  filter_upwards [hneg.quasiMeasurePreserving.ae
    (principal_physical c ϑ hw hu), ae_shell_massShell c (n := 2+n) (by omega)] with p h hp
  funext i
  have hgood : 2 ≤ 2+n ∧ massShell p := ⟨by omega, hp⟩
  have ht := (Complex.continuous_conj.tendsto _).comp (h.2 i)
  change Tendsto (fun ε => conj (truncated ϑ w ε u (-p) i)) _ _ at ht
  rw [show (fun ε => conj (truncated ϑ w ε u (-p) i)) =
    fun ε => truncated ϑ w ε (RadialMotion.mate.onSector c u) p i from
    funext fun ε => (truncated_mate c ϑ w ε u hgood i).symm] at ht
  exact (ite_eq_left hgood).trans ht.limUnder_eq

end QG.Scalar.Scattering.RadialMotion
