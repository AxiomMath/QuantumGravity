import QG.Scalar.Scattering.LowerClock.LowerClockBandAdjoint
import QG.Scalar.Scattering.LowerClock.LowerClockBandDomain
import QG.Scalar.Scattering.Radial.RadialTimedActiveEntry
import QG.Scalar.Scattering.LowerClock.LiftCoreForm

/-! Complex linearity in the incoming column of the actual principal-value lift. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass RadialForms

variable {c : Constants} {x : Realized c}

open private invariant_cartesian_of_massShell from QG.Scalar.Scattering.Delay.ActiveRadialPairing
open private contraction_add_left_radial contraction_smul_left_radial
  from QG.Scalar.Scattering.Radial.RadialTimedActiveEntry
open private spectator_add spectator_smul from QG.Scalar.Scattering.LowerClock.LiftCoreForm

private theorem lowerClock_ordered_add {r : ℕ} {u v : Sector r}
    (hu : Ordered u) (hv : Ordered v) : Ordered (u + v) := by
  refine ⟨fun i => (hu.1 i).add (hv.1 i), ?_⟩
  filter_upwards [hu.2, hv.2] with k hku hkv
  exact fun i j => Boson.screen_add (hku i j) (hkv i j)

private theorem lowerClock_ordered_smul {r : ℕ} {u : Sector r} (a : ℂ)
    (hu : Ordered u) : Ordered (a • u) := by
  refine ⟨fun i => (hu.1 i).const_smul a, ?_⟩
  filter_upwards [hu.2] with k hku
  exact fun i j => Boson.screen_smul a (hku i j)

private theorem lowerClock_cartesian_combination {r : ℕ} (a b : ℂ) (u v : Sector r) :
    cartesian c (a • u + b • v) = a • cartesian c u + b • cartesian c v := by
  funext k i
  simp only [cartesian, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc]

private theorem lowerClock_transform_combination (ϑ : Cutoff) {w : Option ℝ}
    (hw : WidthValid w) {m : ℕ} (a b : ℂ) {z u v : Sector (2+m)}
    (hz : Ordered (cartesian c z)) (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (he : z =ᵐ[volume] a • u + b • v) :
    cartesian c (transform ϑ w z) =ᵐ[volume]
      a • cartesian c (transform ϑ w u) + b • cartesian c (transform ϑ w v) := by
  have hcomb : Ordered (cartesian c (a • u + b • v)) := by
    rw [lowerClock_cartesian_combination]
    exact lowerClock_ordered_add (lowerClock_ordered_smul a hu) (lowerClock_ordered_smul b hv)
  have hem := he.filter_mono
    (withDensity_absolutelyContinuous (volume : Measure (Shell (2+m)))
      (fun p => ENNReal.ofReal (onShell p))).ae_le
  have hun : Ordered (cartesian c (a • u)) := by
    have h := lowerClock_cartesian_combination (c := c) a 0 u u
    simp only [zero_smul, add_zero] at h
    rw [h]
    exact lowerClock_ordered_smul a hu
  have hvn : Ordered (cartesian c (b • v)) := by
    have h := lowerClock_cartesian_combination (c := c) b 0 v v
    simp only [zero_smul, add_zero] at h
    rw [h]
    exact lowerClock_ordered_smul b hv
  exact (occupationRadialTransform_congr c ϑ hw hz hcomb hem).trans
    ((occupationRadialTransform_add c ϑ hw hun hvn).trans
      ((occupationRadialTransform_smul c ϑ hw a hu).add (occupationRadialTransform_smul c ϑ hw b hv)))

private theorem lowerClock_transform_combination_conserving (p : Packets x) {m s : ℕ}
    (hs : 2 ≤ s) (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w)
    (a b : ℂ) {z u v : Sector (2+m)}
    (hz : Ordered (cartesian c z)) (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (he : z =ᵐ[volume] a • u + b • v) :
    ∀ᵐ q ∂p.measure (2+m) s,
      transform ϑ w z q.1 = (a • transform ϑ w u + b • transform ϑ w v) q.1 := by
  let hμ := p.coarea (2+m) s (by omega) hs
  obtain ⟨hL, _⟩ := ae_shell_projections hμ (local_marginals hμ)
  have hscale := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+m)))
    (inv_ne_zero c.quantum.ne')).comp hL
  filter_upwards [hμ.1, hscale.ae (lowerClock_transform_combination ϑ hw a b hz hu hv he)] with q hq h
  simp only [Function.comp_apply] at h
  have h0 := invariant_cartesian_of_massShell (c := c) (transform ϑ w z) hq.1
  have h1 := invariant_cartesian_of_massShell (c := c) (transform ϑ w u) hq.1
  have h2 := invariant_cartesian_of_massShell (c := c) (transform ϑ w v) hq.1
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← h0, ← h1, ← h2]
  change (jac c q.1 : ℂ) * cartesian c (transform ϑ w z) (c.hbar⁻¹ • q.1) i =
    a * ((jac c q.1 : ℂ) * cartesian c (transform ϑ w u) (c.hbar⁻¹ • q.1) i) +
    b * ((jac c q.1 : ℂ) * cartesian c (transform ϑ w v) (c.hbar⁻¹ • q.1) i)
  rw [congrFun h i]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem lowerClock_entry_combination (p : Packets x) {r s : ℕ} (K : KernelRS r s)
    (a b : ℂ) (z u v : Sector r) (q : Sector s)
    (he : ∀ᵐ t ∂p.measure r s, z t.1 = (a • u + b • v) t.1)
    (hu : readable p K u q) (hv : readable p K v q) :
    entry p K z q = a * entry p K u q + b * entry p K v q := by
  unfold entry
  calc
    _ = ∫ t, contraction K (a • u + b • v) q t ∂p.measure r s := by
      apply integral_congr_ae
      filter_upwards [he] with t ht
      simp only [contraction, ht]
    _ = _ := by
      simp_rw [contraction_add_left_radial, contraction_smul_left_radial]
      rw [integral_add (hu.const_mul _) (hv.const_mul _), integral_const_mul, integral_const_mul]

private theorem lowerClock_active_combination (p : Packets x) {m s : ℕ} (hs : 2 ≤ s)
    (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w) (K : KernelRS (2+m) s) (a b : ℂ)
    (z u v : Sector (2+m)) (q : Sector s)
    (he : z =ᵐ[volume] a • u + b • v)
    (hz : Ordered (cartesian c z))
    (hu : activeDomain p ϑ w K u q) (hv : activeDomain p ϑ w K v q) :
    active p ϑ w K z q = a * active p ϑ w K u q + b * active p ϑ w K v q := by
  let hμ := p.coarea (2+m) s (by omega) hs
  obtain ⟨hL, _⟩ := ae_shell_projections hμ (local_marginals hμ)
  have h₁ := lowerClock_entry_combination p K a b z u v (transform ϑ w q)
    (hL.ae he) hu.2.2.2.2.1 hv.2.2.2.2.1
  have h₂ := lowerClock_entry_combination p K a b (transform ϑ w z) (transform ϑ w u) (transform ϑ w v) q
    (lowerClock_transform_combination_conserving p hs ϑ hw a b hz hu.1 hv.1 he)
    hu.2.2.2.2.2 hv.2.2.2.2.2
  unfold active
  rw [h₁, h₂]
  ring

private theorem lowerClock_lifted_combination (p : Packets x) {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w)
    (K : KernelRS r s) (n : ℕ) (a b : ℂ) (z u v q : x.H.E)
    (he : ∀ i : Spins n, ∀ᵐ k : Shell n ∂volume,
      spectator (r := r) x z k i =ᵐ[volume] a • spectator x u k i + b • spectator x v k i)
    (hu : Sections x (active p ϑ w K) (activeDomain p ϑ w K) n u q)
    (hv : Sections x (active p ϑ w K) (activeDomain p ϑ w K) n v q) :
    RadialForms.lifted x (active p ϑ w K) n z q =
      a * RadialForms.lifted x (active p ϑ w K) n u q +
        b * RadialForms.lifted x (active p ϑ w K) n v q := by
  obtain ⟨m, rfl⟩ : ∃ m, r = 2+m := ⟨r-2, by omega⟩
  unfold RadialForms.lifted
  have h (i : Spins n) :
      (∫ k, active p ϑ w K (spectator x z k i) (spectator x q k i)) =
        a * (∫ k, active p ϑ w K (spectator x u k i) (spectator x q k i)) +
          b * (∫ k, active p ϑ w K (spectator x v k i) (spectator x q k i)) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hu i).2.const_mul _) ((hv i).2.const_mul _)]
    apply integral_congr_ae
    filter_upwards [he i, (hu i).1, (hv i).1, spectator_cartesian_ordered (2+m) n z i]
      with k hk hku hkv hkz
    exact lowerClock_active_combination p hs ϑ hw K a b _ _ _ _ hk hkz hku hkv
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem lowerClock_lifted_add_left (p : Packets x) {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w) (K : KernelRS r s) (n : ℕ)
    (u v q : x.H.E) (hu : Sections x (active p ϑ w K) (activeDomain p ϑ w K) n u q)
    (hv : Sections x (active p ϑ w K) (activeDomain p ϑ w K) n v q) :
    RadialForms.lifted x (active p ϑ w K) n (u+v) q =
      RadialForms.lifted x (active p ϑ w K) n u q + RadialForms.lifted x (active p ϑ w K) n v q := by
  simpa only [one_smul, one_mul] using
    lowerClock_lifted_combination p hr hs ϑ hw K n 1 1 (u+v) u v q
      (fun i => by simpa only [one_smul] using (spectator_add (r := r) u v i)) hu hv

theorem lowerClock_lifted_smul_left (p : Packets x) {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w) (K : KernelRS r s) (n : ℕ)
    (a : ℂ) (u q : x.H.E) (hu : Sections x (active p ϑ w K) (activeDomain p ϑ w K) n u q) :
    RadialForms.lifted x (active p ϑ w K) n (a • u) q =
      a * RadialForms.lifted x (active p ϑ w K) n u q := by
  simpa only [zero_smul, add_zero, zero_mul] using
    lowerClock_lifted_combination p hr hs ϑ hw K n a 0 (a • u) u u q
      (fun i => by simpa only [zero_smul, add_zero] using (spectator_smul (r := r) a u i)) hu hu

theorem lowerClock_lifted_zero_left (p : Packets x) {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w) (K : KernelRS r s) (n : ℕ)
    (u q : x.H.E) (h0 : x.F.wave (r+n) u =ᵐ[volume] 0)
    (hu : Sections x (active p ϑ w K) (activeDomain p ϑ w K) n u q) :
    RadialForms.lifted x (active p ϑ w K) n u q = 0 := by
  simpa only [zero_smul, add_zero, zero_mul] using
    lowerClock_lifted_combination p hr hs ϑ hw K n 0 0 u u u q
      (fun i => by simpa only [zero_smul, add_zero] using spectator_ae_zero u h0 i) hu hu

end QG.Scalar.Scattering
