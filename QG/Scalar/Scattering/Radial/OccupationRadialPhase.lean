import QG.Scalar.Scattering.Radial.OccupationLogMassInverse
import QG.Scalar.Scattering.Radial.OccupationRestWaveLp
import QG.Scalar.Scattering.Radial.RadialProductFree
import QG.Boson.Diagonal
import QG.Scalar.Scattering.Collision.Generators.Core

/-! Exact free evolution on the canonical occupation rest-wave classes. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

variable {H : Hilbert}

private def fockCoordinates {hbar : ℝ} (F : Fock H hbar) : Boson.Sectors H :=
  ⟨F.wave, F.valid, F.inner, F.full⟩

/-- Bounded functions of the realized Fock energy multiply each Cartesian wave. -/
theorem fock_energy_bounded_wave {hbar : ℝ} (F : Fock H hbar) {f : ℝ → ℂ}
    (hf : IsBoundedBorel f) (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, F.wave n (F.energy.bounded f v) k = f (freeTotal hbar k).1 • F.wave n v k := by
  let S := fockCoordinates F
  let q (i : Boson.WaveIndex) (k : Shell i.1) := (freeTotal hbar k).1
  have hq (i : Boson.WaveIndex) : Measurable (q i) :=
    measurable_fst.comp ((Boson.ShellObservable.charge hbar).measurable i.1)
  have hp (B : Set ℝ) (hB : MeasurableSet B) (w : H.E) (i : Boson.WaveIndex) :
      ∀ᵐ k ∂Boson.waveMeasure i,
        S.coordinate i (F.energy.P B w) k = if q i k ∈ B then S.coordinate i w k else 0 := by
    rw [F.totalEnergy B hB]
    filter_upwards [F.particles (Prod.fst ⁻¹' B) (measurable_fst hB) i.1 w,
      S.coordinate_ae i (F.charge.P (Prod.fst ⁻¹' B) w), S.coordinate_ae i w] with k hk hu hv
    rw [hu]
    by_cases h : q i k ∈ B
    · rw [ite_eq_left h, hv]
      rw [ite_eq_left (show freeTotal hbar k ∈ Prod.fst ⁻¹' B from h)] at hk
      exact congrFun hk i.2
    · rw [ite_eq_right h]
      rw [ite_eq_right (show freeTotal hbar k ∉ Prod.fst ⁻¹' B from h)] at hk
      exact congrFun hk i.2
  refine (ae_all_iff.2 fun i : Spins n => ?_).mono fun k hk => funext hk
  filter_upwards [QG.Spectral.sectorBounded S.coordinate_sum hq hp hf v ⟨n, i⟩,
    S.coordinate_ae ⟨n, i⟩ (F.energy.bounded f v), S.coordinate_ae ⟨n, i⟩ v] with k hk hu hv
  exact hu.symm.trans (hk.trans (congrArg (f (freeTotal hbar k).1 * ·) hv))

/-- Each realized Fock wave gives an ordered invariant packet. -/
theorem ordered_cartesian_invariant_fock_wave (c : Constants) (F : Fock H c.hbar)
    (n : ℕ) (v : H.E) : Ordered (cartesian c (invariant c (F.wave (2+n) v))) := by
  have he := ae_cartesian_invariant c (F.wave (2+n) v)
  refine ⟨fun i => (memLp_congr_ae (he.mono fun _ h => congrFun h i)).2 ((F.valid (2+n) v).1 i), ?_⟩
  filter_upwards [he, (F.valid (2+n) v).2.2] with k hk hs
  simpa only [hk] using hs

private theorem ae_occupationLogMassShell_cartesian (c : Constants) (ϑ : Cutoff) (n : ℕ)
    {P : Shell (2+n) → Prop} (h : ∀ᵐ k ∂volume, P k) :
    ∀ᵐ z ∂occupationLogMassProduct n,
      P (c.hbar⁻¹ • occupationLogMassShell ϑ z) := by
  have hs := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+n)))
    (inv_ne_zero c.quantum.ne')).ae h
  have hp := hs.filter_mono (withDensity_absolutelyContinuous (volume : Measure (Shell (2+n)))
    (fun p => ENNReal.ofReal (onShell p))).ae_le
  exact (quasiMeasurePreserving_occupationLogMassShell ϑ n).ae hp

private theorem restWave_of_shell_smul {n : ℕ} (ϑ : Cutoff) (P : Space3) (q : Shell n)
    (y : ℝ) (i : Spins n) {u v : Sector n} (a : ℂ)
    (h : u (shellAt q (massAt ϑ y) (momentumAt ϑ P y)) =
      a • v (shellAt q (massAt ϑ y) (momentumAt ϑ P y))) :
    restWave ϑ P q u y i = a * restWave ϑ P q v y i := by
  simp only [restWave, transport, h, Pi.smul_apply, smul_eq_mul,
    mul_left_comm _ a, ← Finset.mul_sum]

private theorem restWave_of_shell_add {n : ℕ} (ϑ : Cutoff) (P : Space3) (q : Shell n)
    (y : ℝ) (i : Spins n) {u v w : Sector n}
    (h : u (shellAt q (massAt ϑ y) (momentumAt ϑ P y)) =
      v (shellAt q (massAt ϑ y) (momentumAt ϑ P y)) +
      w (shellAt q (massAt ϑ y) (momentumAt ϑ P y))) :
    restWave ϑ P q u y i = restWave ϑ P q v y i + restWave ϑ P q w y i := by
  simp only [restWave, transport, h, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem occupationFockRestWave_memLp (c : Constants) (ϑ : Cutoff) (F : Fock H c.hbar)
    (n : ℕ) (i : Spins (2+n)) (v : H.E) :
    MemLp (fun z : OccupationLogMassSpace n =>
      restWave ϑ z.1.1 z.1.2 (invariant c (F.wave (2+n) v)) z.2 i) 2
      (occupationLogMassProduct n) :=
  memLp_occupationRestWave_of_ordered c ϑ n (ordered_cartesian_invariant_fock_wave c F n v) i

/-- The canonical product L² coordinate of a realized Fock vector at one spin. -/
def occupationFockRestLp (c : Constants) (ϑ : Cutoff) (F : Fock H c.hbar) (n : ℕ)
    (i : Spins (2+n)) : H.E →ₗ[ℂ]
      RadialProductL2 ((volume : Measure Space3).prod (occupationRestMeasure n)) :=
  show H.E →ₗ[ℂ] Lp ℂ 2 (occupationLogMassProduct n) from {
    toFun v := (occupationFockRestWave_memLp c ϑ F n i v).toLp _
    map_add' v w := by
      apply Lp.ext
      let V (w : H.E) := (occupationFockRestWave_memLp c ϑ F n i w).toLp _
      filter_upwards [(occupationFockRestWave_memLp c ϑ F n i (v + w)).coeFn_toLp,
        (occupationFockRestWave_memLp c ϑ F n i v).coeFn_toLp,
        (occupationFockRestWave_memLp c ϑ F n i w).coeFn_toLp, Lp.coeFn_add (V v) (V w),
        ae_occupationLogMassShell_cartesian c ϑ n ((fockCoordinates F).wave_add (2+n) v w)]
          with z hvw hv hw ha hz
      rw [hvw, ha, Pi.add_apply, hv, hw]
      apply restWave_of_shell_add
      funext j
      have hj := congrFun hz j
      change F.wave (2+n) (v + w) (c.hbar⁻¹ • occupationLogMassShell ϑ z) j =
        _ at hj
      simp only [occupationLogMassShell, fockCoordinates] at hj
      simp only [invariant, hj, Pi.add_apply, mul_add]
    map_smul' a v := by
      apply Lp.ext
      let V (w : H.E) := (occupationFockRestWave_memLp c ϑ F n i w).toLp _
      filter_upwards [(occupationFockRestWave_memLp c ϑ F n i (a • v)).coeFn_toLp,
        (occupationFockRestWave_memLp c ϑ F n i v).coeFn_toLp, Lp.coeFn_smul a (V v),
        ae_occupationLogMassShell_cartesian c ϑ n ((fockCoordinates F).wave_smul (2+n) a v)]
          with z hav hv ha hz
      simp only [RingHom.id_apply]
      rw [hav, ha, Pi.smul_apply, hv, smul_eq_mul]
      apply restWave_of_shell_smul
      funext j
      have hj := congrFun hz j
      change F.wave (2+n) (a • v) (c.hbar⁻¹ • occupationLogMassShell ϑ z) j =
        _ at hj
      simp only [occupationLogMassShell, fockCoordinates] at hj
      simp only [invariant, hj, Pi.smul_apply, smul_eq_mul,
        mul_left_comm _ a]
  }

theorem occupationFockRestLp_ae (c : Constants) (ϑ : Cutoff) (F : Fock H c.hbar) (n : ℕ)
    (i : Spins (2+n)) (v : H.E) :
    occupationFockRestLp c ϑ F n i v =ᵐ[occupationLogMassProduct n]
      fun z => restWave ϑ z.1.1 z.1.2 (invariant c (F.wave (2+n) v)) z.2 i :=
  (occupationFockRestWave_memLp c ϑ F n i v).coeFn_toLp

/-- The exact product phase uses the energy of the reconstructed total momentum. -/
theorem occupationFockRestLp_free (c : Constants) (ϑ : Cutoff) (F : Fock H c.hbar) (n : ℕ)
    (i : Spins (2+n)) (t : ℝ) (v : H.E) :
    occupationFockRestLp c ϑ F n i (F.free t v) =
      productRadialPhase ϑ measurable_fst (t / c.hbar) (occupationFockRestLp c ϑ F n i v) := by
  apply Lp.ext
  have hfree := fock_energy_bounded_wave F (Recognition.forwardBB c.hbar t) (2+n) v
  filter_upwards [occupationFockRestLp_ae c ϑ F n i (F.free t v),
    occupationFockRestLp_ae c ϑ F n i v,
    productRadialPhase_ae ϑ measurable_fst (t / c.hbar) (occupationFockRestLp c ϑ F n i v),
    ae_occupationLogMassShell_cartesian c ϑ n hfree,
    ae_occupationLogMassProduct_restTotal n] with z h₁ h₂ hphase hfree hrest
  refine h₁.trans (Eq.trans ?_ (hphase.trans (congrArg (_ * ·) h₂)).symm)
  have hT : total (occupationLogMassShell ϑ z) = momentumAt ϑ z.1.1 z.2 :=
    total_shellAt_momentumAt ϑ z.1.2 hrest z.1.1 z.2
  have he : freeTotal c.hbar (c.hbar⁻¹ • occupationLogMassShell ϑ z) =
      momentumAt ϑ z.1.1 z.2 := by
    rw [freeTotal_eq_total, smul_inv_smul₀ c.quantum.ne', hT]
  have hfactor : forward c.hbar t (momentumAt ϑ z.1.1 z.2).1 =
      productRadialPhaseFactor ϑ Prod.fst (t / c.hbar) z := by
    unfold forward productRadialPhaseFactor cis
    have htime : t * (momentumAt ϑ z.1.1 z.2).1 / c.hbar =
        (t / c.hbar) * (momentumAt ϑ z.1.1 z.2).1 := by ring
    rw [htime, Complex.ofReal_neg, neg_mul, mul_neg]
  apply restWave_of_shell_smul
  funext j
  have hj := congrFun hfree j
  change F.wave (2+n) (F.free t v) (c.hbar⁻¹ • occupationLogMassShell ϑ z) j = _ at hj
  rw [he, hfactor] at hj
  unfold occupationLogMassShell at hj
  simp only [invariant, hj, Pi.smul_apply, smul_eq_mul,
    mul_left_comm _ (productRadialPhaseFactor ϑ Prod.fst (t / c.hbar) z)]

end QG.Scalar.Scattering
