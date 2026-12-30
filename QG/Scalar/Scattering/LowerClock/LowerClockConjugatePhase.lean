import QG.Scalar.Scattering.LowerClock.LowerClockRestConjugate

/-! Active radial conjugation with the actual total-energy phases. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.LogMass

variable {c : Constants} {x : Realized c}

open private RestBase SpectatorRest spectatorRestVolume restBaseVolume restAssoc_preserving
  append_swap_volume_preserving spectatorRestWave memLp_spectatorRestWave
  from QG.Scalar.Scattering.Radial.RadialSpectator
open private lowerClock_restActiveMomentum lowerClock_restActiveMomentum_quasi lowerClock_restInputLp
  from QG.Scalar.Scattering.LowerClock.LowerClockRestInput
open private restWave_of_shell_smul from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private radialProductOperator_ae_baseFactor from QG.Scalar.Scattering.Delay.DelayStarPhase

set_option maxHeartbeats 950000

private theorem lowerClock_freeTotal_append (c : Constants) {r n : ℕ} (p : Shell r)
    (k : Shell n) : freeTotal c.hbar (Fin.append (c.hbar⁻¹ • p) k) = total p + freeTotal c.hbar k := by
  have happend : c.hbar • Fin.append (c.hbar⁻¹ • p) k = Fin.append p (c.hbar • k) := by
    funext a
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a
    · simp only [Pi.smul_apply, Fin.append_left, smul_smul, mul_inv_cancel₀ c.quantum.ne',
        one_smul]
    · simp only [Pi.smul_apply, Fin.append_right]
  rw [freeTotal_eq_total c (Fin.append _ _), happend, total_append, ← freeTotal_eq_total c k]

private theorem forward_split_active (hbar t E e : ℝ) :
    forward hbar t (E + e) = forward hbar t e * cis (-(t / hbar * E)) := by
  unfold forward cis
  have htime : t * (E + e) / hbar = t * e / hbar + t / hbar * E := by ring
  rw [htime, Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_neg]
  congr 2
  ring

/-- The actual free action splits into the spectator phase and the active phase. -/
private theorem lowerClock_restWave_free (ϑ : Cutoff) (m n : ℕ)
    (v : x.H.E) (a : Spins n) (i : Spins (2+m)) (t : ℝ) :
    ∀ᵐ z ∂spectatorRestVolume m n,
      spectatorRestWave ϑ m n (x.F.free t v) a z i =
      forward c.hbar t (freeTotal c.hbar z.1.1).1 *
        productRadialPhaseFactor ϑ (fun b : Shell n × RestBase m => b.2.1) (t / c.hbar) z *
        spectatorRestWave ϑ m n v a z i := by
  let f (z : SpectatorRest m n) : Shell (2+m+n) :=
    Fin.append (c.hbar⁻¹ • lowerClock_restActiveMomentum ϑ m n z) z.1.1
  have hf : QuasiMeasurePreserving f (spectatorRestVolume m n) volume := by
    have hs := QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id (volume : Measure (Shell n)))
      (quasiMeasurePreserving_smul (volume : Measure (Shell (2+m))) (inv_ne_zero c.quantum.ne'))
    exact (append_swap_volume_preserving (2+m) n).quasiMeasurePreserving.comp
      (hs.comp (lowerClock_restActiveMomentum_quasi ϑ m n))
  have hr : ∀ᵐ z : SpectatorRest m n ∂spectatorRestVolume m n,
      total z.1.2.2 = (1, 0) :=
    (restAssoc_preserving m n).quasiMeasurePreserving.ae
      (quasiMeasurePreserving_snd.ae (ae_occupationLogMassProduct_restTotal m))
  filter_upwards [hf.ae (fock_energy_bounded_wave x.F (forwardBB c.hbar t) (2+m+n) v), hr]
    with z hz hrest
  let p := lowerClock_restActiveMomentum ϑ m n z
  have hp : total p = momentumAt ϑ z.1.2.1 z.2 :=
    total_shellAt_momentumAt ϑ z.1.2.2 hrest z.1.2.1 z.2
  change x.F.wave (2+m+n) (x.F.free t v) (f z) =
    forward c.hbar t (freeTotal c.hbar (f z)).1 • x.F.wave (2+m+n) v (f z) at hz
  rw [show freeTotal c.hbar (f z) = total p + freeTotal c.hbar z.1.1 from
    lowerClock_freeTotal_append c p z.1.1, hp, Prod.fst_add, forward_split_active] at hz
  have hcol := restWave_of_shell_smul ϑ z.1.2.1 z.1.2.2 z.2 i
    (u := spectator x (x.F.free t v) z.1.1 a)
    (v := spectator x v z.1.1 a)
    (forward c.hbar t (freeTotal c.hbar z.1.1).1 *
      productRadialPhaseFactor ϑ (fun b : Shell n × RestBase m => b.2.1) (t / c.hbar) z)
  refine hcol ?_
  change spectator x (x.F.free t v) z.1.1 a p =
    (forward c.hbar t (freeTotal c.hbar z.1.1).1 *
      productRadialPhaseFactor ϑ (fun b : Shell n × RestBase m => b.2.1) (t / c.hbar) z) •
       spectator x v z.1.1 a p
  funext j
  have hj := congrFun hz (Fin.append j a)
  simp only [spectator, invariant, Pi.smul_apply, smul_eq_mul] at *
  change (jac c p : ℂ) * x.F.wave (2+m+n) (x.F.free t v) (f z) (Fin.append j a) = _
  rw [hj]
  change _ = (forward c.hbar t (freeTotal c.hbar z.1.1).1 *
    cis (-(t / c.hbar * (momentumAt ϑ z.1.2.1 z.2).1))) *
    ((jac c p : ℂ) * x.F.wave (2+m+n) v (f z) (Fin.append j a))
  ring

private def lowerClock_spectatorPhase (c : Constants) (m n : ℕ) (t : ℝ)
    (b : Shell n × RestBase m) : ℂ :=
  forward c.hbar t (freeTotal c.hbar b.1).1

private theorem lowerClock_spectatorPhase_measurable (c : Constants) (m n : ℕ) (t : ℝ) :
    Measurable (lowerClock_spectatorPhase c m n t) :=
  (forwardBB c.hbar t).1.comp ((measurable_fst.comp
    ((Boson.ShellObservable.charge c.hbar).measurable n)).comp measurable_fst)

private theorem lowerClock_spectatorPhase_cancel (c : Constants) (m n : ℕ) (t : ℝ)
    (b : Shell n × RestBase m) :
    lowerClock_spectatorPhase c m n (-t) b * lowerClock_spectatorPhase c m n t b = 1 := by
  unfold lowerClock_spectatorPhase
  simp only [forwardWave]
  have h : wave (-(-t) / c.hbar) * wave (-t / c.hbar) = (1 : ℝ → ℂ) := by
    rw [← waveAdd]
    have htime : -(-t) / c.hbar + -t / c.hbar = 0 := by ring
    rw [htime, waveZero]
  exact congrFun h (freeTotal c.hbar b.1).1

private theorem lowerClock_restInputLp_free (ϑ : Cutoff) (m n : ℕ)
    (v : x.H.E) (a : Spins n) (i : Spins (2+m)) (t : ℝ) :
    lowerClock_restInputLp ϑ m n (x.F.free t v) a i =ᵐ[spectatorRestVolume m n]
    fun z => lowerClock_spectatorPhase c m n t z.1 *
      productRadialPhase ϑ (measurable_fst.comp measurable_snd :
        Measurable (fun b : Shell n × RestBase m => b.2.1)) (t / c.hbar)
          (lowerClock_restInputLp ϑ m n v a i) z := by
  let h := (measurable_fst.comp measurable_snd :
    Measurable (fun b : Shell n × RestBase m => b.2.1))
  filter_upwards [(memLp_spectatorRestWave ϑ m n (x.F.free t v) a i).coeFn_toLp,
    (memLp_spectatorRestWave ϑ m n v a i).coeFn_toLp,
    productRadialPhase_ae ϑ h (t / c.hbar) (lowerClock_restInputLp ϑ m n v a i),
    lowerClock_restWave_free ϑ m n v a i t] with z h₁ h₂ h₃ h₄
  change lowerClock_restInputLp ϑ m n (x.F.free t v) a i z =
    lowerClock_spectatorPhase c m n t z.1 *
      productRadialPhase ϑ h (t / c.hbar) (lowerClock_restInputLp ϑ m n v a i) z
  rw [h₃]
  change lowerClock_restInputLp ϑ m n v a i z = _ at h₂
  exact h₁.trans (h₄.trans ((mul_assoc _ _ _).trans
    (congrArg (fun y => lowerClock_spectatorPhase c m n t z.1 *
      (productRadialPhaseFactor ϑ (fun b : Shell n × RestBase m => b.2.1) (t / c.hbar) z * y))
        h₂.symm)))

/-- The spectator free phase cancels in the physical active conjugation. -/
private theorem lowerClock_rest_conjugate_ae (ϑ : Cutoff) (w : ℝ) (m n : ℕ)
    (v : x.H.E) (a : Spins n) (i : Spins (2+m)) (t : ℝ) :
    let h : Measurable (fun b : Shell n × RestBase m => b.2.1) := measurable_fst.comp measurable_snd
    let μ := (volume : Measure (Shell n)).prod (restBaseVolume m)
    ∀ᵐ z ∂spectatorRestVolume m n,
      productRadialConjugate ϑ h (radialFourierOperator ϑ w) (t / c.hbar)
        (lowerClock_restInputLp ϑ m n v a i) z =
      forward c.hbar (-t) ((momentumAt ϑ z.1.2.1 z.2).1 + (freeTotal c.hbar z.1.1).1) *
        radialProductOperator μ (radialFourierOperator ϑ w) (lowerClock_restInputLp ϑ m n (x.F.free t v) a i) z := by
  let h := (measurable_fst.comp measurable_snd :
    Measurable (fun b : Shell n × RestBase m => b.2.1))
  let μ := (volume : Measure (Shell n)).prod (restBaseVolume m)
  let T := radialFourierOperator ϑ w
  let f := lowerClock_restInputLp ϑ m n v a i
  let F := radialProductOperator μ T (lowerClock_restInputLp ϑ m n (x.F.free t v) a i)
  let G := radialProductOperator μ T (productRadialPhase ϑ h (t / c.hbar) f)
  have hFG : F =ᵐ[spectatorRestVolume m n] fun z => lowerClock_spectatorPhase c m n t z.1 * G z :=
    radialProductOperator_ae_baseFactor T (lowerClock_spectatorPhase_measurable c m n t) _ _
      (lowerClock_restInputLp_free ϑ m n v a i t)
  filter_upwards [productRadialPhase_ae ϑ h (-(t / c.hbar)) G, hFG] with z hz hs
  change productRadialPhase ϑ h (-(t / c.hbar)) G z = _
  rw [hz, hs, forward_split_active]
  have hact : cis (-((-t) / c.hbar * (momentumAt ϑ z.1.2.1 z.2).1)) =
      productRadialPhaseFactor ϑ (fun b : Shell n × RestBase m => b.2.1) (-(t / c.hbar)) z := by
    simp only [productRadialPhaseFactor, neg_div]
  rw [hact]
  change _ = (lowerClock_spectatorPhase c m n (-t) z.1 * _) * (lowerClock_spectatorPhase c m n t z.1 * G z)
  rw [mul_mul_mul_comm, lowerClock_spectatorPhase_cancel, one_mul]
  rfl

end QG.Scalar.Scattering
