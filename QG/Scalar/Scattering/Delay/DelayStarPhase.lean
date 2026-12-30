import QG.Scalar.Scattering.Delay.DelayStarSections
import QG.Scalar.Scattering.Radial.RadialProductFree

/-! The actual free phase in the masked pair's spectator and rest variables. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay Canonical.LogMass

variable {c : Constants} {x : Realized c}

open private RestBase SpectatorRest spectatorRestVolume restBaseVolume restAssoc
  restAssoc_preserving append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private restWave_of_shell_smul from QG.Scalar.Scattering.Radial.OccupationRadialPhase

private def spectatorRestActiveMomentum (ϑ : Cutoff) (n : ℕ) (z : SpectatorRest 0 n) :
    Shell 2 := occupationLogMassShell ϑ (n := 0) (z.1.2, z.2)

private theorem spectatorRestActiveMomentum_volume (ϑ : Cutoff) (n : ℕ) :
    QuasiMeasurePreserving (fun z : SpectatorRest 0 n => (z.1.1, spectatorRestActiveMomentum ϑ n z))
      (spectatorRestVolume 0 n) ((volume : Measure (Shell n)).prod volume) := by
  have hvol : occupationPacketMeasure 0 ≪ (volume : Measure (Shell 2)) :=
    withDensity_absolutelyContinuous _ _
  exact (QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id (volume : Measure (Shell n)))
    ((quasiMeasurePreserving_occupationLogMassShell ϑ 0).mono_right hvol)).comp
      (restAssoc_preserving 0 n).quasiMeasurePreserving

private theorem freeTotal_append_active_spectators (c : Constants) {n : ℕ} (p : Shell 2)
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

/-- The actual free action on the masked physical input splits into the
common Cartesian spectator phase and the active radial phase at time
`t / hbar`. All measures and masks are the ones in the star entry. -/
theorem delayMaskedSpectatorRestWave_free (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (v : x.H.E) (a : Spins n) (i : Spins 2) (t : ℝ) :
    ∀ᵐ z ∂spectatorRestVolume 0 n,
      delayMaskedSpectatorRestWave ϑ W n (x.F.free t v) a z i =
      forward c.hbar t (freeTotal c.hbar z.1.1).1 *
        productRadialPhaseFactor ϑ (fun b : Shell n × RestBase 0 => b.2.1) (t / c.hbar) z *
        delayMaskedSpectatorRestWave ϑ W n v a z i := by
  let f (z : SpectatorRest 0 n) : Shell (2+n) :=
    Fin.append (c.hbar⁻¹ • spectatorRestActiveMomentum ϑ n z) z.1.1
  have hf : QuasiMeasurePreserving f (spectatorRestVolume 0 n) volume := by
    have hs := QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id (volume : Measure (Shell n)))
      (quasiMeasurePreserving_smul (volume : Measure (Shell 2)) (inv_ne_zero c.quantum.ne'))
    exact (append_swap_volume_preserving 2 n).quasiMeasurePreserving.comp
      (hs.comp (spectatorRestActiveMomentum_volume ϑ n))
  have hr : ∀ᵐ z : SpectatorRest 0 n ∂spectatorRestVolume 0 n,
      total z.1.2.2 = (1, 0) :=
    (restAssoc_preserving 0 n).quasiMeasurePreserving.ae
      (quasiMeasurePreserving_snd.ae (ae_occupationLogMassProduct_restTotal 0))
  filter_upwards [hf.ae (fock_energy_bounded_wave x.F (forwardBB c.hbar t) (2+n) v), hr]
    with z hz hrest
  let p := spectatorRestActiveMomentum ϑ n z
  have hp : total p = momentumAt ϑ z.1.2.1 z.2 :=
    total_shellAt_momentumAt ϑ z.1.2.2 hrest z.1.2.1 z.2
  change x.F.wave (2+n) (x.F.free t v) (f z) =
    forward c.hbar t (freeTotal c.hbar (f z)).1 • x.F.wave (2+n) v (f z) at hz
  rw [show freeTotal c.hbar (f z) = total p + freeTotal c.hbar z.1.1 from
    freeTotal_append_active_spectators c p z.1.1, hp, Prod.fst_add, forward_split_active] at hz
  have hcol := restWave_of_shell_smul ϑ z.1.2.1 z.1.2.2 z.2 i
    (u := restrictPair c W (2+n) (spectator x (x.F.free t v) z.1.1 a))
    (v := restrictPair c W (2+n) (spectator x v z.1.1 a))
    (forward c.hbar t (freeTotal c.hbar z.1.1).1 *
      productRadialPhaseFactor ϑ (fun b : Shell n × RestBase 0 => b.2.1) (t / c.hbar) z)
  refine hcol ?_
  change restrictPair c W (2+n) (spectator x (x.F.free t v) z.1.1 a) p =
    (forward c.hbar t (freeTotal c.hbar z.1.1).1 *
      productRadialPhaseFactor ϑ (fun b : Shell n × RestBase 0 => b.2.1) (t / c.hbar) z) •
       restrictPair c W (2+n) (spectator x v z.1.1 a) p
  by_cases hmask : Q₂ c W (2+n) p
  · funext j
    have hj := congrFun hz (Fin.append j a)
    simp only [restrictPair, hmask, ite_true, spectator, invariant, Pi.smul_apply, smul_eq_mul] at *
    change (jac c p : ℂ) * x.F.wave (2+n) (x.F.free t v) (f z) (Fin.append j a) = _
    rw [hj]
    change _ = (forward c.hbar t (freeTotal c.hbar z.1.1).1 *
      cis (-(t / c.hbar * (momentumAt ϑ z.1.2.1 z.2).1))) *
      ((jac c p : ℂ) * x.F.wave (2+n) v (f z) (Fin.append j a))
    ring
  · funext j
    simp only [restrictPair, hmask, ite_false, Pi.smul_apply, smul_zero]

/-- The star conjugates converge at the two signed physical time ends
on each exact masked joint-rest column. -/
theorem delayMaskedStar_rest_tendsto (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (v : x.H.E) (a : Spins n) (i : Spins 2) (out : Bool) :
    let f := (delayMaskedSpectatorRestWave_memLp ϑ W n v a i).toLp _
    let hP : Measurable (fun b : Shell n × RestBase 0 => b.2.1) := measurable_fst.comp measurable_snd
    Tendsto (fun t => productRadialConjugate ϑ hP (starRadialOperator ϑ) (t / c.hbar) f)
      (times out) (𝓝 ((if out then Complex.I else -Complex.I) • f)) := by
  have ht : Tendsto (fun t : ℝ => t / c.hbar) (times out) (times out) := by
    cases out
    · exact (tendsto_id : Tendsto (fun t : ℝ => t) atBot atBot).atBot_div_const c.quantum
    · exact (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).atTop_div_const c.quantum
  exact (productStarRadialOperator_free_conjugates ϑ (measurable_fst.comp measurable_snd) out
    ((delayMaskedSpectatorRestWave_memLp ϑ W n v a i).toLp _)).comp ht

private def maskedStarRestLp (ϑ : Cutoff) (W : Windows) (n : ℕ) (v : x.H.E)
    (a : Spins n) (i : Spins 2) : Lp ℂ 2 (spectatorRestVolume 0 n) :=
  (delayMaskedSpectatorRestWave_memLp ϑ W n v a i).toLp _

private def spectatorFreeFactor (c : Constants) (n : ℕ) (t : ℝ)
    (b : Shell n × RestBase 0) : ℂ :=
  forward c.hbar t (freeTotal c.hbar b.1).1

private theorem spectatorFreeFactor_measurable (c : Constants) (n : ℕ) (t : ℝ) :
    Measurable (spectatorFreeFactor c n t) :=
  (forwardBB c.hbar t).1.comp ((measurable_fst.comp
    ((Boson.ShellObservable.charge c.hbar).measurable n)).comp measurable_fst)

private theorem spectatorFreeFactor_cancel (c : Constants) (n : ℕ) (t : ℝ)
    (b : Shell n × RestBase 0) :
    spectatorFreeFactor c n (-t) b * spectatorFreeFactor c n t b = 1 := by
  unfold spectatorFreeFactor
  simp only [forwardWave]
  have h : wave (-(-t) / c.hbar) * wave (-t / c.hbar) = (1 : ℝ → ℂ) := by
    rw [← waveAdd]
    have htime : -(-t) / c.hbar + -t / c.hbar = 0 := by ring
    rw [htime, waveZero]
  exact congrFun h (freeTotal c.hbar b.1).1

private theorem maskedStarRestLp_free (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (v : x.H.E) (a : Spins n) (i : Spins 2) (t : ℝ) :
    maskedStarRestLp ϑ W n (x.F.free t v) a i =ᵐ[spectatorRestVolume 0 n]
    fun z => spectatorFreeFactor c n t z.1 *
      productRadialPhase ϑ (measurable_fst.comp measurable_snd :
        Measurable (fun b : Shell n × RestBase 0 => b.2.1)) (t / c.hbar)
          (maskedStarRestLp ϑ W n v a i) z := by
  let h := (measurable_fst.comp measurable_snd :
    Measurable (fun b : Shell n × RestBase 0 => b.2.1))
  filter_upwards [(delayMaskedSpectatorRestWave_memLp ϑ W n (x.F.free t v) a i).coeFn_toLp,
    (delayMaskedSpectatorRestWave_memLp ϑ W n v a i).coeFn_toLp,
    productRadialPhase_ae ϑ h (t / c.hbar) (maskedStarRestLp ϑ W n v a i),
    delayMaskedSpectatorRestWave_free ϑ W n v a i t] with z h₁ h₂ h₃ h₄
  change maskedStarRestLp ϑ W n (x.F.free t v) a i z =
    spectatorFreeFactor c n t z.1 *
      productRadialPhase ϑ h (t / c.hbar) (maskedStarRestLp ϑ W n v a i) z
  rw [h₃]
  change maskedStarRestLp ϑ W n v a i z = _ at h₂
  exact h₁.trans (h₄.trans ((mul_assoc _ _ _).trans
    (congrArg (fun y => spectatorFreeFactor c n t z.1 *
      (productRadialPhaseFactor ϑ (fun b : Shell n × RestBase 0 => b.2.1) (t / c.hbar) z * y))
        h₂.symm)))

private theorem radialProductOperator_ae_baseFactor {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] (T : RadialScalarL2 →L[ℂ] RadialScalarL2)
    {b : X → ℂ} (hb : Measurable b) (f g : RadialProductL2 μ)
    (h : f =ᵐ[μ.prod (volume : Measure ℝ)] fun z => b z.1 * g z) :
    radialProductOperator μ T f =ᵐ[μ.prod (volume : Measure ℝ)]
      fun z => b z.1 * radialProductOperator μ T g z := by
  have hfg : ∀ᵐ z ∂μ, radialSection f z = b z • radialSection g z := by
    filter_upwards [ae_radialSection_coe (Lp.memLp f), ae_radialSection_coe (Lp.memLp g),
      Measure.ae_ae_eq_curry_of_prod h] with z hf hg he
    apply Lp.ext
    filter_upwards [hf, hg, he, Lp.coeFn_smul (b z) (radialSection g z)] with r h₁ h₂ h₃ h₄
    simpa only [h₁, h₂, h₄, Pi.smul_apply, smul_eq_mul, Function.curry] using h₃
  let F := radialProductOperator μ T f
  let G := radialProductOperator μ T g
  have hmeas : MeasurableSet {z : X × ℝ | F z = b z.1 * G z} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable F).measurable
      ((hb.comp measurable_fst).mul (Lp.stronglyMeasurable G).measurable)
  apply (ae_prod_iff_ae_ae hmeas).mpr
  filter_upwards [ae_radialProductOperator_section T f, ae_radialProductOperator_section T g,
    ae_radialSection_coe (Lp.memLp F), ae_radialSection_coe (Lp.memLp G), hfg]
    with z hn hm hf hg he
  have hs : radialSection F z = b z • radialSection G z := by
    rw [show radialSection F z = T (radialSection f z) from hn, he, map_smul,
      show radialSection G z = T (radialSection g z) from hm]
  filter_upwards [hf, hg, Lp.coeFn_smul (b z) (radialSection G z)] with r hf hg hh
  rw [← hf, hs, hh, Pi.smul_apply, hg, smul_eq_mul]

/-- The Cartesian spectator free phase cancels in the actual active-star
conjugation. The remaining product cut phase is precisely the pair-energy
phase used in the signed (L^2) limit. -/
theorem delayMaskedStar_rest_conjugate_ae (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (v : x.H.E) (a : Spins n) (i : Spins 2) (t : ℝ) :
    let h : Measurable (fun b : Shell n × RestBase 0 => b.2.1) := measurable_fst.comp measurable_snd
    let μ := (volume : Measure (Shell n)).prod (restBaseVolume 0)
    ∀ᵐ z ∂spectatorRestVolume 0 n,
      productRadialConjugate ϑ h (starRadialOperator ϑ) (t / c.hbar)
        (maskedStarRestLp ϑ W n v a i) z =
      forward c.hbar (-t) ((momentumAt ϑ z.1.2.1 z.2).1 + (freeTotal c.hbar z.1.1).1) *
        radialProductOperator μ (starRadialOperator ϑ) (maskedStarRestLp ϑ W n (x.F.free t v) a i) z := by
  let h := (measurable_fst.comp measurable_snd :
    Measurable (fun b : Shell n × RestBase 0 => b.2.1))
  let μ := (volume : Measure (Shell n)).prod (restBaseVolume 0)
  let T := starRadialOperator ϑ
  let f := maskedStarRestLp ϑ W n v a i
  let F := radialProductOperator μ T (maskedStarRestLp ϑ W n (x.F.free t v) a i)
  let G := radialProductOperator μ T (productRadialPhase ϑ h (t / c.hbar) f)
  have hFG : F =ᵐ[spectatorRestVolume 0 n] fun z => spectatorFreeFactor c n t z.1 * G z :=
    radialProductOperator_ae_baseFactor T (spectatorFreeFactor_measurable c n t) _ _
      (maskedStarRestLp_free ϑ W n v a i t)
  filter_upwards [productRadialPhase_ae ϑ h (-(t / c.hbar)) G, hFG] with z hz hs
  change productRadialPhase ϑ h (-(t / c.hbar)) G z = _
  rw [hz, hs, forward_split_active]
  have hact : cis (-((-t) / c.hbar * (momentumAt ϑ z.1.2.1 z.2).1)) =
      productRadialPhaseFactor ϑ (fun b : Shell n × RestBase 0 => b.2.1) (-(t / c.hbar)) z := by
    simp only [productRadialPhaseFactor, neg_div]
  rw [hact]
  change _ = (spectatorFreeFactor c n (-t) z.1 * _) * (spectatorFreeFactor c n t z.1 * G z)
  rw [mul_mul_mul_comm, spectatorFreeFactor_cancel, one_mul]
  rfl

end QG.Scalar.Scattering
