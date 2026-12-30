import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVarianceDrift
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVarianceMesh
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalTransmittingVariance

/-! Same-cut quadrature and the positive variance transfer for Volume V. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalVarianceQuadrature

open QG.Scalar.Evaporation AutonomousScoreVariance
open AutonomousScoreLimit (Cut)
open MainMassReference MainMassFlight PhysicalThird PhysicalScoreCovariance
open PhysicalTransmittingVariance
open private physicalStep_tendsto_zero from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFlightUniform

variable {F : Barrier}

/-- The installed continuous mass field is the reciprocal physical
flight on the calendar interval actually used by this cut. -/
def InstalledMassFlow (W : Cut F) : Prop :=
  ∃ lo : ℝ, ∃ flight : RateBand (mainMassRate W.mesh F) lo (IdleLaw.mass W.setting W.initial / W.setting.2.1),
    (W.steps : ℝ) * physicalStep W.setting ≤ flight.duration ∧
    ∀ t ∈ Icc W.startDate (cutDate W W.steps), W.flow t = flight.position (t - W.startDate)

private theorem physical_flights_position_eq {f : ℝ → ℝ} {a b start : ℝ}
    (A : RateBand f a start) (B : RateBand f b start) {t : ℝ}
    (hA : t ∈ Icc (0 : ℝ) A.duration) (hB : t ∈ Icc (0 : ℝ) B.duration) :
    A.position t = B.position t := by
  have htime := (A.travelTime_position_of_mem hA).trans (B.travelTime_position_of_mem hB).symm
  have ha := A.position_mem t
  have hb := B.position_mem t
  rcases le_total a b with h | h
  · exact A.travelTime_strictAnti.injOn ha ⟨h.trans hb.1, hb.2⟩ htime
  · exact B.travelTime_strictAnti.injOn ⟨h.trans ha.1, ha.2⟩ hb htime

/-- Uniform same-cut variance quadrature error on the original compact
physical flight. The derivative discrepancy is measured in the installed
normalized mass and entropy coordinates, before backward propagation. -/
theorem physical_variance_quadrature_uniform (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K Y E margin Dcap w : ℝ)
    (hρ : 0 < ρ) (hr : ρ ≤ rmax) (ha : 0 < a) (haH : a ≤ H) (hx : 0 < x)
    (hK : 0 ≤ K) (hY : 0 ≤ Y) (hmargin : 0 ≤ margin) (hDcap : 0 ≤ Dcap) (hw : 0 < w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Cut F),
      1 ≤ length₂ W.setting → w ≤ W.mesh.high - W.mesh.low →
      2 * (2 * Real.pi / length₂ W.setting) ≤ w →
      FlightFit W modes ρ rmax a H x K Y E margin Dcap →
      InstalledMassFlow W →
      W.covariance = mainCovariance W.mesh F →
      (∀ t ∈ Icc W.startDate (cutDate W W.steps),
        W.drift (W.flow t) = physicalDrift W.mesh F (W.flow t)) →
      ∀ η : ℝ, 0 ≤ η →
      (∀ j < W.steps, ∀ i, |W.derivative j i -
        physicalDriftDerivative W.mesh F (W.reference j 0) i| ≤ η) →
      |(∑ j ∈ Finset.range W.steps, W.varianceStep j) - W.variance| ≤
        C * (physicalStep W.setting + η) := by
  obtain ⟨G, hG, hdrift⟩ := physicalDrift_uniform F modes ρ rmax a H x K hρ ha hx (ha.le.trans haH) hK
  obtain ⟨C, hC, hbound⟩ := mainCovariance_uniform_bound F modes ρ rmax a H x K hρ hr ha haH hx hK
  obtain ⟨L, hL, hlip⟩ := mainCovariance_uniform_lipschitz F modes ρ rmax a H x K
    hρ ha hx hK (ha.le.trans haH)
  let p := x * a
  let q := 2 * H
  let b := (w / (4 * Real.pi)) *
    (a * ((16 * p ^ 2 / (1 + 16 * q ^ 2)) / (Real.exp (8 * Real.pi * q) - 1)))
  have hb : 0 < b := by
    have hp : 0 < p := mul_pos hx ha
    have hq : 0 < q := mul_pos (by norm_num) (ha.trans_le haH)
    have hden : 0 < Real.exp (8 * Real.pi * q) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    unfold b
    positivity
  let P := (4 * rmax * G + 2 * G) / b + 1
  let T := Real.exp (Y * Dcap) * (4 * rmax + 1)
  let Krow := (T + P) * C * (Real.exp (Y * Dcap) * (Y * P))
  let Kcell := P ^ 2 * (L * G) + (P + P) * (P * G) * C
  have hrmax := hρ.trans_le hr
  refine ⟨Y * (Krow * (2 * G ^ 2 + 1) + Kcell), by unfold Krow Kcell T P; positivity, ?_⟩
  intro W hlength hwidth hstep fit hflow hcov hfield η hη hderivative
  let f := physicalDrift W.mesh F
  let Df := physicalDriftDerivative W.mesh F
  let dt := physicalStep W.setting
  let date := cutDate W
  let n := W.steps
  let I := Icc W.startDate (date n)
  have hM : 0 < W.setting.2.1 := fit.radius_eq ▸ W.radius_pos
  have hlength₀ : 0 < length₂ W.setting := zero_lt_one.trans_le hlength
  have hdt : 0 < dt := physicalStep_pos hM hlength₀
  have hcontact : 0 < W.contactLength := fit.length_eq.symm ▸ hlength₀
  have hdt_eq : W.contactLength / W.radius ^ 2 = dt := by
    rw [fit.length_eq, fit.radius_eq]
    rfl
  have hDate (j : ℕ) : date j - W.startDate = (j : ℝ) * dt := by
    change W.startDate + (j : ℝ) * (W.contactLength / W.radius ^ 2) - W.startDate = _
    rw [hdt_eq]
    ring
  obtain ⟨lo, flight, _, hlo, htime, hsample⟩ := fit.fitted
  obtain ⟨lo', installed, htime', hinstalled⟩ := hflow
  let X (t : ℝ) := flight.position (t - W.startDate)
  have hmem {t : ℝ} (ht : t ∈ I) : t - W.startDate ∈ Icc (0 : ℝ) ((n : ℝ) * dt) :=
    ⟨sub_nonneg.mpr ht.1, (sub_le_sub_right ht.2 _).trans_eq (hDate n)⟩
  have hiInt {t : ℝ} (ht : t ∈ Ioo W.startDate (date n)) :
      t - W.startDate ∈ Ioo (0 : ℝ) flight.duration :=
    ⟨sub_pos.mpr ht.1, ((sub_lt_sub_right ht.2 _).trans_eq (hDate n)).trans_le htime⟩
  have hflow' (t : ℝ) (ht : t ∈ I) : W.flow t = X t := by
    have hh := hmem ht
    exact (hinstalled t ht).trans (physical_flights_position_eq installed flight
      ⟨hh.1, hh.2.trans htime'⟩ ⟨hh.1, hh.2.trans htime⟩)
  have href (j : ℕ) (hj : j ≤ n) : W.reference j 0 = X (date j) := by
    rw [sampledMass_eq W flight fit.radius_eq (hsample j hj)]
    change flight.position ((j : ℝ) * dt) = flight.position (date j - W.startDate)
    rw [hDate]
  have hrange (t : ℝ) : X t ∈ Icc x 2 := by
    have hp' := flight.position_mem (t - W.startDate)
    exact ⟨fit.main_lower.trans ((le_add_of_nonneg_right hmargin).trans (hlo.trans hp'.1)),
      hp'.2.trans ((div_le_iff₀ hM).mpr fit.entry_upper)⟩
  have hX : Continuous X := flight.position_continuous.comp (continuous_id.sub continuous_const)
  have hDX (t : ℝ) (ht : t ∈ Ioo W.startDate (date n)) : HasDerivAt X (f (X t) 0) t := by
    have h := (flight.position_hasDerivAt (hiInt ht)).comp t ((hasDerivAt_id t).sub_const W.startDate)
    simpa only [Function.comp_def, id_eq, X, f, physicalDrift, ite_true, mul_one] using h
  obtain ⟨hdf, hdfLip⟩ := hdrift W.mesh hM hlength fit.rate_lower fit.rate_upper fit.low_lower
    fit.high_upper fit.mode_count fit.modes_subset
  have hfloor (t : ℝ) : b ≤ |f (X t) 0| := by
    have h := (mainMassRate_positive_lower W.mesh F hM hlength₀ ha hw hx (hrange t)
      fit.low_lower fit.high_upper hwidth hstep).2
    change b ≤ mainMassRate W.mesh F (X t) at h
    change b ≤ |-mainMassRate W.mesh F (X t)|
    rw [abs_neg, abs_of_nonneg (hb.le.trans h)]
    exact h
  have hcv (t : ℝ) (i k : Fin 2) : |W.covariance (X t) i k| ≤ C := by
    rw [hcov]
    exact hbound W.mesh hM hlength fit.rate_lower fit.rate_upper fit.low_lower fit.high_upper
      fit.mode_count fit.modes_subset (X t) (hrange t) i k
  have hcvLip (u v : ℝ) (i k : Fin 2) :
      |W.covariance (X u) i k - W.covariance (X v) i k| ≤ L * |X u - X v| := by
    rw [hcov]
    exact hlip W.mesh hM hlength fit.rate_lower fit.rate_upper fit.low_lower fit.high_upper
      fit.mode_count fit.modes_subset (X u) (hrange u) (X v) (hrange v) i k
  have hdk (t : ℝ) (i : Fin 2) :
      HasDerivAt (fun z => f z i) (Df (X t) i) (X t) ∧ |f (X t) i| ≤ G ∧ |Df (X t) i| ≤ G :=
    ⟨(hdf _ (hrange t) i).2.2, (hdf _ (hrange t) i).1, (hdf _ (hrange t) i).2.1⟩
  have hbnd := cut_variance_error_of_profile W X f Df hcontact fit.rate_upper hY hDcap hG hb hC hL hη
    (by simpa only [hdt_eq] using fit.horizon) fit.derivative_bound hflow'
    (fun t ht => by simpa only [hflow' t ht] using hfield t ht) href hX.continuousOn hDX
    ⟨hx.le.trans (hrange _).1, (hrange _).2⟩ (fun t _ => hdk t) (fun t _ => hfloor t)
    (fun u _ v _ => hdfLip _ (hrange u) _ (hrange v)) (fun t _ => hcv t) (fun u _ v _ => hcvLip u v)
    (fun j hj i => by simpa only [href j hj.le] using hderivative j hj i)
  dsimp only at hbnd
  rw [hdt_eq] at hbnd
  exact hbnd

private theorem eventually_resolved_band {ι : Type*} {l : Filter ι} (W : ι → Cut F)
    (hM : Tendsto (fun i => (W i).setting.2.1) l atTop) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ i in l, 1 ≤ length₂ (W i).setting ∧ 2 * (2 * Real.pi / length₂ (W i).setting) ≤ w := by
  have hlarge := (Real.tendsto_log_atTop.comp hM).eventually_ge_atTop (max 1 (4 * Real.pi / w))
  filter_upwards [hlarge] with i hi
  have hℓ : 1 ≤ Real.log (W i).setting.2.1 := (le_max_left _ _).trans hi
  have hgrow : Real.log (W i).setting.2.1 ≤ length₂ (W i).setting :=
    le_self_pow₀ hℓ (by decide)
  have hL := hℓ.trans hgrow
  refine ⟨hL, ?_⟩
  rw [← mul_div_assoc, show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring]
  apply (div_le_iff₀ (zero_lt_one.trans_le hL)).mpr
  exact ((div_le_iff₀ hw).mp ((le_max_right _ _).trans (hi.trans hgrow))).trans_eq (mul_comm _ _)

/-- The same-cut quadrature field of the asymptotic conclusion follows from physical mesh
decay and convergence of the installed derivative rows. Fixed positive bandwidth suffices
for all large designs. -/
theorem physical_variance_quadrature_tendsto (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K Y E margin Dcap w : ℝ)
    (hρ : 0 < ρ) (hr : ρ ≤ rmax) (ha : 0 < a) (haH : a ≤ H) (hx : 0 < x)
    (hK : 0 ≤ K) (hY : 0 ≤ Y) (hmargin : 0 ≤ margin) (hDcap : 0 ≤ Dcap) (hw : 0 < w)
    {ι : Type*} {l : Filter ι} (W : ι → Cut F)
    (hM : Tendsto (fun i => (W i).setting.2.1) l atTop)
    (η : ι → ℝ) (hη : Tendsto η l (𝓝 0))
    (hfit : ∀ᶠ i in l, FlightFit (W i) modes ρ rmax a H x K Y E margin Dcap)
    (hwidth : ∀ᶠ i in l, w ≤ (W i).mesh.high - (W i).mesh.low)
    (hflow : ∀ᶠ i in l, InstalledMassFlow (W i))
    (hcov : ∀ᶠ i in l, (W i).covariance = mainCovariance (W i).mesh F)
    (hfield : ∀ᶠ i in l, ∀ t ∈ Icc (W i).startDate (cutDate (W i) (W i).steps),
      (W i).drift ((W i).flow t) = physicalDrift (W i).mesh F ((W i).flow t))
    (hderivative : ∀ᶠ i in l, 0 ≤ η i ∧ ∀ j < (W i).steps, ∀ k,
      |(W i).derivative j k - physicalDriftDerivative (W i).mesh F ((W i).reference j 0) k| ≤ η i) :
    Tendsto (fun i => |(∑ j ∈ Finset.range (W i).steps, (W i).varianceStep j) -
      (W i).variance|) l (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := physical_variance_quadrature_uniform F modes ρ rmax a H x K Y E margin Dcap w
    hρ hr ha haH hx hK hY hmargin hDcap hw
  have hresolved := eventually_resolved_band W hM hw
  have hmass : Tendsto (fun i => physicalStep (W i).setting) l (𝓝 0) :=
    physicalStep_tendsto_zero.comp hM
  have hupper : Tendsto (fun i => C * (physicalStep (W i).setting + η i)) l (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hmass.add hη).const_mul C
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hupper
  filter_upwards [hresolved, hfit, hwidth, hflow, hcov, hfield, hderivative] with i hi hf hw' hflow' hc hf' hd
  exact hC (W i) hi.1 hw' hi.2 hf hflow' hc hf' (η i) hd.1 hd.2

/-- Positive terminal-slice variance and the quadrature limit give a
uniform positive lower bound on the continuous selected variance.
The fixed lower duration is needed for this conclusion. -/
theorem eventually_positive_cutVariance (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K Y E margin Dcap w T₀ : ℝ)
    (hρ : 0 < ρ) (hr : ρ ≤ rmax) (ha : 0 < a) (haH : a ≤ H) (hx : 0 < x)
    (hmargin : 0 ≤ margin) (hDcap : 0 ≤ Dcap) (hw : 0 < w) (hT₀ : 0 < T₀)
    {ι : Type*} {l : Filter ι} (W : ι → Cut F)
    (hM : Tendsto (fun i => (W i).setting.2.1) l atTop)
    (hfit : ∀ᶠ i in l, FlightFit (W i) modes ρ rmax a H x K Y E margin Dcap)
    (hwidth : ∀ᶠ i in l, w ≤ (W i).mesh.high - (W i).mesh.low)
    (hcov : ∀ᶠ i in l, (W i).covariance = mainCovariance (W i).mesh F)
    (hduration : ∀ᶠ i in l, T₀ ≤ ((W i).steps : ℝ) * physicalStep (W i).setting)
    (hquadrature : Tendsto (fun i =>
      |(∑ j ∈ Finset.range (W i).steps, (W i).varianceStep j) - (W i).variance|) l (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, c ≤ (W i).variance := by
  obtain ⟨T, c, hT, hT', hc, hbound⟩ := flight_varianceSum_uniform_positive F modes
    ρ rmax a H x K Y E margin Dcap w T₀ hρ hr ha haH hx hmargin hDcap hw hT₀
  have hresolved := eventually_resolved_band W hM hw
  have hstep : Tendsto (fun i => physicalStep (W i).setting) l (𝓝 0) :=
    physicalStep_tendsto_zero.comp hM
  have hfine := hstep.eventually (eventually_le_nhds (half_pos hT))
  have hslice : ∀ᶠ i in l, c ≤ ∑ j ∈ Finset.range (W i).steps, (W i).varianceStep j := by
    filter_upwards [hresolved, hfit, hwidth, hcov, hduration, hfine] with i hi hf hw' hc' hd hfin
    exact hbound (W i) (zero_lt_one.trans_le hi.1) hw' hi.2 hf hc' (hT'.trans hd) hfin
  exact ⟨c / 2, half_pos hc, eventually_cutVariance_lower_of_sum W hc hslice hquadrature⟩

end QG.Scalar.Microscopic.PhysicalVarianceQuadrature
