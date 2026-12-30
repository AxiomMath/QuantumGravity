import QG.Scalar.Geometry.Normalization.LabelHessian
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs

/-! The finite-plane vacuum normalization and the relative entrance energy
in the physical fitted charge. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Geometry QG.Scalar.Geometry.Dirichlet

open private energyData_add energyData_amplitude from QG.Scalar.Geometry.Normalization.LabelHessian

private def labelEnergyAmplitude (c : Constants) : Label →ₗ[ℝ] RealFrameAmbient where
  toFun a := ampLp (energyData c a)
  map_add' a b := by
    rw [energyData_add,ampLp_add (energyData_amplitude c a) (energyData_amplitude c b)]
  map_smul' t a := by
    rw [RingHom.id_apply,QG.Scalar.Geometry.energyData_smul]
    exact ampLp_smul (t : ℂ) (energyData_amplitude c a)

private theorem labelEnergyAmplitude_norm (c : Constants) (a : Label) :
    ‖labelEnergyAmplitude c a‖ ^ 2 = freeEnergy a := by
  rw [freeEnergy_eq_normAmp_sq c]
  exact congrArg (· ^ 2) (ampLp_norm (energyData_amplitude c a))

private theorem labelEnergyAmplitude_injective (c : Constants) :
    Function.Injective (labelEnergyAmplitude c) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro a ha
  apply (freeEnergy_eq_zero_iff a).mp
  rw [← labelEnergyAmplitude_norm c a,LinearMap.mem_ker.mp ha,norm_zero,zero_pow (by decide)]

/-- The unit quadratic-energy directions of the given finite Schwartz plane
are compact in the original label topology. -/
theorem isCompact_freeEnergyUnitPlane (c : Constants) {n : ℕ} (z : Fin n → Label) :
    IsCompact {a | a ∈ Submodule.span ℝ (range z) ∧ freeEnergy a = 1} := by
  let P := Submodule.span ℝ (range z)
  let A := (labelEnergyAmplitude c).comp P.subtype
  have hA : Function.Injective A :=
    (labelEnergyAmplitude_injective c).comp Subtype.val_injective
  let U := LinearEquiv.ofInjective A hA
  have : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite _ (finite_range z)
  let J : LinearMap.range A →ₗ[ℝ] Label := P.subtype.comp U.symm.toLinearMap
  have hJ := J.continuous_of_finiteDimensional
  have hGraph (a : LinearMap.range A) : labelEnergyAmplitude c (J a) = a.val := by
    exact congrArg Subtype.val (U.apply_symm_apply a)
  have hS : J '' Metric.sphere (0 : LinearMap.range A) 1 =
      {a | a ∈ P ∧ freeEnergy a = 1} := by
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      refine ⟨(U.symm b).property,?_⟩
      rw [← labelEnergyAmplitude_norm c, hGraph]
      have hb' : ‖b‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hb
      change ‖b‖ ^ 2 = 1
      rw [hb',one_pow]
    · rintro ⟨ha,he⟩
      let b := U ⟨a,ha⟩
      have hJa : J b = a := congrArg Subtype.val (U.symm_apply_apply ⟨a,ha⟩)
      refine ⟨b,?_ ,hJa⟩
      rw [Metric.mem_sphere,dist_zero_right]
      have hsq : ‖b‖ ^ 2 = 1 := by
        change ‖b.val‖ ^ 2 = 1
        rw [← hGraph, hJa,labelEnergyAmplitude_norm,he]
      nlinarith [norm_nonneg b]
  rw [← hS]
  exact (isCompact_sphere _ _).image hJ

/-- The ADM energy has a uniform cubic error on the normalized directions
of any one finite Schwartz plane, including arbitrarily small strength. -/
theorem finitePlane_chart_energy_cubic (c : Constants) {n : ℕ} (z : Fin n → Label) :
    ∃ r > 0, ∃ C > 0, ∀ a ∈ Submodule.span ℝ (range z), freeEnergy a = 1 →
      ∀ b : ℝ, |b| < r →
        |(einsteinChart c).energy (b • a) - b ^ 2| ≤ C * |b| ^ 3 := by
  obtain ⟨K,hK,hnear⟩ := relative_energy_near c
  obtain ⟨R,hR,hnear⟩ := Metric.eventually_nhds_iff.mp hnear
  let P := {a | a ∈ Submodule.span ℝ (range z) ∧ freeEnergy a = 1}
  have hP : IsCompact P := isCompact_freeEnergyUnitPlane c z
  obtain ⟨B,hB⟩ := hP.exists_bound_of_continuousOn (includeLabel 5).continuous.continuousOn
  let D := max 1 B
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨R / D,div_pos hR hD,K * D,mul_pos hK hD,?_⟩
  intro a ha hQa b hb
  have ha' := (hB a ⟨ha,hQa⟩).trans (le_max_right 1 B)
  have hZ : ‖includeLabel 5 (b • a)‖ ≤ |b| * D := by
    rw [map_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ha' (abs_nonneg _)
  have hclose : dist (includeLabel 5 (b • a)) 0 < R := by
    rw [dist_zero_right]
    exact hZ.trans_lt ((lt_div_iff₀ hD).mp hb)
  have h := hnear hclose (b • a) rfl
  rw [freeEnergy_smul,hQa,mul_one] at h
  change |adm c ((einsteinChart c).solve (b • a)) - b ^ 2| ≤ _
  rw [(einstein_bounds c).solution]
  calc
    _ ≤ K * ‖includeLabel 5 (b • a)‖ * b ^ 2 := h
    _ ≤ K * (|b| * D) * b ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ hK.le) (sq_nonneg _)
    _ = K * D * |b| ^ 3 := by rw [show |b| ^ 3 = |b| ^ 2 * |b| by ring, sq_abs]; ring

/-- At positive classical energy, the RMS bound on the fitted charge is
already a bound on the relative mean. It also gives the required root domain. -/
theorem entry_relative_of_rms {c : Constants} {x : Realized c} {v : x.H.E}
    (hv : ‖v‖ = 1) {L E ε : ℝ} (hL : 0 < L) (hE : 0 < E)
    (h : rms x.D.energy v (L * E) (L * (ε * E))) :
    v ∈ x.D.energy.root.domain ∧ |rawMean x.D.energy v / (L * E) - 1| < ε := by
  obtain ⟨y,hy,herr⟩ := h
  let A := x.D.energy
  have hdom := QG.Spectral.operatorToRoot (sharpReturn_trueEnergy_nonnegative x) hy.choose
  have hpair : (⟪v,y - (L * E) • v⟫_ℂ).re = rawMean A v - L * E := by
    rw [inner_sub_right,← Complex.coe_smul,inner_smul_right,Complex.sub_re,
      QG.Spectral.operatorPair hy,inner_self_eq_norm_sq_to_K,hv]
    simp [rawMean,ScalarModel.firstMoment,A]
  have habs : |rawMean A v - L * E| < L * (ε * E) := by
    rw [← hpair]
    exact ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans_lt
      (by simpa only [hv,one_mul] using herr)
  refine ⟨hdom,?_⟩
  rw [show rawMean A v / (L * E) - 1 = (rawMean A v - L * E) / (L * E) by
    field_simp [(mul_pos hL hE).ne'] ,abs_div,abs_of_pos (mul_pos hL hE),
    div_lt_iff₀ (mul_pos hL hE)]
  exact habs.trans_le (le_of_eq (by ring))

private theorem entry_free_energy_law {H : Hilbert} {h : ℝ} (F : Fock H h) (v : H.E) :
    F.energy.law v = (F.charge.law v).map Prod.fst := by
  have h := transportMarginal (A := F.charge) (D := F.energy)
    (U := LinearIsometryEquiv.refl ℂ H.E) measurable_fst
    (fun s hs u => congrArg (fun T : Op H => T u) (F.totalEnergy s hs).symm)
  exact transportLaw h v

/-- In the actual fitted spectral coordinates the comoving charge has the
original physical law dilated by `L`. This applies to every input vector. -/
theorem entry_comoving_energy_law {c : Constants} (x : Realized c)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {L : ℝ} (hL : 0 < L) (v : x.H.E) :
    x.F.energy.law ((x.F.scaling L).symm (x.energyMap v)) =
      (x.D.energy.law v).map (fun e : ℝ => L * e) := by
  let u := x.energyMap v
  have hEq := transportLaw (sharpReturn_energy_transport x) v
  have hMap : x.F.energy.law ((x.F.scaling L).symm u) =
      (x.F.energy.law u).map (fun e : ℝ => L * e) := by
    rw [hF,entry_free_energy_law,entry_free_energy_law]
    change ((S.fock c.hbar).charge.law ((S.scaling L).symm u)).map Prod.fst = _
    rw [← scaled_charge_law c S hL,Measure.map_map measurable_fst (by fun_prop),
      Measure.map_map (by fun_prop) measurable_fst]
    rfl
  exact hMap.trans (congrArg (Measure.map (fun e : ℝ => L * e)) hEq)

/-- The physical energy root domain and relative mean can both be checked
in the actual comoving spectral chart. -/
theorem entry_relative_of_comoving_root {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {L : ℝ} (hL : 0 < L)
    {v q : x.H.E} {E ε : ℝ} (hE : 0 < E)
    (hq : Graph x.F.energy.root ((x.F.scaling L).symm (x.energyMap v)) q)
    (h : |‖q‖ ^ 2 / (L ^ 2 * E) - 1| < ε) :
    v ∈ x.D.energy.root.domain ∧ |rawMean x.D.energy v / (L * E) - 1| < ε := by
  let u := (x.F.scaling L).symm (x.energyMap v)
  have hLaw := entry_comoving_energy_law x S hF hL v
  have hmeas : Measurable (fun e : ℝ => L * e) := by fun_prop
  have hpF := (freeOrbit x.F c.quantum).positive
  have hpD := sharpReturn_trueEnergy_nonnegative x
  have hInt := (rootDom hpF u).mp hq.choose
  change Integrable (fun e => e) (x.F.energy.law u) at hInt
  rw [hLaw] at hInt
  have hInt' := (integrable_map_measure (g := fun e : ℝ => e)
    continuous_id.aestronglyMeasurable hmeas.aemeasurable).mp hInt
  refine ⟨(rootDom hpD v).mpr ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hL.ne') _).mp hInt'),?_⟩
  have hNorm := rootMoment hpF hq
  change ‖q‖ ^ 2 = ∫ e, e ∂x.F.energy.law u at hNorm
  rw [hLaw] at hNorm
  have hMap : (∫ e : ℝ, e ∂(x.D.energy.law v).map (fun e => L * e)) =
      ∫ e : ℝ, L * e ∂x.D.energy.law v :=
    integral_map hmeas.aemeasurable (f := fun e : ℝ => e)
      continuous_id.aestronglyMeasurable
  rw [hMap] at hNorm
  rw [integral_const_mul] at hNorm
  have hr : ‖q‖ ^ 2 / (L ^ 2 * E) = rawMean x.D.energy v / (L * E) := by
    rw [hNorm]
    unfold rawMean ScalarModel.firstMoment id
    field_simp [hL.ne',hE.ne']
  rwa [hr] at h

end QG.Scalar.Fields
