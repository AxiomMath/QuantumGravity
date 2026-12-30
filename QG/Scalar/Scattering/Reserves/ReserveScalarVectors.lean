import QG.Scalar.Scattering.Reserves.ReserveRadialCoefficient
import QG.Scalar.Scattering.Radial.OccupationRadialReturnNorm
import QG.Scalar.Scattering.Radial.FockSectorStrong
import QG.Scalar.Fields.Occupation.FockSector

/-! Concrete screened and symmetric vectors in the four-leg reserve.
The transverse spatial indicator gives exact support on the lab momentum. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}

private def reserveScalarSpin (r : ℕ) : Spins r := fun _ => sc

private def reserveScalarColumn {r : ℕ} (a : ℂ) (i : Spins r) : ℂ :=
  if i = reserveScalarSpin r then a else 0

private theorem reserveScalarColumn_screen {r : ℕ} (q : Shell r) (a : ℂ) :
    SpinScreened q (reserveScalarColumn a) := by
  intro l i
  have hz (b d : Fin 3) : reserveScalarColumn a (Function.update i l (tt b d)) = 0 := by
    apply ite_eq_right
    intro h
    have h' := congrFun h l
    simp only [Function.update_self, reserveScalarSpin] at h'
    cases h'
  simp [Screen, hz]

private theorem reserveScalarColumn_transport {r : ℕ} (B : Four → Four) (q : Shell r) (a : ℂ) :
    transport B q (reserveScalarColumn a) = reserveScalarColumn a := by
  funext i
  unfold transport
  rw [Finset.sum_eq_single (reserveScalarSpin r)]
  · by_cases hi : i = reserveScalarSpin r
    · subst i
      simp [reserveScalarColumn, reserveScalarSpin, sc, componentTransport]
    · have h : ∃ l, i l ≠ sc := by
        by_contra! h
        exact hi (funext h)
      obtain ⟨l, hl⟩ := h
      have hzero : componentTransport B (q l) (reserveScalarSpin r l) (i l) = 0 := by
        change componentTransport B (q l) sc (i l) = 0
        rcases h : i l with b | ⟨⟩
        · simp [sc, componentTransport]
        · exact False.elim (hl h)
      have hp : (∏ l', componentTransport B (q l') (reserveScalarSpin r l') (i l')) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l) hzero
      simp [hp, reserveScalarColumn, hi]
  · intro i' _ hi'
    simp [reserveScalarColumn, hi']
  · simp

private theorem reserveScalarColumn_perm {r : ℕ} (σ : Equiv.Perm (Fin r))
    (a : ℂ) (i : Spins r) : reserveScalarColumn a (i ∘ σ) = reserveScalarColumn a i := by
  have he : i ∘ σ = reserveScalarSpin r ↔ i = reserveScalarSpin r := by
    constructor
    · intro h
      funext l
      have h' := congrFun h (σ.symm l)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, reserveScalarSpin] using h'
    · rintro rfl
      rfl
  simp only [reserveScalarColumn, he]

private def reserveScalarData (p : Profile c M ϑ j) (A : Set Space3)
    (z : OccupationLogMassSpace n) : Spins (2+n) → ℂ :=
  reserveScalarColumn (if z.1.1 ∈ A then (p.value z.1.1 z.2 : ℂ) else 0)

private theorem reserveScalarData_measurable (p : Profile c M ϑ j) {A : Set Space3}
    (hA : MeasurableSet A) (i : Spins (2+n)) :
    Measurable (fun z : OccupationLogMassSpace n => reserveScalarData p A z i) := by
  by_cases hi : i = reserveScalarSpin (2+n)
  · simp only [reserveScalarData, reserveScalarColumn, ite_eq_left hi]
    exact (Complex.continuous_ofReal.measurable.comp
      (p.measurable.comp (measurable_fst.fst.prodMk measurable_snd))).ite
      (measurable_fst.fst hA) measurable_const
  · simpa only [reserveScalarData, reserveScalarColumn, ite_eq_right hi] using
      (measurable_const : Measurable (fun _ : OccupationLogMassSpace n => (0 : ℂ)))

private def reserveScalarWave (p : Profile c M ϑ j) (A : Set Space3) : Sector (2+n) :=
  cartesian c (occupationRadialReturn ϑ (reserveScalarData p A))

private theorem reserveScalarWave_sq (p : Profile c M ϑ j) {A : Set Space3}
    (hA : MeasurableSet A) (he : A ⊆ {P | eligible c M j P}) :
    (∫⁻ k, ENNReal.ofReal (∑ i, ‖reserveScalarWave (n := n) p A k i‖^2)) =
      (volume : Measure Space3) A * (occupationRestMeasure n) univ := by
  rw [reserveScalarWave, lintegral_occupationRadialReturn_cartesian_norm_sq c ϑ n
    (reserveScalarData_measurable p hA) (ae_of_all _ fun z => reserveScalarColumn_screen z.1.2 _)]
  let G (z : OccupationLogMassSpace n) :=
    ENNReal.ofReal (∑ i : Spins (2+n), ‖reserveScalarData p A z i‖ ^ 2)
  have hG : Measurable G := (Finset.measurable_sum _ fun i _ =>
    (reserveScalarData_measurable p hA i).norm.pow_const 2).ennreal_ofReal
  have h (z : Space3 × Shell (2+n)) :
      (∫⁻ y : ℝ, G (z,y)) = A.indicator 1 z.1 := by
    have hsingle (y : ℝ) : (∑ i : Spins (2+n), ‖reserveScalarData p A (z,y) i‖^2) =
        ‖(if z.1 ∈ A then (p.value z.1 y : ℂ) else 0)‖^2 := by
      rw [Finset.sum_eq_single (reserveScalarSpin (2+n))]
      · simp [reserveScalarData, reserveScalarColumn]
      · intro i _ hi
        simp [reserveScalarData, reserveScalarColumn, hi]
      · simp
    simp_rw [G, hsingle]
    by_cases hz : z.1 ∈ A
    · simp only [ite_eq_left hz, indicator_of_mem hz, Pi.one_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hJ := ((p.normalized z.1 (he hz)).1.integrable_norm_pow (by decide))
      have hm : Integrable (fun y => p.value z.1 y ^ 2) volume := by
        simpa only [Real.norm_eq_abs, sq_abs] using hJ
      rw [← ofReal_integral_eq_lintegral_ofReal hm (ae_of_all _ fun y => sq_nonneg _),
        (p.normalized z.1 (he hz)).2, ENNReal.ofReal_one]
    · simp [hz]
  unfold occupationLogMassProduct
  rw [lintegral_prod _ hG.aemeasurable]
  simp_rw [h]
  have hm : Measurable (fun z : Space3 × Shell (2+n) => (A.indicator (1 : Space3 → ℝ≥0∞)) z.1) :=
    (measurable_one.indicator hA).comp measurable_fst
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [lintegral_const]
  rw [lintegral_mul_const _ (measurable_one.indicator hA), lintegral_indicator_one hA]

private theorem reserveScalarWave_valid (p : Profile c M ϑ j) {A : Set Space3}
    (hA : MeasurableSet A) (he : A ⊆ {P | eligible c M j P}) (hfin : volume A < ⊤) :
    SymmetricSector (reserveScalarWave (n := n) p A) := by
  have hMeas (i : Spins (2+n)) :=
    measurable_cartesian_component c (measurable_occupationRadialReturn ϑ
      (reserveScalarData_measurable p hA) i)
  refine ⟨fun i => ?_, fun σ => Eventually.of_forall fun k i => ?_,
    Eventually.of_forall fun k i l => ?_⟩
  · apply (memLp_two_iff_integrable_sq_norm (hMeas i).aestronglyMeasurable).mpr
    refine ⟨((hMeas i).norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp only [Real.enorm_eq_ofReal (sq_nonneg _)]
    calc
      _ ≤ ∫⁻ k, ENNReal.ofReal (∑ i, ‖reserveScalarWave (n := n) p A k i‖^2) :=
        lintegral_mono fun k => ENNReal.ofReal_le_ofReal
          (Finset.single_le_sum (f := fun i => ‖reserveScalarWave (n := n) p A k i‖^2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ i))
      _ < ⊤ := (reserveScalarWave_sq (n := n) p hA he).trans_lt
        (ENNReal.mul_lt_top hfin (measure_lt_top _ _))
  · have ha : c.hbar • (k ∘ σ) = (c.hbar • k) ∘ σ := rfl
    have hj : jac c ((c.hbar • k) ∘ σ) = jac c (c.hbar • k) := by
      unfold jac
      exact Equiv.prod_comp σ (fun l : Fin (2+n) =>
        Real.sqrt ((2 * Real.pi)^3 * 2 * ‖(c.hbar • k) l‖ / c.hbar^3))
    simp only [reserveScalarWave, cartesian, occupationRadialReturn, radialReconstruct,
      reserveScalarData, reserveScalarColumn_transport, occupationLogMassCoordinates, ha, hj,
      total_perm, reserveScalarColumn_perm]
    rfl
  · have hz (b d : Fin 3) : reserveScalarWave (n := n) p A k (Function.update i l (tt b d)) = 0 := by
      have hne : Function.update i l (tt b d) ≠ reserveScalarSpin (2+n) := by
        intro h
        have h' := congrFun h l
        simp only [Function.update_self, reserveScalarSpin] at h'
        cases h'
      simp [reserveScalarWave, cartesian, occupationRadialReturn, radialReconstruct,
        reserveScalarData, reserveScalarColumn_transport, reserveScalarColumn, hne]
    simp [Screen, hz]

/-- Each finite-volume spatial set in an eligible fibre gives an actual
single-occupation Fock vector in the profile range. -/
theorem exists_reserveScalarVector (x : Realized c) (p : Profile c M ϑ j) {A : Set Space3}
    (hA : MeasurableSet A) (he : A ⊆ {P | eligible c M j P}) (hfin : volume A < ⊤) :
    ∃ v : x.H.E,
      tensorRange x p (fun _ => unitShapes (2+n)) v ∧
      x.F.wave (2+n) v =ᵐ[volume] reserveScalarWave (n := n) p A ∧
      ‖v‖^2 = ((volume : Measure Space3) A * occupationRestMeasure n univ).toReal := by
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hW := reserveScalarWave_valid (n := n) p hA he hfin
  obtain ⟨v, hv, hvo⟩ := Fields.single_sector S hW
  refine ⟨v, ⟨hvo, ?_⟩, hv, ?_⟩
  · let s (P : Space3) (q : Shell (2+n)) : Spins (2+n) → ℂ :=
      reserveScalarColumn (if P ∈ A ∧ q ∈ unitShapes (2+n) then 1 else 0)
    refine ⟨s, fun P q hq => ?_, hv.trans ?_⟩
    · funext i
      simp [s, hq, reserveScalarColumn]
    · have ha := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+n)))
          c.quantum.ne').ae (ae_shell_massShell c (by omega : 2 ≤ 2+n))
      filter_upwards [ha] with k hk
      have hu : restShape (c.hbar • k) ∈ unitShapes (2+n) :=
        ⟨restShape_leg_ne_zero hk, total_restShape (c.hbar • k) (future_total_of_massShell hk)⟩
      funext i
      simp only [reserveScalarWave, cartesian, occupationRadialReturn, radialReconstruct,
        transportedProfile, ite_eq_left hk, reserveScalarData, occupationLogMassCoordinates,
        reserveScalarColumn_transport, s, hu, and_true]
      by_cases hP : (total (c.hbar • k)).2 ∈ A <;> by_cases hi : i = reserveScalarSpin (2+n) <;>
        simp [reserveScalarColumn, hP, hi]
  · have h := reserveScalarWave_sq (n := n) p hA he
    rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_finsetSum _ (fun i _ => (hW.1 i).integrable_norm_pow (by decide)))
        (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), Fields.sector_only_pairing S hvo v,
      Boson.sectorInner_congr hv hv]
    change (sectorInner (reserveScalarWave (n := n) p A) (reserveScalarWave p A)).re = _
    rw [sectorInner_diag_re, ← h, ENNReal.toReal_ofReal]
    exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end QG.Scalar.Scattering
