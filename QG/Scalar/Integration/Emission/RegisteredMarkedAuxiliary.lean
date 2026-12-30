import QG.Scalar.Integration.Emission.RegisteredMarkedProjection
import QG.Scalar.Integration.Emission.RegisteredInsertedLarge
import QG.Scalar.Integration.Emission.RegisteredPolygonSlots
import QG.Scalar.Integration.Placement.RegisteredReserveSpan

/-! Orthogonality of the marked polygons to the auxiliary reserve generators. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Boson Witness
open Canonical.BodyPlacement (Supported)
open Canonical.CellRegion (shellSetProjection shellSetProjection_projection shellSetProjection_wave)
open RegisteredPrincipalVacancies (ReserveWave auxiliaryProjection vacancy_hardFraction)
open Scattering (wave_extensionality)

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

private def smallLegs (c : Constants) (b : ℝ) (n : ℕ) : Set (Shell n) :=
  {k | ∀ i, frequency c (k i) ≤ Real.sqrt (Body.energy c k / b)}

private theorem smallLegs_measurable (c : Constants) (b : ℝ) (n : ℕ) :
    MeasurableSet (smallLegs c b n) := by
  have hFrequency (i : Fin n) : Measurable (fun k : Shell n => frequency c (k i)) := by
    unfold frequency
    fun_prop
  have hEnergy : Measurable (fun k : Shell n => Body.energy c k) :=
    Finset.measurable_sum _ (fun i _ => hFrequency i)
  rw [smallLegs, ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (hFrequency i) (Real.continuous_sqrt.measurable.comp (hEnergy.div_const b))

private theorem smallLegs_perm (c : Constants) (b : ℝ) (n : ℕ)
    (π : Equiv.Perm (Fin n)) (k : Shell n) :
    k ∘ π ∈ smallLegs c b n ↔ k ∈ smallLegs c b n := by
  have hEnergy : Body.energy c (k ∘ π) = Body.energy c k :=
    Equiv.sum_comp π fun i => frequency c (k i)
  simp only [smallLegs, mem_ofPred_eq, hEnergy, Function.comp_apply]
  constructor
  · intro h i
    obtain ⟨l, rfl⟩ := π.surjective i
    exact h l
  · exact fun h i => h (π i)

variable {c : Constants} {x : Realized c} {b M t : ℝ}

private def smallLegProjection (x : Realized c) (b : ℝ) : Op x.H :=
  shellSetProjection x (smallLegs c b) (smallLegs_measurable c b) (smallLegs_perm c b)

private theorem smallLegProjection_fixed (hb : 0 < b) {v : x.H.E}
    (hTag : Supported x v (fun _ k _ => ∃ m ≥ M,
      b*m ≤ (∑ i, if t ≤ frequency c (k i) then frequency c (k i) else 0) ∧
      Body.energy c k ≤ m^(9/8 : ℝ) ∧ ∀ i, frequency c (k i) ≤ m^(1/2 : ℝ))) :
    smallLegProjection x b v = v := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [shellSetProjection_wave x (smallLegs c b) (smallLegs_measurable c b)
    (smallLegs_perm c b) n v, hTag n] with k hProj hSupport
  change x.F.wave n (smallLegProjection x b v) k = _ at hProj
  rw [hProj]
  split_ifs with he
  · rfl
  · funext σ
    symm
    apply not_ne_iff.mp
    intro hn
    obtain ⟨m, _, hlo, _, hlegs⟩ := hSupport σ hn
    have hSum : b * m ≤ Body.energy c k := hlo.trans (Finset.sum_le_sum fun i _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have hm : m ≤ Body.energy c k / b := (le_div_iff₀ hb).mpr (by rwa [mul_comm])
    exact he fun i => (by simpa only [Real.sqrt_eq_rpow] using hlegs i :
      frequency c (k i) ≤ Real.sqrt m).trans (Real.sqrt_le_sqrt hm)

private theorem sqrt_div_lt_large {E : ℝ} (hb : 0 < b) (hE : 0 < E)
    (hg : 1 / b < E ^ (1/10 : ℝ)) :
    Real.sqrt (E / b) < E ^ (11/20 : ℝ) := by
  apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (Real.rpow_nonneg hE.le _)).mp
  rw [Real.sq_sqrt (div_nonneg hE.le hb.le),
    ← Real.rpow_natCast, ← Real.rpow_mul hE.le,
    show (11/20 : ℝ) * ((2 : ℕ) : ℝ) = 1/10 + 1 by norm_num,
    Real.rpow_add_one hE.ne', show E / b = (1 / b) * E by ring]
  exact mul_lt_mul_of_pos_right hg hE

/-- One late marked floor separates every depth from the entire closed
auxiliary span, uniformly in its entry scales and tag threshold. -/
theorem eventually_markedAuxiliary (C₀ : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {IZ : Iso x.H x.H}
      (D : RawCopies x IZ C₀ N) {M t : ℝ} (aux : Set x.H.E),
      (∀ v ∈ aux, ReserveWave x M t b v) →
      ∀ d j u, u ∈ D.waves d j → auxiliaryProjection (H := x.H) aux u = 0 := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hPow := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)
  have hPrice := (hPow.comp hr).eventually_ge_atTop C₀
  have hGrowth := (hPow.comp (hr.atTop_div_const (by norm_num : (0 : ℝ) < 10))).eventually_gt_atTop (1 / b)
  obtain ⟨K, _, hBand⟩ := eventually_inserted_band QG.Scalar.Binding.radiusCalibration
  obtain ⟨first, ready⟩ := eventually_atTop.mp
    ((eventually_placed_zero QG.Scalar.Binding.radiusCalibration (by norm_num : (0 : ℝ) < 1/20)).and
      ((eventually_inserted_large QG.Scalar.Binding.radiusCalibration).and (hBand.and (hPrice.and hGrowth))))
  filter_upwards [eventually_ge_atTop first] with N hN
  intro c x IZ D M t aux hAux d j u hu
  obtain ⟨hj, s, μ, shape, A, initial, e, τ, C, F, f, hs, hmass, hentry, hC, hτ, hF, hPlaced⟩ :=
    D.tuples d j u hu
  obtain ⟨hHard, hLarge, hBand, hPrice, hGrowth⟩ := ready j (hN.trans hj)
  have hCost := hC.trans (max_le hPrice le_rfl)
  have hInner (v : x.H.E) (hv : v ∈ aux) : ⟪v, u⟫_ℂ = 0 := by
    rcases hAux v hv with ⟨_, hCopy⟩ | hTag
    · apply legProjection_apart (hHard hs hmass hCost hτ hF hPlaced)
      rcases hCopy with h | ⟨I, a, h⟩
      · exact h.1
      · exact vacancy_hardFraction _ h
    · have hSmall : smallLegProjection x b u = 0 := by
        apply placed_event_zero (smallLegProjection x b) (smallLegs c b)
          (fun n => shellSetProjection_wave x _ (smallLegs_measurable c b)
            (smallLegs_perm c b) n u) hPlaced.1
        intro odd
        filter_upwards [QG.Scalar.Binding.HardLarge.placed_wave_support hF hPlaced odd] with row hrow hdom n
        filter_upwards [hrow hdom n] with k hk σ t hn hSmall
        have hRest := (hk σ t hn).2
        have hEnergy := (hBand hs hmass hentry hdom hCost hτ hRest).1
        obtain ⟨i, hi⟩ := hLarge hs hmass hentry hdom hCost hτ hRest
        have hR : 0 < r j / 10 := by unfold r; positivity
        have hMargin := hGrowth.trans_le (Real.rpow_le_rpow hR.le hEnergy (by norm_num))
        exact (not_le_of_gt (sqrt_div_lt_large hb (hR.trans_le hEnergy) hMargin))
          (hi.trans (hSmall i))
      have hSelf : IsSelfAdjoint (smallLegProjection x b) :=
        (shellSetProjection_projection x (smallLegs c b) (smallLegs_measurable c b)
          (smallLegs_perm c b)).1
      rw [← smallLegProjection_fixed hb hTag, ← (smallLegProjection x b).adjoint_inner_right,
        hSelf.adjoint_eq, hSmall, inner_zero_right]
  rw [auxiliaryProjection, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_closure]
  have hSpan : Submodule.span ℂ aux ≤ (ℂ ∙ u)ᗮ :=
    Submodule.span_le.mpr fun v hv => Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hInner v hv)
  exact (Submodule.mem_orthogonal _ _).mpr fun v hv =>
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hSpan hv)

end QG.Scalar.Integration.RegisteredEmission
