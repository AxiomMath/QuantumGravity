import QG.Scalar.Fields.Returns.Sharp.SharpEmissionEnclosure
import QG.Scalar.Fields.Probes.Moments.ResponseWeakPlacement

/-! Low-energy support of the factors before the regular and radial maps. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel ScalarModel.BH Boson Canonical.BindingRanges Scattering Recognition
open private emission_source_clock_zero from QG.Scalar.Fields.Returns.Sharp.SharpEmissionEnclosure
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x} {J : ℝ}
    {F : Barrier} {B : Canonical.BH.System w f J F}
    {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
    {T : Canonical.BH.IdleLaw.Table B} {D : Canonical.BH.IdleLaw.Placement M T}
    {C : Canonical.BH.IdleLaw.Chart D}

private theorem reached_prefix_mass_pos : 0 < c.mass :=
  Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)

private theorem reached_prefix_energy_eq {n : ℕ} (k : Shell n) :
    (freeTotal c.hbar k).1 = c.mass * Body.energy c k := by
  have hScale : c.mass * c.length = c.hbar := by
    unfold Constants.mass Constants.length
    rw [← Real.sqrt_mul (div_nonneg c.quantum.le c.gravity.le),
      show c.hbar / c.G * (c.G * c.hbar) = c.hbar ^ 2 by field_simp [c.gravity.ne'],
      Real.sqrt_sq c.quantum.le]
  rw [freeTotal_time]
  change (∑ j, c.hbar * ‖k j‖) = c.mass * ∑ j, c.length * ‖k j‖
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [← mul_assoc, hScale])

private theorem reached_prefix_inner_zero {h l : ℝ} (hgap : h < l) {u v : x.H.E}
    (hv : boundedEnergy x h v) (hu : x.F.energy.P (Ici l) u = u) : ⟪v,u⟫_ℂ = 0 := by
  have hEmpty : Iic h ∩ Ici l = (∅ : Set ℝ) := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    exact hgap.not_ge (he.2.trans he.1)
  have hProd : x.F.energy.P (Iic h) * x.F.energy.P (Ici l) = 0 := by
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Ici, hEmpty]
    exact ContinuousLinearMap.ext fun w => (lawZero _ MeasurableSet.empty w).mp measure_empty
  calc
    ⟪v,u⟫_ℂ = ⟪x.F.energy.P (Iic h) v,x.F.energy.P (Ici l) u⟫_ℂ := by rw [hv, hu]
    _ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right,
        (x.F.energy.symm _ measurableSet_Iic).adjoint_eq,
        ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hProd, zero_apply,
        inner_zero_right]

private theorem reached_prefix_level_zero {h l : ℝ} (hgap : h < l) {v : x.H.E}
    (hv : boundedEnergy x h v) {P : Op x.H} (hP : Body.project P)
    (hFloor : ∀ u, x.F.energy.P (Ici l) (P u) = P u) : P v = 0 :=
  projection_annihilates_of_inner hP (reached_prefix_inner_zero hgap hv (hFloor v))

private theorem reached_prefix_soft_legs {h : ℝ} {v : x.H.E}
    (hh : h < c.mass) (hv : boundedEnergy x h v) :
    ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
      ∀ j, frequency c (k j) ≤ 1 := by
  intro n
  have he := energy_wave (x := x) (measurableSet_Iic (a := h)) n v
  rw [hv] at he
  filter_upwards [he] with k hk σ hs j
  have hEnergy : (freeTotal c.hbar k).1 ≤ h := by
    by_contra hn
    rw [ite_eq_right (show (freeTotal c.hbar k).1 ∉ Iic h from hn)] at hk
    exact hs (congrFun hk σ)
  rw [reached_prefix_energy_eq] at hEnergy
  have hBody : Body.energy c k ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_left (reached_prefix_mass_pos (c := c))).mp
    rw [mul_one]
    exact hEnergy.trans hh.le
  exact (Finset.single_le_sum (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (k i)))
    (Finset.mem_univ j)).trans hBody

private theorem reached_prefix_wave_floor {a : ℝ} {u : x.H.E}
    (hFloor : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n u k σ ≠ 0 → a ≤ Body.energy c k) :
    x.F.energy.P (Ici (c.mass * a)) u = u := by
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  apply S.ext
  intro n
  change x.F.wave n (x.F.energy.P (Ici (c.mass * a)) u) =ᵐ[volume] x.F.wave n u
  have he := energy_wave (x := x) (measurableSet_Ici (a := c.mass * a)) n u
  filter_upwards [he, hFloor n] with k hk hn
  rw [hk]
  by_cases hMem : (freeTotal c.hbar k).1 ∈ Ici (c.mass * a)
  · rw [ite_eq_left hMem]
  rw [ite_eq_right hMem]
  funext σ
  exact (not_ne_iff.mp (fun hs => hMem (by
    rw [mem_Ici, reached_prefix_energy_eq]
    exact mul_le_mul_of_nonneg_left (hn σ hs) reached_prefix_mass_pos.le))).symm

private theorem reached_prefix_vacancy_floor {a : ℝ}
    {I : Set ℝ} {V : Vacancy x I} {u : x.H.E}
    (hI : ∀ d ∈ I, a ≤ d) (hu : V.reads u) :
    x.F.energy.P (Ici (c.mass * a)) u = u := by
  apply reached_prefix_wave_floor
  have hRead {m : ℕ} {P : Patch m} (hP : P.wave x I u) :
      ∀ᵐ k ∂volume, ∀ σ, x.F.wave m u k σ ≠ 0 → a ≤ Body.energy c k := by
    filter_upwards [hP] with k hk σ hs
    exact hI _ (hk σ hs).1
  intro n
  by_cases h5 : n = 5
  · subst n
    exact hRead hu.2.1
  by_cases h6 : n = 6
  · subst n
    exact hRead hu.2.2
  filter_upwards [hu.1 n h5 h6] with k hk σ hs
  exact (hs (congrFun hk σ)).elim

private theorem reached_prefix_emission_floor {out : Bool} {j : ℕ}
    {I : Set ℝ} {V : Vacancy x I} {u : x.H.E}
    (hI : ∀ d ∈ I, emissionPrice out j ≤ d) (hu : V.reads u) :
    x.F.energy.P (Ici c.mass) u = u := by
  have hr : (1 : ℝ) ≤ r j := one_le_pow₀ (by norm_num)
  have hPrice : 1 ≤ emissionPrice out j := by
    cases out <;> simp [emissionPrice] <;> linarith
  simpa only [mul_one] using
    reached_prefix_vacancy_floor (fun d hd => hPrice.trans (hI d hd)) hu

/-- The actual emission fixes the whole low-energy subspace in both directions.
The clock-side source uses the occupied-coordinate read from the installed link,
and the defect and target copies use their dimensionful physical strip floors. -/
theorem rareReturn_emission_fixes_energy_cap (E : Canonical.BH.IdleLaw.Link D C)
    {h : ℝ} (hh : h < c.mass) {v : x.H.E} (hv : boundedEnergy x h v) :
    f.emission v = v ∧ f.emission.symm v = v := by
  have hFix : f.emission v = v := by
    apply D.shifts.identityOutside
    · rintro k ⟨j, side⟩
      cases side with
      | false =>
        exact reached_prefix_level_zero hh hv (D.shifts.source.projection k (j,false))
          (fun u => reached_prefix_emission_floor (out := false) (j := j)
            (fun _ hd => hd.1) (D.shifts.defectCopy j k u))
      | true => exact emission_source_clock_zero E (reached_prefix_soft_legs hh hv) k j
    · intro k j
      exact reached_prefix_level_zero hh hv (D.shifts.target.projection k j)
        (fun u => reached_prefix_emission_floor (out := true) (j := j)
          (fun _ hd => hd.1) (D.shifts.targetCopy j k u))
  exact ⟨hFix, f.emission.symm_apply_eq.mpr hFix.symm⟩

/-- The inverse clock rotation fixes the same soft column once the original
late heads miss it and the occupied map fixes it. The emitted image costs no
extra hypothesis: its physical 16r floor excludes it. -/
theorem rareReturn_clock_fixes_energy_cap {h : ℝ} (hh : h < c.mass)
    {v : x.H.E} (hv : boundedEnergy x h v) (hOcc : f.occupied v = v)
    (hLate : ∀ j, D.Q j v = 0) : f.clockRotation.symm v = v := by
  apply f.clockRotation.symm_apply_eq.mpr
  symm
  apply D.rest
  intro j
  refine ⟨hLate j, ?_⟩
  let y := (D.I j).adjoint v
  change y = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  change ⟪(D.I j).adjoint v,y⟫_ℂ = 0
  rw [ContinuousLinearMap.adjoint_inner_left, D.image]
  calc
    _ = ⟪f.occupied v,f.occupied (f.emission (D.second j y))⟫_ℂ := by rw [hOcc]
    _ = ⟪v,f.emission (D.second j y)⟫_ℂ := f.occupied.inner_map_map _ _
    _ = 0 := reached_prefix_inner_zero hh hv
      (reached_prefix_emission_floor (out := true) (j := j) (fun _ hd => hd.1)
        (D.laterVacancies.output j y))

end QG.Scalar.Fields
