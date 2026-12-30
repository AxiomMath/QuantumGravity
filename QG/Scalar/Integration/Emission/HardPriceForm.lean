import QG.Scalar.Integration.Emission.HardPriceTransfer

/-! The canonical joint hard-window and kinetic event in ordinary sectors,
and its compressed form on the true-generator cutoff. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel BH Boson Recognition

variable {c : Constants} {b : Radius}

private def formSectors (x : Realized c) : Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

private def kineticThreshold (c : Constants) (p : Body.Calibration b) (m ε : ℝ) : ℝ :=
  c.mass*(1+ε)*(Body.kappa p true)^(-8/3:ℝ)*m^(5/3:ℝ)

private def hardJointObservable (c : Constants) (m : ℝ) : ShellObservable (ℝ × ℝ) where
  value n k := ((hardObservable c m).value n k, (freeTotal c.hbar k).1)
  measurable n := ((hardObservable c m).measurable n).prodMk
    (measurable_fst.comp ((ShellObservable.charge c.hbar).measurable n))
  perm n σ k := Prod.ext ((hardObservable c m).perm n σ k)
    (congrArg Prod.fst ((ShellObservable.charge c.hbar).perm n σ k))

private def hardJointRegion (c : Constants) (p : Body.Calibration b) (m ε δ : ℝ) :
    Set (ℝ × ℝ) :=
  hardWindow m δ ×ˢ Set.Ioi (kineticThreshold c p m ε)

private theorem hard_window_measurable (m δ : ℝ) : MeasurableSet (hardWindow m δ) :=
  measurableSet_le (measurable_id.sub_const m).abs measurable_const

private theorem hardJointRegion_measurable (c : Constants) (p : Body.Calibration b)
    (m ε δ : ℝ) : MeasurableSet (hardJointRegion c p m ε δ) :=
  (hard_window_measurable m δ).prod measurableSet_Ioi

/-- The exact joint event in occupation `n`, including the ordinary kinetic
time marginal and the moving all-species hard window. -/
def hardShellEvent (c : Constants) (p : Body.Calibration b) (m ε δ : ℝ) (n : ℕ) :
    Set (Shell n) :=
  {k | |Body.bandSum c k (Set.Ioi (m^(1/4:ℝ)))-m| ≤ m*δ ∧
    c.mass*(1+ε)*(Body.kappa p true)^(-8/3:ℝ)*m^(5/3:ℝ) < (freeTotal c.hbar k).1}

theorem hardShellEvent_measurable (c : Constants) (p : Body.Calibration b) (m ε δ : ℝ) (n : ℕ) :
    MeasurableSet (hardShellEvent c p m ε δ n) :=
  (hardJointRegion_measurable c p m ε δ).preimage ((hardJointObservable c m).measurable n)

/-- Joint projector constructed from the canonical two-coordinate shell observable. -/
def hardJointProjection (x : Realized c) (p : Body.Calibration b) (m ε δ : ℝ) : Op x.H :=
  ((hardJointObservable c m).spectral (formSectors x)).P (hardJointRegion c p m ε δ)

theorem hardJointProjection_wave (x : Realized c) (p : Body.Calibration b) (m ε δ : ℝ)
    (n : ℕ) (u : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (hardJointProjection x p m ε δ u) k =
      if k ∈ hardShellEvent c p m ε δ n then x.F.wave n u k else 0 :=
  (hardJointObservable c m).spectral_event (formSectors x) (hardJointRegion c p m ε δ)
    (hardJointRegion_measurable c p m ε δ) n u

private theorem hardEvent_wave (x : Realized c) (m δ : ℝ) (n : ℕ) (u : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (hardEvent x m δ u) k =
      if (hardObservable c m).value n k ∈ hardWindow m δ then x.F.wave n u k else 0 :=
  (hardObservable c m).spectral_event (formSectors x) (hardWindow m δ)
    (hard_window_measurable m δ) n u

private theorem hardKineticTail_wave (x : Realized c) (p : Body.Calibration b) (m ε : ℝ)
    (n : ℕ) (u : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (hardKineticTail x p m ε u) k =
      if kineticThreshold c p m ε < (freeTotal c.hbar k).1 then x.F.wave n u k else 0 := by
  change ∀ᵐ k ∂volume, x.F.wave n (x.F.energy.P (Set.Ioi (kineticThreshold c p m ε)) u) k = _
  rw [x.F.totalEnergy _ measurableSet_Ioi]
  exact x.F.particles _ (measurableSet_Ioi.preimage measurable_fst) n u

/-- The ordinary factors in the transfer multiply to the joint projection. -/
theorem hardJointProjection_eq_mul (x : Realized c) (p : Body.Calibration b) (m ε δ : ℝ) :
    hardJointProjection x p m ε δ = hardKineticTail x p m ε * hardEvent x m δ := by
  apply ContinuousLinearMap.ext
  intro u
  apply (formSectors x).ext
  intro n
  change x.F.wave n (hardJointProjection x p m ε δ u) =ᵐ[volume]
    x.F.wave n (hardKineticTail x p m ε (hardEvent x m δ u))
  filter_upwards [hardJointProjection_wave x p m ε δ n u,
    hardKineticTail_wave x p m ε n (hardEvent x m δ u), hardEvent_wave x m δ n u]
    with k hj hK hP
  have hset : k ∈ hardShellEvent c p m ε δ n ↔
      (hardObservable c m).value n k ∈ hardWindow m δ ∧
        kineticThreshold c p m ε < (freeTotal c.hbar k).1 := Iff.rfl
  simp only [hj, hK, hP, hset]
  by_cases hP' : (hardObservable c m).value n k ∈ hardWindow m δ <;>
    by_cases hK' : kineticThreshold c p m ε < (freeTotal c.hbar k).1 <;> simp [hP', hK']

/-- The joint quadratic form on an ordinary vector. -/
def hardJointForm (x : Realized c) (p : Body.Calibration b) (m ε δ : ℝ) (u : x.H.E) : ℝ :=
  (⟪u, hardJointProjection x p m ε δ u⟫_ℂ).re

theorem hardJointForm_eq_sq_norm (x : Realized c) (p : Body.Calibration b) (m ε δ : ℝ)
    (u : x.H.E) :
    hardJointForm x p m ε δ u = ‖hardJointProjection x p m ε δ u‖^2 := by
  let B := (hardJointObservable c m).spectral (formSectors x)
  have h := (fromSpectral B).toEvents.expect (hardJointRegion_measurable c p m ε δ) u
  exact (congrArg Complex.re h).trans (Complex.ofReal_re _)

/-- Over all occupations the form is the sum of the spin-summed Born integrals
on the exact joint shell events. -/
theorem hardJointForm_hasSum (x : Realized c) (p : Body.Calibration b) (m ε δ : ℝ) (u : x.H.E) :
    HasSum (fun n => ∫ k in hardShellEvent c p m ε δ n, ∑ a, ‖x.F.wave n u k a‖^2)
      (hardJointForm x p m ε δ u) := by
  let w := hardJointProjection x p m ε δ u
  rw [hardJointForm_eq_sq_norm]
  refine (ShellObservable.mass_sum (formSectors x) w).congr_fun fun n => ?_
  let E := hardShellEvent c p m ε δ n
  have hE := hardShellEvent_measurable c p m ε δ n
  have hW : x.F.wave n w =ᵐ[volume] E.indicator (x.F.wave n u) := by
    filter_upwards [hardJointProjection_wave x p m ε δ n u] with k hk
    rw [Set.indicator_apply]
    exact hk
  symm
  change (sectorMass (x.F.wave n w)).real Set.univ = _
  rw [sectorMass_univ (x.F.valid n w), sectorInner_congr hW hW,
    sectorMass_mask (x.F.valid n u) hE, Complex.ofReal_re, sectorMass_real (x.F.valid n u) hE]

private theorem trueEnergyCut_adjoint (x : Realized c) (m L : ℝ) :
    (trueEnergyCut x m L).adjoint = trueEnergyCut x m L := by
  let P := x.D.energy.P (Set.Iic (c.mass*L*m))
  change ((unitaryOp x.J.symm).comp P |>.comp (unitaryOp x.J)).adjoint =
    unitaryOp x.J.symm * P * unitaryOp x.J
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    show (unitaryOp x.J).adjoint = unitaryOp x.J.symm from x.J.adjoint_eq_symm,
    show (unitaryOp x.J.symm).adjoint = unitaryOp x.J from x.J.symm.adjoint_eq_symm,
    show P.adjoint = P from (x.D.energy.symm _ measurableSet_Iic).adjoint_eq]
  exact (mul_assoc _ _ _).symm

/-- The form on the cut vector is the expectation of the compressed operator. -/
theorem hardJointForm_compression (x : Realized c) (p : Body.Calibration b) (m L ε δ : ℝ)
    (u : x.H.E) :
    hardJointForm x p m ε δ (trueEnergyCut x m L u) =
      (⟪u, (trueEnergyCut x m L * hardJointProjection x p m ε δ *
        trueEnergyCut x m L) u⟫_ℂ).re := by
  unfold hardJointForm
  simp only [mul_apply_eq_comp]
  rw [← ContinuousLinearMap.adjoint_inner_right, trueEnergyCut_adjoint]

/-- One-scale equivalence between the cross-spectral operator norm and its
quadratic-form bound on the true energy cut. -/
theorem hardPrice_norm_le_iff_form_le (x : Realized c) (p : Body.Calibration b)
    (m L ε δ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖hardKineticTail x p m ε * hardEvent x m δ * trueEnergyCut x m L‖ ≤ r ↔
      ∀ u, hardJointForm x p m ε δ (trueEnergyCut x m L u) ≤ r^2 * ‖u‖^2 := by
  let T := hardKineticTail x p m ε * hardEvent x m δ * trueEnergyCut x m L
  have hform (u : x.H.E) : hardJointForm x p m ε δ (trueEnergyCut x m L u) = ‖T u‖^2 := by
    rw [hardJointForm_eq_sq_norm, hardJointProjection_eq_mul]
    rfl
  change ‖T‖ ≤ r ↔ _
  constructor
  · intro h u
    rw [hform, ← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).2
      ((T.le_opNorm u).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
  · intro h
    apply T.opNorm_le_bound hr
    intro u
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).1
    rw [mul_pow, ← hform]
    exact h u

/-- Eventual control of the compressed joint form, tested uniformly over
ordinary vectors and with the squared tolerance as the parameter. -/
def HardPriceFormBound (x : Realized c) (p : Body.Calibration b) : Prop :=
  ∀ L > (0:ℝ), ∀ ε > (0:ℝ), ∀ η > (0:ℝ), ∃ δ > (0:ℝ),
    ∀ᶠ m in atTop, ∀ u, hardJointForm x p m ε δ (trueEnergyCut x m L u) ≤ η * ‖u‖^2

theorem hardPriceLeakage_iff_formBound (x : Realized c) (p : Body.Calibration b) :
    HardPriceLeakage x p ↔ HardPriceFormBound x p := by
  constructor
  · intro h L hL ε hε η hη
    obtain ⟨δ, hδ, hm⟩ := h L hL ε hε (Real.sqrt η) (Real.sqrt_pos.2 hη)
    refine ⟨δ, hδ, hm.mono fun m hnorm u => ?_⟩
    simpa only [Real.sq_sqrt hη.le] using
      (hardPrice_norm_le_iff_form_le x p m L ε δ (Real.sqrt_nonneg η)).mp hnorm u
  · intro h L hL ε hε r hr
    obtain ⟨δ, hδ, hm⟩ := h L hL ε hε (r^2) (sq_pos_of_pos hr)
    exact ⟨δ, hδ, hm.mono fun m hform =>
      (hardPrice_norm_le_iff_form_le x p m L ε δ hr.le).mpr hform⟩

/-- The physical supplier may test the form on true-generator-cut vectors in
the original coordinates. The input wave in the form is their ordinary image. -/
theorem hardPrices_of_trueCut_form (x : Realized c) (p : Body.Calibration b)
    (h : ∀ L > (0:ℝ), ∀ ε > (0:ℝ), ∀ η > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ᶠ m in atTop, ∀ v, x.D.energy.P (Set.Iic (c.mass*L*m)) v = v →
        hardJointForm x p m ε δ (ordinary x v) ≤ η * ‖v‖^2) : hardPrices x p := by
  apply hardPrices_of_leakage
  apply (hardPriceLeakage_iff_formBound x p).mpr
  intro L hL ε hε η hη
  obtain ⟨δ, hδ, hm⟩ := h L hL ε hε η hη
  refine ⟨δ, hδ, hm.mono fun m hform u => ?_⟩
  let s := Set.Iic (c.mass*L*m)
  let P := x.D.energy.P s
  have hP : P * P = P := by
    rw [show P = x.D.energy.P s from rfl, ← x.D.energy.inter _ _ measurableSet_Iic measurableSet_Iic,
      Set.inter_self]
  have hfix : P (P (x.J u)) = P (x.J u) := DFunLike.congr_fun hP (x.J u)
  have hbound := hform (P (x.J u)) hfix
  have hcontract : ‖P (x.J u)‖ ≤ ‖u‖ := by
    calc
      ‖P (x.J u)‖ ≤ ‖x.J u‖ :=
        (fromSpectral x.D.energy).toEvents.contract (s := s) measurableSet_Iic (x.J u)
      _ = ‖u‖ := x.J.norm_map u
  have heq : trueEnergyCut x m L u = ordinary x (P (x.J u)) := rfl
  rw [heq]
  exact hbound.trans (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hcontract) hη.le)

end QG.Scalar.Integration
