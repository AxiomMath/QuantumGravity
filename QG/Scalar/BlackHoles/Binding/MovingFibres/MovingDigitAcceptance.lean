import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingDigitMovingChance
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingDigitSinglet
import QG.Scalar.BlackHoles.Binding.MovingFibres.ProjectedDigitIsometry

/-! Uniform price clipping preserves singlets and costs at most the squared code error in
the moving hard-energy test. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical QG.Canonical.MovingProduct
open scoped Classical ENNReal

namespace QG.Scalar.Binding.MovingDigitAcceptance

open MovingDigitSupply (digits)
open MovingRowSet (Supply Charts attachment)
open MovingDigitMovingChance (TrialWindow range_wave_supported)
open BindingSourceRotation (spinMix wave_boost_rest)
open private measurable_moving from QG.Canonical.BlackHoles.BareCut
open private wave_mass from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingDigitMovingChance

variable {c : Constants}

/-- The trial's exact joint energy and spatial momentum price event is Borel. -/
theorem measurable_priceCell (t : Body.Trial) (R : ℝ) :
    MeasurableSet (Body.priceCell (c := c) t R) := by
  unfold Body.priceCell
  exact (measurableSet_le ((measurable_fst.div_const _).sub_const _).abs measurable_const).inter
    (measurableSet_le (measurable_snd.norm.div_const _) measurable_const)

/-- Both price coordinates are unchanged by a common spatial rotation of
all occupied momenta. -/
private theorem freeTotal_mem_priceCell_rotate (t : Body.Trial) (R : ℝ)
    (Q : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} (k : Shell n) :
    freeTotal c.hbar (vacancyShellIsometry Q n k) ∈ Body.priceCell (c := c) t R ↔
      freeTotal c.hbar k ∈ Body.priceCell (c := c) t R := by
  have ht : (freeTotal c.hbar (vacancyShellIsometry Q n k)).1 = (freeTotal c.hbar k).1 := by
    simp [freeTotal, Prod.fst_sum]
  have hp : (freeTotal c.hbar (vacancyShellIsometry Q n k)).2 = Q (freeTotal c.hbar k).2 := by
    simp [freeTotal, Prod.snd_sum, map_sum, map_smul]
  unfold Body.priceCell
  simp only [mem_ofPred_eq, ht, hp, Q.norm_map]

private theorem fock_boost_price (x : Realized c) (t : Body.Trial) (R : ℝ)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (v : x.H.E) :
    x.F.boost A (x.F.charge.P (Body.priceCell (c := c) t R) v) =
      x.F.charge.P (Body.priceCell (c := c) t R) (x.F.boost A v) := by
  let S := Body.priceCell (c := c) t R
  let Q := (vacancyLorentzRotation A hA).val
  have hS : MeasurableSet S := measurable_priceCell t R
  apply (RowTableSpectrum.sectors x).ext
  intro n
  have hp := (vacancyShellIsometry_measurePreserving Q.symm n).quasiMeasurePreserving.ae
    (x.F.particles S hS n v)
  filter_upwards [wave_boost_rest x.F A hA n (x.F.charge.P S v),
    wave_boost_rest x.F A hA n v, x.F.particles S hS n (x.F.boost A v), hp]
    with k h₁ h₂ h₃ h₄
  change x.F.wave n (x.F.charge.P S v) (vacancyShellIsometry Q.symm n k) =
    (if freeTotal c.hbar (vacancyShellIsometry Q.symm n k) ∈ S then
      x.F.wave n v (vacancyShellIsometry Q.symm n k) else 0) at h₄
  have hm : freeTotal c.hbar (vacancyShellIsometry Q.symm n k) ∈ S ↔
      freeTotal c.hbar k ∈ S := freeTotal_mem_priceCell_rotate t R Q.symm k
  rw [hm] at h₄
  change x.F.wave n (x.F.boost A (x.F.charge.P S v)) k =
    x.F.wave n (x.F.charge.P S (x.F.boost A v)) k
  funext σ
  rw [h₁ σ, h₃, h₄]
  by_cases h : freeTotal c.hbar k ∈ S
  · simpa only [ite_eq_left h] using (h₂ σ).symm
  · simp [ite_eq_right h, spinMix]

/-- Rest rotations of the realized space commute with its actual canonical
joint price projection. Both actions use the spectral identification. -/
theorem boost_commute_price (x : Realized c) (t : Body.Trial) (R : ℝ)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    Commute (unitaryOp (x.Q.boosts A)) (x.C.charge.P (Body.priceCell (c := c) t R)) := by
  let S := Body.priceCell (c := c) t R
  have hS : MeasurableSet S := measurable_priceCell t R
  have ha (v : x.H.E) : x.energyMap (x.Q.boosts A v) = x.F.boost A (x.energyMap v) := by
    rw [x.Q.action]
    exact x.energyMap.apply_symm_apply _
  apply ContinuousLinearMap.ext
  intro v
  change x.Q.boosts A (x.C.charge.P S v) = x.C.charge.P S (x.Q.boosts A v)
  apply x.energyMap.injective
  rw [ha, x.Q.charges S hS v, x.Q.charges S hS (x.Q.boosts A v), ha]
  exact fock_boost_price x t R A hA (x.energyMap v)

private theorem chance_univ (x : Realized c) (v : x.H.E) :
    BareCut.chance x v (fun _ _ _ => True) = ENNReal.ofReal (‖v‖ ^ 2) := by
  have hnorm : ‖ordinary x v‖ = ‖v‖ := x.J.symm.norm_map v
  rw [← hnorm, ← wave_mass x (ordinary x v)]
  unfold BareCut.chance BareCut.law
  apply tsum_congr
  intro n
  simp only [ofPred_true, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  symm
  apply lintegral_finsetSum'
  intro σ _
  exact (((x.F.valid n (ordinary x v)).1 σ).aemeasurable.norm.pow_const 2).ennreal_ofReal

/-- If the reference wave vanishes outside the moving window, the hard
failure of the new state is bounded by the squared norm of their difference. -/
theorem movingFailure_le_sq_distance (x : Realized c) (u v : x.H.E) (mass width : ℝ)
    (support : ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ,
      x.F.wave n (ordinary x u) k σ ≠ 0 → |BareCut.moving c mass k - mass| ≤ width) :
    BareCut.movingFailure x v mass width ≤ ENNReal.ofReal (‖v - u‖ ^ 2) := by
  have hnorm : ‖ordinary x (v - u)‖ = ‖v - u‖ := x.J.symm.norm_map (v - u)
  rw [← hnorm, ← wave_mass x (ordinary x (v - u))]
  unfold BareCut.movingFailure BareCut.chance
  apply ENNReal.tsum_le_tsum
  intro n
  let E : Set (Shell n) := {k | width < |BareCut.moving c mass k - mass|}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const ((measurable_moving mass n).sub_const mass).abs
  rw [lintegral_finsetSum']
  · apply Finset.sum_le_sum
    intro σ _
    rw [BareCut.law, withDensity_apply _ hE]
    calc
      _ = ∫⁻ k, ENNReal.ofReal (‖x.F.wave n (ordinary x (v - u)) k σ‖ ^ 2)
          ∂(volume : Measure (Shell n)).restrict E := by
        apply lintegral_congr_ae
        apply (ae_restrict_iff' hE).2
        have ha := (RowTableSpectrum.sectors x).wave_add n (ordinary x (v - u)) (ordinary x u)
        have hsum : ordinary x (v - u) + ordinary x u = ordinary x v := by
          change x.J.symm (v - u) + x.J.symm u = x.J.symm v
          rw [← map_add, sub_add_cancel]
        rw [hsum] at ha
        filter_upwards [ha, support n] with k hk hs hbad
        have hz : x.F.wave n (ordinary x u) k σ = 0 :=
          by_contra fun hne => (not_le_of_gt hbad) (hs σ hne)
        have he := congrFun hk σ
        change x.F.wave n (ordinary x v) k σ =
          x.F.wave n (ordinary x (v - u)) k σ + x.F.wave n (ordinary x u) k σ at he
        rw [he, hz, add_zero]
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  · intro σ _
    exact (((x.F.valid n (ordinary x (v - u))).1 σ).aemeasurable.norm.pow_const 2).ennreal_ofReal

/-- The canonical moving-chance lower bound on a unit vector follows from
quadratic hard failure relative to a wave supported inside the window. -/
theorem movingChance_ge_of_wave_support (x : Realized c) (u v : x.H.E) (mass width : ℝ)
    {δ : ℝ} (hv : ‖v‖ = 1) (hδ : ‖v - u‖ ^ 2 ≤ δ)
    (support : ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ,
      x.F.wave n (ordinary x u) k σ ≠ 0 → |BareCut.moving c mass k - mass| ≤ width) :
    ENNReal.ofReal (1 - δ) ≤ BareCut.movingChance x v mass width := by
  by_cases hδ₁ : δ ≤ 1
  · have hn : 0 ≤ δ := (sq_nonneg _).trans hδ
    have hp := BareCut.moving_partition x v mass width
    rw [chance_univ, hv, one_pow] at hp
    apply ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := δ))
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hδ₁) hn, sub_add_cancel, ← hp]
    exact add_le_add le_rfl ((movingFailure_le_sq_distance x u v mass width support).trans
      (ENNReal.ofReal_le_ofReal hδ))
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_ge hδ₁))]
    exact zero_le

section PhysicalCode

variable {x : Realized c} {f : Factors x} {b : Radius}
  {p : Body.Calibration b} {M : Body.Assignment f p} {C τ : ℝ}
  (S : Supply p M.first C τ) (F : Charts x S) (a : Cell)
  (ha : a.mid ∈ Ioo (r a.dyad / 4) (3 * r a.dyad))
  (hfirst : M.first ≤ a.scaleIndex) (hband : a.band.Nonempty)
  {w : Field x} {J : ℝ} {barrier : Barrier}
  (B : QG.Canonical.BH.System w f J barrier) (t : Body.Trial) (R : ℝ)

/-- One clipping of the installed digit isometry works for every unit
superposition. The price projection fixes the clipped code exactly, and
the falling-trial chance budget pays at most `(2 * ε)^2` for clipping. -/
theorem accepted_code (hf : Assigned x f) {ε δ : ℝ} (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (hw : t.falling → TrialWindow a (QG.Canonical.BH.Body.totalMass B t R)
      (if t.narrow.isSome then δ * R else R ^ (1 / 32 : ℝ)))
    (budget : t.falling → (2 * ε) ^ 2 ≤ δ)
    (loss : ∀ u : (Dits (digits a.scaleIndex)).E,
      let v := x.J (MovingDigitCode.code S F a ha hfirst hband u)
      ‖v - x.C.charge.P (Body.priceCell (c := c) t R) v‖ ≤ ε * ‖u‖) :
    ∃ W : Iso (Dits (digits a.scaleIndex)) x.H,
      (∀ u, ‖W u - x.J (MovingDigitCode.code S F a ha hfirst hband u)‖ ≤ 2 * ε * ‖u‖) ∧
      (∀ u, ‖u‖ = 1 → QG.Canonical.BH.Body.accepted B t R δ (W u)) := by
  let V := x.J.toLinearIsometry.comp (MovingDigitCode.code S F a ha hfirst hband)
  let E := Body.priceCell (c := c) t R
  let P := x.C.charge.P E
  have hE : MeasurableSet E := measurable_priceCell t R
  have hP : IsStarProjection P := by
    refine ⟨?_, x.C.charge.symm E hE⟩
    have he := x.C.charge.inter E E hE hE
    rw [inter_self] at he
    exact he.symm
  obtain ⟨W, hPW, hWV, hfix⟩ :=
    ProjectedDigitIsometry.repair_of_pointwise_loss V P hP hε hε₁ loss
  have hdist (u : (Dits (digits a.scaleIndex)).E) : ‖W u - V u‖ ≤ 2 * ε * ‖u‖ :=
    (hWV u).trans (mul_le_mul_of_nonneg_right
      (ProjectedDigitIsometry.repair_bound_le_twice hε hε₁.le) (norm_nonneg u))
  refine ⟨W, hdist, fun u hu => ⟨?_, hPW u, ?_⟩⟩
  · intro A hA
    exact hfix (unitaryOp (x.Q.boosts A)) (boost_commute_price x t R A hA)
      (fun z => MovingDigitSinglet.singlet_field_code S F a ha hfirst hband hf z A hA) u
  · intro hfell
    have hvu : ordinary x (V u) ∈ range (attachment x S a) := by
      change x.J.symm (x.J (MovingDigitCode.code S F a ha hfirst hband u)) ∈ _
      rw [x.J.symm_apply_apply]
      apply MovingDigitCode.code_range_attachment S F a ha hfirst hband
      exact mem_range_self u
    have hdu : ‖W u - V u‖ ≤ 2 * ε := by simpa only [hu, mul_one] using hdist u
    have hd : ‖W u - V u‖ ^ 2 ≤ δ := ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hdu).trans (budget hfell)
    exact movingChance_ge_of_wave_support x (V u) (W u) _ _ ((W.norm_map u).trans hu) hd
      (range_wave_supported x S a (hw hfell) hvu)

end PhysicalCode

end QG.Scalar.Binding.MovingDigitAcceptance
