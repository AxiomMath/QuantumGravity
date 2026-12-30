import QG.Scalar.Scattering.LateTime.Groups.LateTangent

/-! Integrated small-velocity and small-radius sets under a common shift. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering

open ScalarModel

/-- Shifts with either a small shifted radius or a small signed velocity combination. -/
def lateVelocityBad (η σ : ℝ) (p : Space3 × Space3) : Set Space3 :=
  {y | ‖y‖ ≤ 2 ∧ (‖p.1 + y‖ ≤ η ∨ ‖p.2 + y‖ ≤ η ∨
    ‖unitDirection (p.1 + y) + σ • unitDirection (p.2 + y)‖ ≤ η)}

private theorem lateVelocityBox_measurable_direction : Measurable (unitDirection : Space3 → Space3) :=
  measurable_norm.inv.smul measurable_id

private theorem lateVelocityBox_measurable_set {X : Type*} [MeasurableSpace X]
    {a b y : X → Space3} (ha : Measurable a) (hb : Measurable b) (hy : Measurable y) (η σ : ℝ) :
    MeasurableSet {x | ‖y x‖ ≤ 2 ∧ (‖a x + y x‖ ≤ η ∨ ‖b x + y x‖ ≤ η ∨
      ‖unitDirection (a x + y x) + σ • unitDirection (b x + y x)‖ ≤ η)} := by
  have h₁ := ha.add hy
  have h₂ := hb.add hy
  have hd := lateVelocityBox_measurable_direction
  exact (measurableSet_le hy.norm measurable_const).inter
    ((measurableSet_le h₁.norm measurable_const).union
      ((measurableSet_le h₂.norm measurable_const).union
        (measurableSet_le ((hd.comp h₁).add ((hd.comp h₂).const_smul σ)).norm measurable_const)))

theorem measurableSet_lateVelocityBad (η σ : ℝ) (p : Space3 × Space3) :
    MeasurableSet (lateVelocityBad η σ p) :=
  lateVelocityBox_measurable_set measurable_const measurable_const measurable_id η σ

/-- The integrated shift volume is at most linear in the common threshold,
uniformly over the real coefficient in the velocity combination. -/
theorem late_velocity_box : ∃ C ≥ (0 : ℝ), ∀ η ∈ Ioc (0 : ℝ) 1, ∀ σ : ℝ,
    let B := Metric.closedBall (0 : Space3) 1
    let μ := (volume : Measure Space3).prod volume
    let f (p : Space3 × Space3) := (volume : Measure Space3).real (lateVelocityBad η σ p)
    IntegrableOn f (B ×ˢ B) μ ∧ (∫ p in B ×ˢ B, f p ∂μ) ≤ C * η := by
  obtain ⟨A, hA, hStrip⟩ := late_velocity_strip
  let vol : Measure Space3 := volume
  let B := Metric.closedBall (0 : Space3) 1
  let U := Metric.closedBall (0 : Space3) 2
  let ν := vol.restrict B
  let ρ := vol.restrict U
  let θ := ν.prod ν
  let V := vol.real B
  let W := vol.real U
  let R := Real.pi * 4 / 3
  let P := (2 * R + 27 * A) * V
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hU : MeasurableSet U := measurableSet_closedBall
  have hUr : vol U ≠ ⊤ := measure_closedBall_lt_top.ne
  have hVrep : ENNReal.ofReal V = ν univ := by
    rw [Measure.restrict_apply_univ]
    exact ENNReal.ofReal_toReal measure_closedBall_lt_top.ne
  have hWrep : ENNReal.ofReal W = ρ univ := by
    rw [Measure.restrict_apply_univ]
    exact ENNReal.ofReal_toReal hUr
  let _ : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  let _ : IsFiniteMeasure ρ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hθ : θ = (vol.prod vol).restrict (B ×ˢ B) := Measure.prod_restrict B B
  refine ⟨P * W, mul_nonneg hP hW, ?_⟩
  intro η hη σ
  have hη₀ : 0 ≤ η := hη.1.le
  dsimp only
  let f (p : Space3 × Space3) := vol.real (lateVelocityBad η σ p)
  let S : Set ((Space3 × Space3) × Space3) := {z | z.2 ∈ lateVelocityBad η σ z.1}
  have hS : MeasurableSet S :=
    lateVelocityBox_measurable_set measurable_fst.fst measurable_fst.snd measurable_snd η σ
  have hBadSubset (p : Space3 × Space3) : lateVelocityBad η σ p ⊆ U :=
    fun _ hy => mem_closedBall_zero_iff.mpr hy.1
  have hBadFinite (p : Space3 × Space3) : vol (lateVelocityBad η σ p) ≠ ⊤ :=
    ((measure_mono (hBadSubset p)).trans_lt hUr.lt_top).ne
  have hfMeas : Measurable f := (measurable_measure_prodMk_left (ν := vol) hS).ennreal_toReal
  have hfBound (p : Space3 × Space3) : ‖f p‖ ≤ W := by
    change ‖(vol (lateVelocityBad η σ p)).toReal‖ ≤ (vol U).toReal
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hUr (measure_mono (hBadSubset p))
  have hfInt : Integrable f θ :=
    Integrable.of_bound hfMeas.aestronglyMeasurable W (.of_forall hfBound)
  change Integrable f ((vol.prod vol).restrict (B ×ˢ B)) ∧
    (∫ p, f p ∂(vol.prod vol).restrict (B ×ˢ B)) ≤ P * W * η
  rw [← hθ]
  refine ⟨hfInt, (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ P * W * η)).mp ?_⟩
  have hShiftVolume (p : Space3 × Space3) : ENNReal.ofReal (f p) = ρ (Prod.mk p ⁻¹' S) := by
    change ENNReal.ofReal (vol.real (lateVelocityBad η σ p)) = ρ (lateVelocityBad η σ p)
    rw [Measure.real, ENNReal.ofReal_toReal (hBadFinite p),
      Measure.restrict_apply (measurableSet_lateVelocityBad η σ p), inter_eq_left.mpr (hBadSubset p)]
  have hBox (y : Space3) (hy : y ∈ U) : θ ((fun p => (p, y)) ⁻¹' S) ≤ ENNReal.ofReal (P * η) := by
    let L : Set Space3 := {a | ‖a + y‖ ≤ η}
    let G : Set (Space3 × Space3) := {p |
      ‖unitDirection (p.1 + y) + σ • unitDirection (p.2 + y)‖ ≤ η}
    have hG : MeasurableSet G := by
      have hd := lateVelocityBox_measurable_direction
      exact measurableSet_le
        ((hd.comp (measurable_fst.add_const y)).add
          ((hd.comp (measurable_snd.add_const y)).const_smul σ)).norm measurable_const
    have hL : ν L ≤ ENNReal.ofReal (R * η) := by
      have hle : ν ≤ vol := Measure.restrict_le_self
      refine (hle L).trans ?_
      rw [show L = (fun a : Space3 => a + y) ⁻¹' Metric.closedBall (0 : Space3) η by
        ext a
        exact mem_closedBall_zero_iff.symm]
      rw [(measurePreserving_add_right vol y).measure_preimage measurableSet_closedBall.nullMeasurableSet]
      have hcube : η ^ 3 ≤ η := pow_le_of_le_one hη.1.le hη.2 (by decide : 3 ≠ 0)
      calc
        _ = ENNReal.ofReal (R * η ^ 3) := by
          dsimp only [vol, R]
          rw [EuclideanSpace.volume_closedBall_fin_three,
            ← ENNReal.ofReal_pow hη.1.le, ← ENNReal.ofReal_mul (pow_nonneg hη.1.le _)]
          congr 1
          ring
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcube hR)
    have hGvol : θ G ≤ ENNReal.ofReal (A * 3 ^ 3 * η) * ν univ := by
      rw [show θ G = ∫⁻ b, ν ((fun a => (a, b)) ⁻¹' G) ∂ν from Measure.prod_apply_symm hG]
      refine (lintegral_mono fun b => ?_).trans_eq (lintegral_const _)
      rw [show ν ((fun a => (a, b)) ⁻¹' G) = vol (((fun a => (a, b)) ⁻¹' G) ∩ B) from
        Measure.restrict_apply (hG.preimage (measurable_id.prodMk measurable_const))]
      refine (measure_mono ?_).trans (hStrip (-(σ • unitDirection (b + y))) y 3 (by norm_num) η hη.1.le)
      rintro a ⟨ha, haB⟩
      refine ⟨?_, ?_⟩
      · have ha₁ : ‖a‖ ≤ 1 := mem_closedBall_zero_iff.mp haB
        have hy₂ : ‖y‖ ≤ 2 := mem_closedBall_zero_iff.mp hy
        exact (norm_add_le _ _).trans (by linarith only [ha₁, hy₂])
      · change ‖unitDirection (a + y) + σ • unitDirection (b + y)‖ ≤ η at ha
        simpa only [sub_neg_eq_add] using ha
    have hsub : (fun p => (p, y)) ⁻¹' S ⊆ (L ×ˢ (univ : Set Space3) ∪ univ ×ˢ L) ∪ G := by
      rintro p ⟨_, hp | hp | hp⟩
      · exact Or.inl (Or.inl ⟨hp, mem_univ _⟩)
      · exact Or.inl (Or.inr ⟨mem_univ _, hp⟩)
      · exact Or.inr hp
    calc
      _ ≤ θ ((L ×ˢ univ ∪ univ ×ˢ L) ∪ G) := measure_mono hsub
      _ ≤ (ν L * ν univ + ν univ * ν L) + θ G := by
        calc
          _ ≤ (θ (L ×ˢ univ) + θ (univ ×ˢ L)) + θ G :=
            (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
          _ = _ := by simp only [θ, Measure.prod_prod]
      _ ≤ (ENNReal.ofReal (R * η) * ν univ + ν univ * ENNReal.ofReal (R * η)) +
          ENNReal.ofReal (A * 3 ^ 3 * η) * ν univ := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hL zero_le)
          (mul_le_mul_of_nonneg_left hL zero_le)) hGvol
      _ = _ := by
        rw [← hVrep, ← ENNReal.ofReal_mul (mul_nonneg hR hη.1.le), ← ENNReal.ofReal_mul hV,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ A * 3 ^ 3 * η),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        dsimp only [P]
        ring
  calc
    _ = ∫⁻ p, ρ (Prod.mk p ⁻¹' S) ∂θ := by
      rw [ofReal_integral_eq_lintegral_ofReal hfInt (.of_forall fun _ => ENNReal.toReal_nonneg)]
      exact lintegral_congr hShiftVolume
    _ = (θ.prod ρ) S := (Measure.prod_apply hS).symm
    _ = ∫⁻ y, θ ((fun p => (p, y)) ⁻¹' S) ∂ρ := Measure.prod_apply_symm hS
    _ ≤ ∫⁻ _y : Space3, ENNReal.ofReal (P * η) ∂ρ :=
      lintegral_mono_ae ((ae_restrict_mem (μ := vol) hU).mono hBox)
    _ = _ := by
      rw [lintegral_const, ← hWrep, ← ENNReal.ofReal_mul (mul_nonneg hP hη.1.le)]
      congr 1
      ring

end QG.Scalar.Scattering
