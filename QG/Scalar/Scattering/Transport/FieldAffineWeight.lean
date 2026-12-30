import QG.Scalar.Scattering.Transport.FieldAffineTest

/-! A measure class on a chart and raw finite spans suffice to test cut phases. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace QG.Scalar.Scattering

open ScalarModel

open private trialMemLp_section from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreAdjoint

set_option autoImplicit false

/-- Lift a dominated target measure to the chart by first replacing the
restricted source with an equivalent finite measure. -/
private theorem fieldChart_halfDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (σ : Measure X) [SigmaFinite σ] (τ : Measure Y) [SigmaFinite τ]
    {q : X → Y} (hq : Measurable q) {Ω : Set X} (hΩ : MeasurableSet Ω)
    (hτ : τ ≪ (σ.restrict Ω).map q) :
    ∃ w : X → ℂ, Measurable w ∧ (∀ x ∉ Ω, w x = 0) ∧
      (σ.withDensity (fun x => ENNReal.ofReal (‖w x‖ ^ 2))).map q = τ := by
  let σΩ := σ.restrict Ω
  obtain ⟨m, hmFinite, hΩm, hmΩ⟩ := exists_isFiniteMeasure_absolutelyContinuous σΩ
  let : IsFiniteMeasure m := hmFinite
  let : IsFiniteMeasure (m.map q) := m.isFiniteMeasure_map q
  let a := m.rnDeriv σΩ
  let b := τ.rnDeriv (m.map q)
  have ha : Measurable a := measurable_rnDeriv _ _
  have hb : Measurable b := measurable_rnDeriv _ _
  have hτ' : τ ≪ m.map q := hτ.trans (hΩm.map hq)
  have hbFinite : ∀ᵐ x ∂σΩ, b (q x) < ∞ := by
    apply hΩm.ae_le
    exact (ae_map_iff hq.aemeasurable (measurableSet_lt hb measurable_const)).mp
      (τ.rnDeriv_lt_top (m.map q))
  let d (x : X) := a x * b (q x)
  have hd : Measurable d := ha.mul (hb.comp hq)
  have hdFinite : ∀ᵐ x ∂σΩ, d x < ∞ := by
    filter_upwards [m.rnDeriv_lt_top σΩ, hbFinite] with x hx hbx
    exact ENNReal.mul_lt_top hx hbx
  let w₀ (x : X) : ℂ := Real.sqrt (d x).toReal
  let w := Ω.indicator w₀
  have hw₀ : Measurable w₀ :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hd.ennreal_toReal)
  refine ⟨w, hw₀.indicator hΩ, fun x hx => indicator_of_notMem hx w₀, ?_⟩
  have hSquare : (fun x => ENNReal.ofReal (‖w x‖ ^ 2)) =
      Ω.indicator (fun x => ENNReal.ofReal (d x).toReal) := by
    funext x
    by_cases hx : x ∈ Ω
    · simp only [w, indicator_of_mem hx, w₀, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (ENNReal.toReal_nonneg)]
    · simp only [w, indicator_of_notMem hx, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        ENNReal.ofReal_zero]
  have hDensity : σΩ.withDensity (fun x => ENNReal.ofReal (d x).toReal) =
      m.withDensity (fun x => b (q x)) := by
    calc
      _ = σΩ.withDensity d :=
        withDensity_congr_ae (hdFinite.mono fun x hx => ENNReal.ofReal_toReal hx.ne)
      _ = m.withDensity (fun x => b (q x)) := by
        change σΩ.withDensity (a * (b ∘ q)) = _
        rw [withDensity_mul σΩ ha (hb.comp hq), withDensity_rnDeriv_eq m σΩ hmΩ]
        rfl
  have hMap : (m.withDensity (fun x => b (q x))).map q = (m.map q).withDensity b := by
    ext1 t ht
    rw [Measure.map_apply hq ht, withDensity_apply _ (hq ht), withDensity_apply _ ht,
      restrict_map hq ht, lintegral_map hb hq]
  rw [hSquare, withDensity_indicator hΩ, hDensity, hMap, withDensity_rnDeriv_eq τ (m.map q) hτ']

/-- Take the range in L² of the vectors in the raw span with square-integrable
weighted representatives. The raw space need not consist of measurable functions. -/
private theorem fieldChart_finite_weighted_range
    (w : ℝ → ℂ) {Ω : Set ℝ} (hw₀ : ∀ r ∉ Ω, w r = 0)
    (u : ℕ → ℝ → ℂ) (hu : ∀ j, MemLp (fun r => w r * u j r) 2 volume)
    (V : Submodule ℂ (ℝ → ℂ)) [FiniteDimensional ℂ V]
    (hV : ∀ j, ∃ b ∈ V, ∀ᵐ r ∂volume, r ∈ Ω → b r = u j r) :
    ∃ W : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)), FiniteDimensional ℂ W ∧
      ∀ j, ∃ b ∈ W, ∀ᵐ r ∂volume, b r = w r * u j r := by
  let T : V →ₗ[ℂ] (ℝ → ℂ) := {
    toFun := fun b r => w r * b.val r
    map_add' a b := by
      funext r
      exact mul_add (w r) (a.val r) (b.val r)
    map_smul' c b := by
      funext r
      change w r * (c * b.val r) = c * (w r * b.val r)
      ac_rfl }
  let S : Submodule ℂ V := {
    carrier := {b | MemLp (T b) 2 volume}
    zero_mem' := by
      change MemLp (T 0) 2 volume
      rw [map_zero]
      exact MemLp.zero
    add_mem' := by
      intro a b ha hb
      change MemLp (T a) 2 volume at ha
      change MemLp (T b) 2 volume at hb
      change MemLp (T (a+b)) 2 volume
      rw [map_add]
      exact ha.add hb
    smul_mem' := by
      intro c b hb
      change MemLp (T b) 2 volume at hb
      change MemLp (T (c • b)) 2 volume
      rw [map_smul]
      exact hb.const_smul c }
  have hMem (b : S) : MemLp (T b.val) 2 volume := b.property
  let L : S →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) := {
    toFun := fun b => (hMem b).toLp (T b.val)
    map_add' a b :=
      ((hMem (a+b)).toLp_congr ((hMem a).add (hMem b))
        (Eventually.of_forall fun r => congrFun (T.map_add a.val b.val) r)).trans
        ((hMem a).toLp_add (hMem b))
    map_smul' c b :=
      ((hMem (c • b)).toLp_congr ((hMem b).const_smul c)
        (Eventually.of_forall fun r => congrFun (T.map_smul c b.val) r)).trans
        ((hMem b).toLp_const_smul c) }
  refine ⟨L.range, inferInstance, fun j => ?_⟩
  obtain ⟨b, hb, he⟩ := hV j
  let bV : V := ⟨b, hb⟩
  have hEq : T bV =ᵐ[volume] fun r => w r * u j r := by
    filter_upwards [he] with r hr
    change w r * b r = w r * u j r
    by_cases h : r ∈ Ω
    · rw [hr h]
    · simp only [hw₀ r h, zero_mul]
  let bS : S := ⟨bV, MemLp.ae_eq hEq.symm (hu j)⟩
  exact ⟨L bS, ⟨bS, rfl⟩, (hMem bS).coeFn_toLp.trans hEq⟩

/-- Mutual absolute continuity of the chart pushforward and the shell
restriction, together with finite raw spans on the fibres, implies the cut test. -/
theorem FieldCutTest.of_chart {X : Type*} [MeasurableSpace X] {k g : ℕ}
    (μ : Measure X) [SigmaFinite μ]
    (q : X × ℝ → Shell k) (hq : Measurable q) (Ω : Set (X × ℝ)) (hΩ : MeasurableSet Ω)
    (c : Constants) (B : Finset (Fin k)) (hB : 3 ≤ B.card)
    (hRadial : FieldRadialChart q Ω B)
    (D : Set (Shell k)) (hD : MeasurableSet D)
    (hChart : ((μ.prod volume).restrict Ω).map q ≪ volume.restrict D)
    (hTarget : volume.restrict D ≪ ((μ.prod volume).restrict Ω).map q)
    (v : ℕ → Shell k → ℂ) (hv : ∀ j, MemLp (v j) 2 volume)
    (hBound : ∃ C : ℝ, ∀ j, (∫ y, ‖v j y‖ ^ 2) ≤ C)
    (hOutside : ∀ j, ∀ᵐ y ∂volume, y ∉ D → v j y = 0)
    (hFinite : ∀ᵐ x ∂μ, ∃ V : Submodule ℂ (ℝ → ℂ), FiniteDimensional ℂ V ∧
      ∀ j, ∃ b ∈ V, ∀ᵐ r ∂volume, (x,r) ∈ Ω → b r = v j (q (x,r))) :
    FieldCutTest c g v := by
  obtain ⟨w, hw, hSupport, hPush⟩ :=
    fieldChart_halfDensity (μ.prod volume) (volume.restrict D) hq hΩ hTarget
  have hLe : ((μ.prod volume).withDensity (fun z => ENNReal.ofReal (‖w z‖ ^ 2))).map q ≤ volume :=
    hPush.le.trans restrict_le_self
  have hSections : ∀ᵐ x ∂μ, ∀ j, MemLp (fun r => w (x,r) * v j (q (x,r))) 2 volume :=
    ae_all_iff.mpr fun j => trialMemLp_section (fieldWeightedPullback_memLp hq hw hLe (hv j))
  refine FieldCutTest.of_affine μ q hq Ω hΩ
    (hChart.trans (absolutelyContinuous_of_le restrict_le_self)) c B hB hRadial w hw hSupport
    D hD hPush v hv hBound hOutside ?_
  filter_upwards [hSections, hFinite] with x hx hV
  obtain ⟨V, hVFinite, hVm⟩ := hV
  let : FiniteDimensional ℂ V := hVFinite
  exact fieldChart_finite_weighted_range (fun r => w (x,r)) (Ω := {r | (x,r) ∈ Ω})
    (fun r hr => hSupport (x,r) hr) (fun j r => v j (q (x,r))) hx V hVm

end QG.Scalar.Scattering
