import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMeasurableField

/-! Closedness of the classes that share a fixed pointwise multiplier and observation. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical ENNReal Topology

namespace QG.Scalar.Binding.MovingMarkerClosed

variable {A B : Type*} [MeasurableSpace A] (μ : Measure A) (W : A → ℂ) (obs : A → B)

/-- A representative of the coefficient factors through the observation after
removing the prescribed multiplier. -/
def Factors (g : A → ℂ) : Prop :=
  ∃ f : B → ℂ, g =ᵐ[μ] fun x => W x * f (obs x)

/-- The complex submodule of (L^2) classes with the prescribed factor. -/
def factorSubmodule : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {g | Factors μ W obs g}
  zero_mem' := by
    exact ⟨fun _ => 0, (Lp.coeFn_zero ℂ 2 μ).trans
      (ae_of_all _ fun x => (mul_zero (W x)).symm)⟩
  add_mem' := by
    rintro g h ⟨f, hf⟩ ⟨p, hp⟩
    refine ⟨fun b => f b + p b, ?_⟩
    filter_upwards [Lp.coeFn_add g h, hf, hp] with x hgh hfx hpx
    change (g + h : Lp ℂ 2 μ) x = W x * (f (obs x) + p (obs x))
    rw [hgh, Pi.add_apply, hfx, hpx, mul_add]
  smul_mem' := by
    rintro a g ⟨f, hf⟩
    refine ⟨fun b => a * f b, ?_⟩
    filter_upwards [Lp.coeFn_smul a g, hf] with x hag hfx
    change (a • g : Lp ℂ 2 μ) x = W x * (a * f (obs x))
    rw [hag, Pi.smul_apply, hfx]
    exact mul_left_comm _ _ _

@[simp] theorem mem_factorSubmodule {g : Lp ℂ 2 μ} :
    g ∈ factorSubmodule μ W obs ↔ Factors μ W obs g := Iff.rfl

/-- Almost-everywhere pointwise limits preserve the fixed factor. The
coefficient at an observed value is the unique limit of its coefficient sequence
when that sequence converges. -/
theorem factors_of_ae_tendsto {g : ℕ → A → ℂ} {v : A → ℂ}
    (hg : ∀ j, Factors μ W obs (g j))
    (hv : ∀ᵐ x ∂μ, Tendsto (fun j => g j x) atTop (𝓝 (v x))) :
    Factors μ W obs v := by
  choose f hf using hg
  let F (b : B) : ℂ :=
    if h : ∃ z : ℂ, Tendsto (fun j => f j b) atTop (𝓝 z) then h.choose else 0
  refine ⟨F, ?_⟩
  filter_upwards [ae_all_iff.mpr hf, hv] with x hx ht
  by_cases hw : W x = 0
  · have hz (j : ℕ) : g j x = 0 := by rw [hx j, hw, zero_mul]
    have hzlim : Tendsto (fun j => g j x) atTop (𝓝 (0 : ℂ)) := by
      simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    simp only [hw, zero_mul]
    exact tendsto_nhds_unique ht hzlim
  · have hlimit : Tendsto (fun j => f j (obs x)) atTop (𝓝 ((W x)⁻¹ * v x)) := by
      have hc : Tendsto (fun _ : ℕ => (W x)⁻¹) atTop (𝓝 ((W x)⁻¹)) := tendsto_const_nhds
      have ht' := hc.mul ht
      convert ht' using 1
      funext j
      rw [hx j, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]
    have hExists : ∃ z : ℂ, Tendsto (fun j => f j (obs x)) atTop (𝓝 z) :=
      ⟨(W x)⁻¹ * v x, hlimit⟩
    have he := tendsto_nhds_unique hlimit hExists.choose_spec
    change v x = W x * (if h : ∃ z : ℂ, Tendsto (fun j => f j (obs x)) atTop (𝓝 z)
      then h.choose else 0)
    rw [dite_eq_left hExists, ← he, ← mul_assoc, mul_inv_cancel₀ hw, one_mul]

/-- A sequence of factored (L^2) classes retains the same observation and
multiplier in its norm limit. -/
theorem factors_of_tendsto {g : ℕ → Lp ℂ 2 μ} {v : Lp ℂ 2 μ}
    (hg : ∀ j, Factors μ W obs (g j)) (hv : Tendsto g atTop (𝓝 v)) :
    Factors μ W obs v := by
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  exact factors_of_ae_tendsto μ W obs (fun j => hg (φ j)) hφ

/-- The fixed-factor submodule is closed in the (L^2) norm. -/
theorem isClosed_factorSubmodule : IsClosed (factorSubmodule μ W obs : Set (Lp ℂ 2 μ)) := by
  apply isClosed_of_closure_subset
  intro v hv
  obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.mp hv
  exact factors_of_tendsto μ W obs hg hlim

/-- Pasting pre-existing factors preserves the factor if the selection depends
only on the observation wherever the multiplier is nonzero. -/
theorem factors_select {ι : Type*} [Countable ι] (g : ι → A → ℂ)
    (hg : ∀ i, Factors μ W obs (g i)) (select : A → ι) (observe : B → ι)
    (hselect : ∀ᵐ x ∂μ, W x ≠ 0 → select x = observe (obs x)) :
    Factors μ W obs (fun x => g (select x) x) := by
  choose f hf using hg
  refine ⟨fun b => f (observe b) b, ?_⟩
  filter_upwards [ae_all_iff.mpr hf, hselect] with x hx hsel
  by_cases hw : W x = 0
  · simpa only [hw, zero_mul] using hx (select x)
  · simpa only [hsel hw] using hx (select x)

/-- Factoring depends only on the almost-everywhere class. -/
theorem factors_congr {g h : A → ℂ} (hgh : g =ᵐ[μ] h) (hh : Factors μ W obs h) :
    Factors μ W obs g := by
  obtain ⟨f, hf⟩ := hh
  exact ⟨f, hgh.trans hf⟩

section Indicator

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace X]
  {ν : Measure X} {s : Set X}

/-- The fixed finite-measure indicator, linear and continuous in its value. -/
private def indicatorMap (hs : MeasurableSet s) (hν : ν s ≠ ∞) : E →L[ℂ] Lp E 2 ν := by
  let T : E →ₗ[ℂ] Lp E 2 ν :=
    { toFun := indicatorConstLp 2 hs hν
      map_add' := fun _ _ => indicatorConstLp_add.symm
      map_smul' := fun a v => by
        apply Lp.ext
        filter_upwards [indicatorConstLp_coeFn (hs := hs) (hμs := hν) (c := a • v) (p := 2),
          Lp.coeFn_smul a (indicatorConstLp 2 hs hν v),
          indicatorConstLp_coeFn (hs := hs) (hμs := hν) (c := v) (p := 2)] with x hx hy hz
        rw [hx, RingHom.id_apply, hy, Pi.smul_apply, hz]
        by_cases h : x ∈ s <;> simp [h] }
  exact T.mkContinuous (ν.real s ^ (1 / (2 : ℝ))) fun v => by
    change ‖indicatorConstLp 2 hs hν v‖ ≤ ν.real s ^ (1 / (2 : ℝ)) * ‖v‖
    simpa only [ENNReal.toReal_ofNat, mul_comm] using
      (norm_indicatorConstLp_le (p := 2) (hs := hs) (hμs := hν) (c := v))

/-- For a continuous linear map on Bochner (L^2), testing the factor on
finite-measure indicators with values among dense complex generators suffices. -/
theorem factors_of_indicator_generators (L : Lp E 2 ν →L[ℂ] Lp ℂ 2 μ)
    (generators : Set E) (hgen : Dense (Submodule.span ℂ generators : Set E))
    (hL : ∀ v ∈ generators, ∀ {s : Set X} (hs : MeasurableSet s) (hν : ν s ≠ ∞),
      Factors μ W obs (L (indicatorConstLp 2 hs hν v))) (u : Lp E 2 ν) :
    Factors μ W obs (L u) := by
  let G := (factorSubmodule μ W obs).comap L.toLinearMap
  have hG : IsClosed (G : Set (Lp E 2 ν)) :=
    (isClosed_factorSubmodule μ W obs).preimage L.continuous
  change u ∈ G
  refine Lp.induction (by simp) (fun v => v ∈ G) ?_ ?_ hG u
  · intro v s hs hν
    let T := indicatorMap (E := E) hs hν.ne
    let V := G.comap T.toLinearMap
    have hV : IsClosed (V : Set E) := hG.preimage T.continuous
    have hspan : Submodule.span ℂ generators ≤ V :=
      Submodule.span_le.mpr fun w hw => hL w hw hs hν.ne
    have hv : v ∈ V := closure_minimal hspan hV (hgen v)
    exact hv
  · intro f g hf hg _ hF hH
    exact G.add_mem hF hH

end Indicator

private theorem factors_indicator {X : Type*} {g : A → ℂ} (hg : Factors μ W obs g)
    (base : A → X) (observedBase : B → X)
    (hbase : ∀ᵐ x ∂μ, W x ≠ 0 → base x = observedBase (obs x)) (s : Set X) :
    Factors μ W obs (fun x => if base x ∈ s then g x else 0) := by
  obtain ⟨f, hf⟩ := hg
  refine ⟨fun b => if observedBase b ∈ s then f b else 0, ?_⟩
  filter_upwards [hf, hbase] with x hx hb
  by_cases hw : W x = 0
  · simp [hx, hw]
  · rw [hb hw]
    split <;> simp [hx]

section Field

open QG.ScalarModel HardFibreProduct

private abbrev Base := ℝ × Space3

variable {c : Constants} {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The factor passes from the dense generators through the full graph read
and any continuous chart substitution with the stated representative formula. -/
theorem factors_fieldRead (H : HardFibreDensity.Patch c n)
    (K : ∀ z : Base, E →L[ℂ] Lp ℂ 2 (fibreMeasure H z)) (hK : ∀ z, ‖K z‖ ≤ 1)
    (generators : Set E) (hgen : Dense (Submodule.span ℂ generators : Set E))
    (R : generators → Base × OrderedOccupation n → ℂ) (hR : ∀ v, Measurable (R v))
    (hRK : ∀ v : generators, MovingMeasurableField.Reads H K (fun _ => (v : E)) (R v))
    (T : Lp ℂ 2 (fieldMeasure H) →L[ℂ] Lp ℂ 2 μ)
    (chart : A → Base × OrderedOccupation n) (hchart : Measure.QuasiMeasurePreserving chart μ (fieldMeasure H))
    (multiplier : A → ℂ) (hT : ∀ g, (T g : A → ℂ) =ᵐ[μ] fun x => multiplier x * g (chart x))
    (observedBase : B → Base)
    (hbase : ∀ᵐ x ∂μ, W x ≠ 0 → (chart x).1 = observedBase (obs x))
    (hFactor : ∀ v : generators, Factors μ W obs (fun x => multiplier x * R v (chart x)))
    (u : Lp E 2 (volume : Measure Base)) :
    Factors μ W obs (T (MovingMeasurableField.read H K hK generators hgen R hR hRK u)) := by
  let read := MovingMeasurableField.read H K hK generators hgen R hR hRK
  apply factors_of_indicator_generators μ W obs (T.comp read) generators hgen ?_ u
  intro v hv s hs hν
  let I : Lp E 2 (volume : Measure Base) := indicatorConstLp 2 hs hν v
  let G (ze : Base × OrderedOccupation n) : ℂ := if ze.1 ∈ s then R ⟨v,hv⟩ ze else 0
  have hG : Measurable G := Measurable.ite (hs.preimage measurable_fst) (hR ⟨v,hv⟩) measurable_const
  have hGI : MovingMeasurableField.Reads H K I G := by
    have hI : I =ᵐ[(volume : Measure Base)] s.indicator (fun _ => v) := indicatorConstLp_coeFn
    filter_upwards [hI, hRK ⟨v,hv⟩] with z hz hRz
    by_cases hz' : z ∈ s
    · rw [hz, indicator_of_mem hz']
      simpa only [G, ite_eq_left hz'] using hRz
    · rw [hz, indicator_of_notMem hz', map_zero]
      have hzero : ((0 : Lp ℂ 2 (fibreMeasure H z)) : OrderedOccupation n → ℂ)
          =ᵐ[fibreMeasure H z] 0 := Lp.coeFn_zero ℂ 2 _
      simp only [G, ite_eq_right hz']
      change (0 : OrderedOccupation n → ℂ) =ᵐ[fibreMeasure H z] _
      exact hzero.symm
  have hRead := MovingMeasurableField.read_reads H K hK generators hgen R hR hRK I
  have hEq : (read I : Base × OrderedOccupation n → ℂ) =ᵐ[fieldMeasure H] G := by
    apply MovingMeasurableField.ae_field_of_ae_fibre H
      (measurableSet_eq_fun (Lp.stronglyMeasurable (read I)).measurable hG)
    filter_upwards [hRead, hGI] with z hz hGz
    exact Filter.EventuallyEq.trans hz hGz.symm
  have hChartEq : (T (read I) : A → ℂ) =ᵐ[μ] fun x =>
      if (chart x).1 ∈ s then multiplier x * R ⟨v,hv⟩ (chart x) else 0 := by
    have hComp : ∀ᵐ x ∂μ, read I (chart x) = G (chart x) := hchart.ae hEq
    filter_upwards [hT (read I), hComp] with x hx hx'
    rw [hx, hx']
    by_cases h : (chart x).1 ∈ s <;> simp [G, h]
  exact factors_congr μ W obs hChartEq
    (factors_indicator μ W obs (hFactor ⟨v,hv⟩) (fun x => (chart x).1) observedBase hbase s)

end Field

end QG.Scalar.Binding.MovingMarkerClosed
