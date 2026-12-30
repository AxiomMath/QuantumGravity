import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPolarization

/-! The literal carrier coefficient retains the packed residual mass on each
complete scalar fiber. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.PhysicalPolygonColumn

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView QG.Scalar.Microscopic.PhysicalPolygonRead
open QG.Scalar.Microscopic.PhysicalPolygonEmbedding QG.Scalar.Microscopic.PhysicalPolygonPolarization
open QG.Canonical.BH.IdleLaw (polygonMeasure)

open private insertSpins_injective fockSections from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
  (A : Chart s μ shape)

private def scalarWeight (odd : Bool) (ξ : Space3) : ℝ :=
  if odd then A.scalarWave ξ ^ 2 else 1

private theorem scalarWeight_nonneg (odd : Bool) (ξ : Space3) :
    0 ≤ scalarWeight A odd ξ := by
  cases odd <;> simp [scalarWeight, sq_nonneg]

private theorem scalarWeight_integrable (odd : Bool) :
    Integrable (scalarWeight A odd) (scalarMeasure odd) := by
  cases odd with
  | false =>
    change Integrable (fun _ : Space3 => (1 : ℝ)) (Measure.dirac (0 : Space3))
    exact integrable_const _
  | true =>
    change Integrable (fun ξ => A.scalarWave ξ ^ 2) volume
    by_contra h
    have hz := integral_undef h
    rw [A.scalarProfile.2.2.2.1] at hz
    exact one_ne_zero hz

private def rowWithScalar (q : PhysicalPolygonRead.Base) (ξ : Space3) : Row :=
  (q.1, q.2.1, q.2.2.1, q.2.2.2, ξ)

private theorem liftRows_preserving [SFinite μ] (odd : Bool) :
    MeasurePreserving (fun p : PhysicalPolygonRead.Base × Space3 => rowWithScalar p.1 p.2)
      ((polygonMeasure μ).prod (scalarMeasure odd)) (rows μ odd) := by
  let ν := scalarMeasure odd
  let : SFinite ν := by
    cases odd <;> dsimp [ν, scalarMeasure] <;> infer_instance
  let M : Measure Space3 := volume
  let E : Measure ℝ := volume
  let Y : Measure Shape41 := volume
  have h₁ := measurePreserving_prodAssoc μ (M.prod (E.prod Y)) ν
  have h₂ := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc M (E.prod Y) ν)
  have h₃ := (MeasurePreserving.id μ).prod
    ((MeasurePreserving.id M).prod (measurePreserving_prodAssoc E Y ν))
  exact h₃.comp (h₂.comp h₁)

theorem scalar_fiber_lintegral (q : PhysicalPolygonRead.Base) (odd : Bool)
    (h : A.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hodd : A.oddShape q.2.2.2 = odd) :
    (∫⁻ ξ in {ξ | rowWithScalar q ξ ∈ A.domain odd},
      ENNReal.ofReal (scalarWeight A odd ξ) ∂scalarMeasure odd) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (scalarWeight_integrable A odd).restrict
    (ae_of_all _ (scalarWeight_nonneg A odd))]
  simpa [scalarWeight, rowWithScalar] using
    congrArg ENNReal.ofReal (scalar_fiber_mass A q.1 q.2.1 q.2.2.1 q.2.2.2 odd h hodd)

variable {c : Constants} {x : Realized c}

theorem polygonCoefficient_spinMass (odd : Bool) (n : ℕ) (z : QG.ScalarModel.BH.IdleLaw.Slot)
    (v : PhysicalPolygonRead.Base → x.H.E) {a : Row} (ha : a ∈ A.domain odd) (k : Shell n) :
    (∑ σ, ENNReal.ofReal (‖polygonCoefficient A c odd n z v σ (a,k)‖^2)) =
      if A.armAt a.shape = arm z then
        ENNReal.ofReal (scalarWeight A odd a.scalar) *
          ∑ j, ENNReal.ofReal (‖x.F.wave n (v (coordinatesOnly a)) k j‖^2)
      else 0 := by
  let insert : (Fin 16 → Axis × Axis) × Spins n → Spins (16 + scalarCount odd + n) :=
    fun p => insertSpins odd p.1 p.2
  let f : Spins (16 + scalarCount odd + n) → ℝ≥0∞ :=
    fun σ => ENNReal.ofReal (‖polygonCoefficient A c odd n z v σ (a,k)‖^2)
  by_cases h : A.armAt a.shape = arm z
  · simp only [h, ↓reduceIte]
    have he : Function.Injective insert := insertSpins_injective odd n
    let e : ((Fin 16 → Axis × Axis) × Spins n) ↪ Spins (16 + scalarCount odd + n) := ⟨insert, he⟩
    have hsum : (∑ p, f (insert p)) = ∑ σ, f σ := by
      change (∑ p, f (e p)) = ∑ σ, f σ
      rw [← Finset.sum_map Finset.univ e f]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro σ _ hm
      have hne (p : (Fin 16 → Axis × Axis) × Spins n) : insert p ≠ σ := by
        intro hp
        apply hm
        exact Finset.mem_map.mpr ⟨p, Finset.mem_univ _, hp⟩
      simp only [f, polygonCoefficient, h, ↓reduceIte]
      simp [hne, insert]
    change ∑ σ, f σ = _
    rw [← hsum, Fintype.sum_prod_type]
    simp only [f, insert, polygonCoefficient_insert, h, ↓reduceIte, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      profile_mass A ha]
    rfl
  · simp [polygonCoefficient, h]


section Mass

variable [SFinite μ]

private theorem lintegral_row_fibers (odd : Bool) (f : Row → ℝ≥0∞)
    (hf : AEMeasurable f ((rows μ odd).restrict (A.domain odd))) :
    (∫⁻ a in A.domain odd, f a ∂rows μ odd) =
      ∫⁻ q, ∫⁻ ξ in {ξ | rowWithScalar q ξ ∈ A.domain odd},
        f (rowWithScalar q ξ) ∂scalarMeasure odd ∂polygonMeasure μ := by
  let : SFinite (scalarMeasure odd) := by
    cases odd <;> unfold scalarMeasure <;> dsimp <;> infer_instance
  let f₀ := (A.domain odd).indicator f
  let g (u : PhysicalPolygonRead.Base × Space3) := f₀ (rowWithScalar u.1 u.2)
  have hp := liftRows_preserving (μ := μ) odd
  have hm : AEMeasurable f₀ (rows μ odd) :=
    (aemeasurable_indicator_iff (A.measurableDomain odd)).mpr hf
  have hg : AEMeasurable g ((polygonMeasure μ).prod (scalarMeasure odd)) :=
    hm.comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  rw [← lintegral_indicator (A.measurableDomain odd)]
  change (∫⁻ a, f₀ a ∂rows μ odd) = _
  have hmap : AEMeasurable f₀
      (Measure.map (fun p : PhysicalPolygonRead.Base × Space3 => rowWithScalar p.1 p.2)
        ((polygonMeasure μ).prod (scalarMeasure odd))) := by
    rwa [hp.map_eq]
  calc
    _ = ∫⁻ u, g u ∂(polygonMeasure μ).prod (scalarMeasure odd) := by
      simpa only [hp.map_eq] using lintegral_map' hmap hp.measurable.aemeasurable
    _ = _ := by
      rw [lintegral_prod g hg]
      apply lintegral_congr
      intro q
      have hset : MeasurableSet {ξ | rowWithScalar q ξ ∈ A.domain odd} :=
        (A.measurableDomain odd).preimage (by unfold rowWithScalar; fun_prop)
      rw [← lintegral_indicator hset]
      apply lintegral_congr
      intro ξ
      simp only [g, f₀, Set.indicator_apply, Set.mem_ofPred_eq]

def residualSpinMass (n : ℕ) (v : PhysicalPolygonRead.Base → x.H.E)
    (q : PhysicalPolygonRead.Base) (k : Shell n) : ℝ≥0∞ :=
  ∑ j, ENNReal.ofReal (‖x.F.wave n (v q) k j‖^2)

private theorem rowWithScalar_coords (q : PhysicalPolygonRead.Base) (ξ : Space3) :
    coordinatesOnly (rowWithScalar q ξ) = q := by
  rcases q with ⟨g,P,ζ,y⟩
  rfl

omit [SFinite μ] in
private theorem coefficient_fiber_lintegral (odd : Bool) (n : ℕ) (z : QG.ScalarModel.BH.IdleLaw.Slot)
    (v : PhysicalPolygonRead.Base → x.H.E) (q : PhysicalPolygonRead.Base) (k : Shell n)
    (hfull : residualSpinMass n v q k ≠ 0 →
      A.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2) :
    (∫⁻ ξ in {ξ | rowWithScalar q ξ ∈ A.domain odd},
      ∑ σ, ENNReal.ofReal
        (‖polygonCoefficient A c odd n z v σ (rowWithScalar q ξ,k)‖^2) ∂scalarMeasure odd) =
      if A.armAt q.2.2.2 = arm z ∧ A.oddShape q.2.2.2 = odd then
        residualSpinMass n v q k else 0 := by
  let E : Set Space3 := {ξ | rowWithScalar q ξ ∈ A.domain odd}
  have he : MeasurableSet E :=
    (A.measurableDomain odd).preimage (by unfold rowWithScalar; fun_prop)
  have hw (ξ : Space3) (hξ : ξ ∈ E) :
      (∑ σ, ENNReal.ofReal
        (‖polygonCoefficient A c odd n z v σ (rowWithScalar q ξ,k)‖^2)) =
      if A.armAt q.2.2.2 = arm z then
        ENNReal.ofReal (scalarWeight A odd ξ) * residualSpinMass n v q k else 0 := by
    have hmass := polygonCoefficient_spinMass A odd n z v hξ k
    rw [rowWithScalar_coords] at hmass
    exact hmass
  have hp : ∀ ξ ∈ E, A.oddShape q.2.2.2 = odd := by
    intro ξ hξ
    exact (A.regular odd _ hξ).2.2.2.1
  rw [lintegral_congr_ae ((ae_restrict_mem he).mono hw)]
  by_cases harm : A.armAt q.2.2.2 = arm z
  · by_cases hodd : A.oddShape q.2.2.2 = odd
    · simp only [harm, hodd, and_self, ↓reduceIte]
      by_cases hz : residualSpinMass n v q k = 0
      · simp [hz]
      · have hfin : residualSpinMass n v q k ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
        rw [lintegral_mul_const' _ _ hfin, scalar_fiber_lintegral A q odd (hfull hz) hodd, one_mul]
    · have hE : E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hξ => hodd (hp _ hξ)
      simp [hE, hodd]
  · simp [harm]


set_option maxHeartbeats 1000000 in
/-- Integrating all spin labels and the retained scalar leg gives the
original residual mass in the corresponding shape-parity branch. -/
theorem polygonCoefficient_branch_lintegral (odd : Bool) (n : ℕ)
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (v : PhysicalPolygonRead.Base → x.H.E)
    (hm : ∀ σ, AEMeasurable (polygonCoefficient A c odd n z v σ) (rowProduct A odd n))
    (hfull : ∀ᵐ q ∂polygonMeasure μ, v q ≠ 0 →
      A.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2) :
    (∑ σ, ∫⁻ p, ENNReal.ofReal (‖polygonCoefficient A c odd n z v σ p‖^2)
      ∂rowProduct A odd n) =
      ∫⁻ k : Shell n, ∫⁻ q,
        if A.armAt q.2.2.2 = arm z ∧ A.oddShape q.2.2.2 = odd then
          residualSpinMass n v q k else 0 ∂polygonMeasure μ := by
  let : SFinite (scalarMeasure odd) := by
    cases odd <;> unfold scalarMeasure <;> dsimp <;> infer_instance
  let : SFinite (rows μ odd) := by unfold rows; infer_instance
  let ρ := (rows μ odd).restrict (A.domain odd)
  let ν : Measure (Shell n) := volume
  let F (σ : Spins (16 + scalarCount odd + n)) (p : Row × Shell n) :=
    ENNReal.ofReal (‖polygonCoefficient A c odd n z v σ p‖^2)
  let f (p : Row × Shell n) := ∑ σ, F σ p
  have hF (σ) : AEMeasurable (F σ) (ρ.prod ν) :=
    ((hm σ).norm.pow_const 2).ennreal_ofReal
  have hf : AEMeasurable f (ρ.prod ν) :=
    Finset.aemeasurable_fun_sum _ (fun σ _ => hF σ)
  change (∑ σ, ∫⁻ p, F σ p ∂ρ.prod ν) = _
  have hsum : (∫⁻ p, f p ∂ρ.prod ν) = ∑ σ, ∫⁻ p, F σ p ∂ρ.prod ν :=
    lintegral_finsetSum' _ (fun σ _ => hF σ)
  rw [← hsum, lintegral_prod_symm f hf]
  apply lintegral_congr_ae
  have hswap : MeasurePreserving Prod.swap (ν.prod ρ) (ρ.prod ν) :=
    Measure.measurePreserving_swap
  have hcurry : ∀ᵐ k ∂ν, ∀ᵐ a ∂ρ, f (a,k) = hf.mk f (a,k) := by
    have ha : ∀ᵐ p ∂ν.prod ρ, f p.swap = hf.mk f p.swap :=
      hswap.quasiMeasurePreserving.ae (p := fun p => f p = hf.mk f p) hf.ae_eq_mk
    exact Measure.ae_ae_of_ae_prod ha
  have hzero : x.F.wave n (0 : x.H.E) =ᵐ[volume] 0 := by
    simpa only [zero_smul, fockSections] using (fockSections x).wave_smul n (0 : ℂ) (0 : x.H.E)
  filter_upwards [hcurry, hzero] with k hk hz
  have hfk : AEMeasurable (fun a => f (a,k)) ((rows μ odd).restrict (A.domain odd)) :=
    ((hf.measurable_mk.comp (by fun_prop : Measurable (fun a : Row => (a,k)))).aemeasurable).congr (EventuallyEq.symm hk)
  rw [lintegral_row_fibers A odd _ hfk]
  apply lintegral_congr_ae
  filter_upwards [hfull] with q hq
  apply coefficient_fiber_lintegral
  intro hne
  apply hq
  intro hv
  apply hne
  simp [residualSpinMass, hv, hz]

end Mass

end QG.Scalar.Microscopic.PhysicalPolygonColumn
