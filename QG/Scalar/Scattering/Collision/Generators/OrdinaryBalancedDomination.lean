import QG.Scalar.Scattering.Collision.Generators.OrdinaryBalancedSchur

/-! A fixed integrable packet dominator for a family with a balanced bound. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Boson.Removal

variable {c : Constants} {x : Realized c}

private theorem integrable_modes_slice {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    {n : ℕ} {f : Modes n × Z → ℂ} (hf : Integrable f ((dm n).prod μ)) (b : Spins n) :
    Integrable (fun z : Shell n × Z => f ((z.1,b),z.2)) ((volume : Measure (Shell n)).prod μ) := by
  let V := (volume : Measure (Shell n))
  let B := (Measure.count : Measure (Spins n))
  let e : (Spins n × (Shell n × Z)) ≃ᵐ (Modes n × Z) :=
    (MeasurableEquiv.prodAssoc.symm).trans
      ((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl Z))
  have he : MeasurePreserving e (B.prod (V.prod μ)) ((dm n).prod μ) :=
    (Measure.measurePreserving_swap.prod (MeasurePreserving.id μ)).comp
      (measurePreserving_prodAssoc B V μ).symm
  have hfe := (he.integrable_comp hf.aestronglyMeasurable).mpr hf
  exact Measure.ae_count_iff.mp ((integrable_prod_iff hfe.aestronglyMeasurable).mp hfe).1 b

def activeMassDominator (a b : ℕ) (B : ℝ) (p : Shell (2+a)) : ℝ :=
  let m := invariantMass (total p)
  if 0 < m then B / m^(a+b) else 0

private theorem activeMassDominator_nonneg (a b : ℕ) {B : ℝ} (hB : 0 ≤ B) (p : Shell (2+a)) :
    0 ≤ activeMassDominator a b B p := by
  unfold activeMassDominator
  dsimp only
  split <;> positivity

private theorem measurable_activeMassDominator (a b : ℕ) (B : ℝ) :
    Measurable (activeMassDominator a b B) := by
  have hm : Measurable (fun p : Shell (2+a) => invariantMass (total p)) := by
    unfold invariantMass total nullVec minkowski
    fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const hm)
    (measurable_const.div (hm.pow_const _)) measurable_const

/-- One balanced pointwise majorant supplies a common integrable dominator,
including for a family with arbitrarily many parameter values. -/
theorem exists_contraction_dominator_of_balanced_pointwise {I : Type*}
    (p : Packets x) (a b n : ℕ) (u v : x.H.E) {D B : ℝ} (hD : 0 ≤ D)
    (hu : boundedEnergy x D u) (hv : boundedEnergy x D v) (hB : 0 ≤ B) (β : Spins n)
    (M K : I → KernelRS (2+a) (2+b))
    (hK : ∀ e i j, Measurable (fun z : Shell (2+a) × Shell (2+b) => K e z.1 z.2 i j))
    (hMK : ∀ᵐ z ∂p.measure (2+a) (2+b), ∀ e i j, M e z.1 z.2 i j =
      K e z.1 z.2 i j * (Real.sqrt (activeEnergyProduct z.1) * Real.sqrt (activeEnergyProduct z.2) : ℝ))
    (hpoint : ∀ e i j q₁ q₂, total q₁ = total q₂ →
      ‖K e q₁ q₂ i j‖ ≤ activeMassDominator a b B q₁) :
    let μ := (volume : Measure (Shell n)).prod (p.measure (2+a) (2+b))
    let F := fun e (z : Shell n × (Shell (2+a) × Shell (2+b))) =>
      contraction (M e) (spectator x u z.1 β) (spectator x v z.1 β) z.2
    ∃ G : Shell n × (Shell (2+a) × Shell (2+b)) → ℝ,
      Integrable G μ ∧ (∀ e, AEStronglyMeasurable (F e) μ) ∧ ∀ᵐ z ∂μ, ∀ e, ‖F e z‖ ≤ G z := by
  intro μ F
  let ρ := p.measure (2+a) (2+b)
  have : SigmaFinite ρ := conservation_sigmaFinite (p.coarea _ _ (by omega) (by omega))
  let K₀ : KernelRS (2+a) (2+b) := fun q _ _ _ => (activeMassDominator a b B q : ℝ)
  let M₀ : KernelRS (2+a) (2+b) := fun q₁ q₂ i j => K₀ q₁ q₂ i j *
    (Real.sqrt (activeEnergyProduct q₁) * Real.sqrt (activeEnergyProduct q₂) : ℝ)
  have hW (q : Shell (2+a)) :
      activeMassDominator a b B q * (invariantMass (total q))^(a+b) ≤ B := by
    unfold activeMassDominator
    dsimp only
    split
    next hm => rw [div_mul_cancel₀ _ (pow_ne_zero _ hm.ne')]
    next => simpa only [zero_mul] using hB
  have hK₀ (i j) : Measurable (fun z : Shell (2+a) × Shell (2+b) => K₀ z.1 z.2 i j) :=
    Complex.measurable_ofReal.comp ((measurable_activeMassDominator a b B).comp measurable_fst)
  have hbound (T U : KernelRS (2+a) (2+b)) (i j)
      (hT : Measurable (fun z : Shell (2+a) × Shell (2+b) => U z.1 z.2 i j))
      (hTU : ∀ᵐ z ∂ρ, T z.1 z.2 i j =
        U z.1 z.2 i j * (Real.sqrt (activeEnergyProduct z.1) * Real.sqrt (activeEnergyProduct z.2) : ℝ))
      (hTU' : ∀ q₁ q₂, total q₁ = total q₂ → ‖U q₁ q₂ i j‖ ≤ activeMassDominator a b B q₁) :
      Integrable (fun z : Shell n × (Shell (2+a) × Shell (2+b)) =>
        ordinaryPacketEntry T u v i j ((z.1, β), z.2)) μ := by
    have hmaj := activeWeightedMarginals_of_balanced_pointwise p a b U i j hT hB (fun q₁ q₂ hq =>
      (mul_le_mul_of_nonneg_right (hTU' q₁ q₂ hq) (pow_nonneg (Real.sqrt_nonneg _) _)).trans (hW q₁))
    have htop (k : ℕ) : ENNReal.ofReal B * occupationRestMeasure k univ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    exact integrable_modes_slice
      (activeWeighted_packetEntry_bound p (by omega) (by omega) T U u v hD hu hv i j hT hTU
        (ordinaryMassBalance a b) (measurable_ordinaryMassBalance a b)
        (positive_ordinaryMassBalance a b) (htop b) (htop a) hmaj).1 β
  let G (z : Shell n × (Shell (2+a) × Shell (2+b))) : ℝ :=
    ∑ i : Spins (2+a), ∑ j : Spins (2+b), ‖ordinaryPacketEntry M₀ u v i j ((z.1,β),z.2)‖
  have hi₀ (i j) := hbound M₀ K₀ i j (hK₀ i j) (Eventually.of_forall fun _ => rfl)
    (fun q₁ _ _ => by
      simp only [K₀, Complex.norm_real, Real.norm_of_nonneg (activeMassDominator_nonneg a b hB q₁), le_rfl])
  have hG : Integrable G μ :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hi₀ i j).norm))
  refine ⟨G, hG, fun e => ?_, ?_⟩
  · exact (integrable_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => hbound (M e) (K e) i j (hK e i j) (hMK.mono fun _ hz => hz e i j)
        (hpoint e i j)))).aestronglyMeasurable
  have hCon := (p.coarea (2+a) (2+b) (by omega) (by omega)).1
  have hZ : ∀ᵐ z ∂μ, total z.2.1 = total z.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae (hCon.mono fun _ hz => hz.2.2)
  have hSnd : Measure.QuasiMeasurePreserving Prod.snd μ ρ := Measure.quasiMeasurePreserving_snd
  have hEq := hSnd.ae hMK
  filter_upwards [hZ, hEq] with z hz hEqz e
  unfold F contraction G
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  simp only [ordinaryPacketEntry, norm_mul, hEqz e i j, M₀, K₀, Complex.norm_real,
    Real.norm_of_nonneg (activeMassDominator_nonneg a b hB z.2.1)]
  gcongr
  exact hpoint e i j _ _ hz

end QG.Scalar.Scattering
