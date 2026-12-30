import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingGraphRead
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOccupationAssembly

/-! Linear ordered momentum coefficients for a global moving-wave L² class. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Canonical.ReserveFibre
open scoped Classical ENNReal

namespace QG.Scalar.Binding.MovingOrderedCoefficients

open HardFibreProduct
open MovingBlockSymmetrization (OccupationCoefficients occupationMass occupationMass_nonneg)
open MovingCellCoefficients (linearRepresentative linearRepresentative_ae)
open private branch branch_measurableEmbedding occupationMeasure_eq from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
open private enorm_Lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

/-- The physical Lebesgue law on one travelling/filling occupation and spin branch. -/
def branchMeasure (n : ℕ) (i j : WaveIndex) : Measure (Shell i.1 × Shell (n + 1) × Shell j.1) :=
  (waveMeasure i).prod ((volume : Measure (Shell (n + 1))).prod (waveMeasure j))

/-- Insert a pair of fixed occupation and spin labels into the ordered shell. -/
def orderedBranch (n : ℕ) (i j : WaveIndex) :
    Shell i.1 × Shell (n + 1) × Shell j.1 → OrderedOccupation n :=
  Prod.map (branch i) (Prod.map id (branch j))

theorem orderedBranch_measurableEmbedding (n : ℕ) (i j : WaveIndex) :
    MeasurableEmbedding (orderedBranch n i j) :=
  (branch_measurableEmbedding i).prodMap (MeasurableEmbedding.id.prodMap (branch_measurableEmbedding j))

private theorem orderedMeasure_eq (n : ℕ) :
    orderedMeasure n = Measure.sum (fun e : WaveIndex × WaveIndex =>
      Measure.map (orderedBranch n e.1 e.2) (branchMeasure n e.1 e.2)) := by
  have : ∀ i : WaveIndex, SFinite (waveMeasure i) := fun i => by
    change SFinite (volume : Measure (Shell i.1))
    infer_instance
  have : ∀ i : WaveIndex, SFinite (Measure.map (branch i) (waveMeasure i)) :=
    fun i => inferInstance
  have : ∀ i : WaveIndex, SFinite ((volume : Measure (Shell (n + 1))).prod
      (Measure.map (branch i) (waveMeasure i))) := fun i => inferInstance
  rw [orderedMeasure, occupationMeasure_eq, Measure.prod_sum_right, Measure.prod_sum]
  congr 1
  funext e
  have he (j : WaveIndex) :
      (volume : Measure (Shell (n + 1))).prod (Measure.map (branch j) (waveMeasure j)) =
        Measure.map (Prod.map id (branch j)) (volume.prod (waveMeasure j)) := by
    simpa only [Measure.map_id] using Measure.map_prod_map (volume : Measure (Shell (n + 1)))
      (waveMeasure j) measurable_id (branch_measurableEmbedding j).measurable
  rw [he, Measure.map_prod_map _ _ (branch_measurableEmbedding e.1).measurable
    (measurable_id.prodMap (branch_measurableEmbedding e.2).measurable)]
  rfl

/-- Almost-everywhere assertions in the full ordered law are equivalent to
their physical Lebesgue assertions in every fixed spin and occupation. -/
theorem ae_ascending_iff {n : ℕ} {P : OrderedOccupation n → Prop} :
    (∀ᵐ e ∂orderedMeasure n, P e) ↔
      ∀ i j : WaveIndex, ∀ᵐ k ∂branchMeasure n i j, P (orderedBranch n i j k) := by
  rw [orderedMeasure_eq, Measure.ae_sum_iff]
  rw [Prod.forall]
  exact forall_congr' fun i => forall_congr' fun j =>
    (orderedBranch_measurableEmbedding n i j).ae_map_iff

def coefficients (n : ℕ) : Lp ℂ 2 (orderedMeasure n) →ₗ[ℂ] OccupationCoefficients (n + 1) where
  toFun f k l p t s := linearRepresentative (orderedMeasure n) f (orderedBranch n ⟨k,t⟩ ⟨l,s⟩ p)
  map_add' f g := by
    funext k l p t s
    exact congrFun (map_add (linearRepresentative (orderedMeasure n)) f g) _
  map_smul' a f := by
    funext k l p t s
    exact congrFun (map_smul (linearRepresentative (orderedMeasure n)) a f) _

theorem coefficients_ae {n : ℕ} (f : Lp ℂ 2 (orderedMeasure n)) {k l : ℕ} (t : Spins k) (s : Spins l) :
    (fun p => coefficients n f k l p t s) =ᵐ[branchMeasure n ⟨k,t⟩ ⟨l,s⟩]
      fun p => f (orderedBranch n ⟨k,t⟩ ⟨l,s⟩ p) :=
  ae_ascending_iff.mp (linearRepresentative_ae f) ⟨k,t⟩ ⟨l,s⟩

theorem coefficients_ae_of {n : ℕ} {f : Lp ℂ 2 (orderedMeasure n)} {g : OrderedOccupation n → ℂ}
    (hg : (f : OrderedOccupation n → ℂ) =ᵐ[orderedMeasure n] g) {k l : ℕ} (t : Spins k) (s : Spins l) :
    (fun p => coefficients n f k l p t s) =ᵐ[branchMeasure n ⟨k,t⟩ ⟨l,s⟩]
      fun p => g (orderedBranch n ⟨k,t⟩ ⟨l,s⟩ p) :=
  (coefficients_ae f t s).trans (ae_ascending_iff.mp hg ⟨k,t⟩ ⟨l,s⟩)

private theorem branchMeasure_map_le (n : ℕ) (i j : WaveIndex) :
    Measure.map (orderedBranch n i j) (branchMeasure n i j) ≤ orderedMeasure n := by
  rw [orderedMeasure_eq]
  exact Measure.le_sum (fun e : WaveIndex × WaveIndex =>
    Measure.map (orderedBranch n e.1 e.2) (branchMeasure n e.1 e.2)) (i,j)

theorem coefficients_memLp {n : ℕ} (f : Lp ℂ 2 (orderedMeasure n)) {k l : ℕ} (t : Spins k) (s : Spins l) :
    MemLp (fun p => coefficients n f k l p t s) 2 (branchMeasure n ⟨k,t⟩ ⟨l,s⟩) :=
  (((Lp.memLp f).mono_measure (branchMeasure_map_le n ⟨k,t⟩ ⟨l,s⟩)).comp_of_map
    (orderedBranch_measurableEmbedding n ⟨k,t⟩ ⟨l,s⟩).measurable.aemeasurable).ae_eq
    (coefficients_ae f t s).symm

private def branchPair : (Σ q : ℕ × ℕ, Spins q.1 × Spins q.2) ≃ WaveIndex × WaveIndex where
  toFun q := (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩)
  invFun e := ⟨(e.1.1,e.2.1), (e.1.2,e.2.2)⟩
  left_inv := by rintro ⟨⟨k,l⟩,t,s⟩; rfl
  right_inv := by rintro ⟨⟨k,t⟩,l,s⟩; rfl

private theorem occupationMass_ofReal {n : ℕ} (f : Lp ℂ 2 (orderedMeasure n)) (q : ℕ × ℕ) :
    ENNReal.ofReal (occupationMass (coefficients n f) q) =
      ∑ t : Spins q.1, ∑ s : Spins q.2,
        ∫⁻ p, ‖f (orderedBranch n ⟨q.1,t⟩ ⟨q.2,s⟩ p)‖ₑ ^ (2 : ℕ)
          ∂branchMeasure n ⟨q.1,t⟩ ⟨q.2,s⟩ := by
  let μ : Measure (Shell q.1 × Shell (n + 1) × Shell q.2) :=
    (volume : Measure (Shell q.1)).prod ((volume : Measure (Shell (n + 1))).prod volume)
  have hf (t : Spins q.1) (s : Spins q.2) :
      Integrable (fun p => ‖coefficients n f q.1 q.2 p t s‖ ^ (2 : ℕ)) μ :=
    (coefficients_memLp f t s).integrable_norm_pow (by decide)
  change ENNReal.ofReal (∫ p, ∑ t : Spins q.1, ∑ s : Spins q.2,
    ‖coefficients n f q.1 q.2 p t s‖ ^ (2 : ℕ) ∂μ) = _
  rw [integral_finsetSum _ (fun t _ => integrable_finsetSum _ (fun s _ => hf t s))]
  simp_rw [integral_finsetSum _ (fun s _ => hf _ s)]
  rw [ENNReal.ofReal_sum_of_nonneg (fun t _ =>
    Finset.sum_nonneg fun s _ => integral_nonneg fun _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => integral_nonneg fun _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hf t s) (Eventually.of_forall fun _ => sq_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [coefficients_ae f t s] with p hp
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hp]

theorem coefficients_mass_hasSum {n : ℕ} (f : Lp ℂ 2 (orderedMeasure n)) :
    HasSum (occupationMass (coefficients n f)) (‖f‖ ^ 2) := by
  let integrand (e : OrderedOccupation n) := ‖f e‖ₑ ^ (2 : ℕ)
  have he : ‖f‖ₑ ^ (2 : ℕ) =
      ∑' q : ℕ × ℕ, ENNReal.ofReal (occupationMass (coefficients n f) q) := by
    calc
      ‖f‖ₑ ^ (2 : ℕ) = ∫⁻ e, integrand e ∂orderedMeasure n := enorm_Lp_sq f
      _ = ∫⁻ e, integrand e ∂Measure.sum (fun q : WaveIndex × WaveIndex =>
            Measure.map (orderedBranch n q.1 q.2) (branchMeasure n q.1 q.2)) :=
        congrArg (fun μ => ∫⁻ e, integrand e ∂μ) (orderedMeasure_eq n)
      _ = ∑' q : WaveIndex × WaveIndex,
            ∫⁻ p, integrand (orderedBranch n q.1 q.2 p) ∂branchMeasure n q.1 q.2 := by
        rw [lintegral_sum_measure]
        exact tsum_congr fun q => (orderedBranch_measurableEmbedding n q.1 q.2).lintegral_map integrand
      _ = _ := by
        rw [← branchPair.tsum_eq, ENNReal.tsum_sigma']
        refine tsum_congr fun q => ?_
        rw [tsum_fintype, Fintype.sum_prod_type, occupationMass_ofReal]
        rfl
  have hsum := ENNReal.hasSum_toReal (f := fun q => ENNReal.ofReal (occupationMass (coefficients n f) q))
    (by rw [← he]; finiteness)
  rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), ← he,
    ENNReal.toReal_pow, toReal_enorm] at hsum
  simpa only [ENNReal.toReal_ofReal (occupationMass_nonneg (coefficients n f) _)] using hsum

section Source

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {n : ℕ}

/-- Ordered coefficients of any complex linear physical-wave map. -/
def extract (R : E →ₗ[ℂ] Lp ℂ 2 (orderedMeasure n)) : E →ₗ[ℂ] OccupationCoefficients (n + 1) :=
  (coefficients n).comp R

theorem extract_ae (R : E →ₗ[ℂ] Lp ℂ 2 (orderedMeasure n)) (u : E)
    {k l : ℕ} (t : Spins k) (s : Spins l) :
    (fun p => extract R u k l p t s) =ᵐ[branchMeasure n ⟨k,t⟩ ⟨l,s⟩]
      fun p => R u (orderedBranch n ⟨k,t⟩ ⟨l,s⟩ p) :=
  coefficients_ae (R u) t s

theorem extract_ae_of (R : E →ₗ[ℂ] Lp ℂ 2 (orderedMeasure n)) (u : E) {g : OrderedOccupation n → ℂ}
    (hg : ((R u : Lp ℂ 2 (orderedMeasure n)) : OrderedOccupation n → ℂ) =ᵐ[orderedMeasure n] g)
    {k l : ℕ} (t : Spins k) (s : Spins l) :
    (fun p => extract R u k l p t s) =ᵐ[branchMeasure n ⟨k,t⟩ ⟨l,s⟩]
      fun p => g (orderedBranch n ⟨k,t⟩ ⟨l,s⟩ p) :=
  coefficients_ae_of hg t s

theorem extract_memLp (R : E →ₗ[ℂ] Lp ℂ 2 (orderedMeasure n)) (u : E)
    {k l : ℕ} (t : Spins k) (s : Spins l) :
    MemLp (fun p => extract R u k l p t s) 2 (branchMeasure n ⟨k,t⟩ ⟨l,s⟩) :=
  coefficients_memLp (R u) t s

theorem extract_mass_hasSum (R : E →ₗ[ℂ] Lp ℂ 2 (orderedMeasure n)) (u : E) :
    HasSum (occupationMass (extract R u)) (‖R u‖ ^ 2) :=
  coefficients_mass_hasSum (R u)

end Source

end QG.Scalar.Binding.MovingOrderedCoefficients
