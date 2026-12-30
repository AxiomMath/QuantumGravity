import QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalCellTransport

/-! The supplied raw source columns in the original Cartesian Hilbert fibres. -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace QG.Scalar.Binding
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical Canonical.CellFrame Canonical.LogMass Canonical.RadialDelay
open BindingSourceBundle (InternalFibre MomentumBundle OccupationFibre)

open private trialNormalization from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
open private sourceCellProjection_vacuumCommute
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalCellTransport

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev ColumnL2 (a : CellFrame.Fibre) : Prop :=
  (∀ n s, MemLp (fun q => a n q s) 2 volume) ∧ Summable (fun n => fibrePair a a n)

private def occupationColumn (a : CellFrame.Fibre) (h : ∀ n s, MemLp (fun q => a n q s) 2 volume)
    (n : ℕ) : OccupationFibre n :=
  ⟨fun s => (h n s).toLp _, Memℓp.all _⟩

private theorem occupationColumn_ae (a : CellFrame.Fibre)
    (h : ∀ n s, MemLp (fun q => a n q s) 2 volume) (n : ℕ) (s : Spins (n+1)) :
    occupationColumn a h n s =ᵐ[volume] fun q => a n q s :=
  (h n s).coeFn_toLp

/-- A pointwise equality of the raw representatives gives the occupation
inner product, including the integral over the physical remaining waves. -/
private theorem occupationInner_eq {n : ℕ} (u v : OccupationFibre n) (a b : CellFrame.Fibre)
    (ha : ∀ s, u s =ᵐ[volume] fun q => a n q s)
    (hb : ∀ s, v s =ᵐ[volume] fun q => b n q s) :
    ⟪u, v⟫_ℂ = fibrePair a b n := by
  rw [lp.inner_eq_tsum, tsum_fintype]
  unfold fibrePair
  simp only [L2.inner_def, RCLike.inner_apply']
  have hint (s : Spins (n+1)) :
      Integrable (fun q : Shell n => conj (u s q) * v s q) volume := by
    simpa only [RCLike.inner_apply'] using L2.integrable_inner (𝕜 := ℂ) (u s) (v s)
  rw [← integral_finsetSum _ (fun s _ => hint s)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr ha, ae_all_iff.mpr hb] with q hq hr
  apply Finset.sum_congr rfl
  intro s _
  rw [hq s, hr s]

private theorem occupationColumn_norm (a : CellFrame.Fibre) (h : ColumnL2 a) (n : ℕ) :
    ‖occupationColumn a h.1 n‖ ^ 2 = (fibrePair a a n).re := by
  have he := occupationInner_eq (occupationColumn a h.1 n) (occupationColumn a h.1 n)
    a a (occupationColumn_ae a h.1 n) (occupationColumn_ae a h.1 n)
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    using congrArg Complex.re he

private def hilbertColumn (a : CellFrame.Fibre) (h : ColumnL2 a) : InternalFibre :=
  ⟨occupationColumn a h.1, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, ← Real.rpow_natCast, Nat.cast_ofNat, ← occupationColumn_norm a h]
      using (Complex.hasSum_re h.2.hasSum).summable)⟩

private theorem hilbertColumn_ae (a : CellFrame.Fibre) (h : ColumnL2 a) (n : ℕ) (s : Spins (n+1)) :
    hilbertColumn a h n s =ᵐ[volume] fun q => a n q s :=
  occupationColumn_ae a h.1 n s

private theorem internalInner_eq (u v : InternalFibre) (a b : CellFrame.Fibre)
    (ha : ∀ n s, u n s =ᵐ[volume] fun q => a n q s)
    (hb : ∀ n s, v n s =ᵐ[volume] fun q => b n q s) :
    ⟪u, v⟫_ℂ = fibreInner a b := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun n => occupationInner_eq (u n) (v n) a b (ha n) (hb n)

private theorem hilbertRep_squareIntegrable (u : InternalFibre) :
    ColumnL2 (fun n q s => u n s q) := by
  refine ⟨fun n s => Lp.memLp (u n s), ?_⟩
  have h (n : ℕ) := occupationInner_eq (u n) (u n)
    (fun n q s => u n s q) (fun n q s => u n s q)
    (fun _ => Filter.EventuallyEq.rfl) (fun _ => Filter.EventuallyEq.rfl)
  simp only [← h]
  exact lp.summable_inner u u

private theorem hilbertColumn_sum_ae {ι : Type*} [Fintype ι] (u : ι → InternalFibre)
    (z : ι → ℂ) (n : ℕ) (s : Spins (n+1)) :
    ((∑ a, z a • u a : InternalFibre) n s) =ᵐ[volume]
      fun q => ∑ a, z a * u a n s q := by
  simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h := eventuallyEq_sum (s := Finset.univ) fun a _ => Lp.coeFn_smul (z a) (u a n s)
  filter_upwards [h] with q hq
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hq

variable {c : Constants} {x : Realized c} {M : UpperMesh} {X : Op x.H}
    (F : FrameSourceData x M X)

private def sourceColumn (j : ℕ) (P : Space3) (a : Fin (F.sourceFrame.rank j P)) :
    InternalFibre :=
  if h : ColumnL2 (F.sourceFrame.column j P a) then hilbertColumn _ h else 0

private def sourceColumnSpan (j : ℕ) (P : Space3) : Submodule ℂ InternalFibre :=
  Submodule.span ℂ (Set.range (sourceColumn F j P))

private theorem sourceCellCartesian_in_columnSpan (j : ℕ) (u : MomentumBundle) :
    ∀ᵐ P ∂volume, sourceCellCartesian F j u P ∈ sourceColumnSpan F j P := by
  let v := ((trialPositiveBundle x).toContinuousLinearMap.adjoint u)
  let T := trialPositiveRestrict x (cellProjection x M j * F.Qa)
    (sourceCellProjection_vacuumCommute F j)
  have hOut : sourceCellCartesian F j u = trialPositiveBundle x (T v) := rfl
  rw [hOut]
  filter_upwards [F.sourceFibres j v.val, F.sourceFrame.squareIntegrable j,
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (trialPositiveBundle_ae x (T v) n))]
    with P hsource hL2 hwave
  let b := sourceColumn F j P
  let z : Fin (F.sourceFrame.rank j P) → ℂ := fun a =>
    (trialNormalization c : ℂ) * fibreInner (F.sourceFrame.column j P a) (fibreWave x v.val P)
  suffices h : trialPositiveBundle x (T v) P = ∑ a, z a • b a by
    rw [h]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self a))
  apply lp.ext
  funext n
  apply lp.ext
  funext s
  apply Lp.ext
  have hb (a : Fin (F.sourceFrame.rank j P)) : b a n s =ᵐ[volume]
      fun q => F.sourceFrame.column j P a n q s := by
    change sourceColumn F j P a n s =ᵐ[volume] _
    rw [sourceColumn, dite_eq_left (hL2 a)]
    exact hilbertColumn_ae _ _ n s
  filter_upwards [hsource n, hwave n s, ae_all_iff.mpr hb, hilbertColumn_sum_ae b z n s]
    with q hq hw hb hs
  change trialPositiveBundle x (T v) P n s q = _
  rw [hs, hw]
  change (trialNormalization c : ℂ) * fibreWave x (cellProjection x M j (F.Qa v.val)) P n q s = _
  rw [hq s, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [hb a]
  simp only [z, mul_assoc]

private theorem ae_sourceCell_range_finite (j : ℕ)
    (A : Space3 → InternalFibre →L[ℂ] InternalFibre)
    (hA : ∀ u : MomentumBundle, sourceCellCartesian F j u =ᵐ[volume] fun P => A P (u P)) :
    ∀ᵐ P ∂volume, (A P).toLinearMap.range ≤ sourceColumnSpan F j P := by
  let : SeparableSpace InternalFibre := BindingSourceBasis.internalSeparable
  let E := spanningSets (volume : Measure Space3)
  let w := denseSeq InternalFibre
  let f (n k : ℕ) := (E n).indicator (fun _ => w k)
  have hf (n k : ℕ) : MemLp (f n k) 2 (volume : Measure Space3) :=
    memLp_indicator_const _ (measurableSet_spanningSets _ n).nullMeasurableSet _
      (.inr (measure_spanningSets_lt_top _ n).ne)
  let u (n k : ℕ) : MomentumBundle := (hf n k).toLp (f n k)
  have ht (n k : ℕ) : ∀ᵐ P ∂volume, A P (f n k P) ∈ sourceColumnSpan F j P := by
    filter_upwards [hA (u n k), (hf n k).coeFn_toLp,
      sourceCellCartesian_in_columnSpan F j (u n k)] with P hact hf hmem
    change u n k P = f n k P at hf
    rw [hact, hf] at hmem
    exact hmem
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr (ht n)] with P hP
  have hPU : P ∈ ⋃ n, E n := by
    rw [show (⋃ n, E n) = univ from iUnion_spanningSets _]
    exact mem_univ P
  obtain ⟨n, hn⟩ := mem_iUnion.mp hPU
  let : FiniteDimensional ℂ (sourceColumnSpan F j P) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  rintro _ ⟨v, rfl⟩
  refine (denseRange_denseSeq InternalFibre).induction_on v
    ((sourceColumnSpan F j P).closed_of_finiteDimensional.preimage (A P).continuous) ?_
  intro k
  change (A P) (w k) ∈ sourceColumnSpan F j P
  simpa only [f, indicator_of_mem hn, w] using hP n k

open private physicalActive_vacuumCommute from QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalFrameFibre
open private fibreMask_ae fibreMask_isStarProjection from QG.Scalar.Scattering.Reserves.PhysicalAxialCuts
open private isSelfAdjoint_of_idempotent_norm_le_one from QG.Scalar.Fields.Occupation.TripleForm

variable (ϑ : Cutoff)

private theorem activeCellCartesian_ae_freeCell (j : ℕ) (u : MomentumBundle) :
    activeCellCartesian F ϑ j u =ᵐ[volume]
      fun P => freeCellInternalCut c M j P (physicalActiveCartesian F ϑ u P) := by
  let T := trialPositiveRestrict x (physicalActiveProjection F ϑ) (physicalActive_vacuumCommute F ϑ)
  let v := T ((trialPositiveBundle x).toContinuousLinearMap.adjoint u)
  change trialBundleLift x (trialFreeCell x M j) (trialPositiveBundle x v) =ᵐ[volume]
    fun P => freeCellInternalCut c M j P (trialPositiveBundle x v P)
  rw [trialBundleLift_apply]
  exact trialPositiveBundle_freeCell x M j v

/-- In almost every original spatial momentum fibre, the transported
active cell action is an orthogonal projection of finite rank supported
by the original Cartesian free-energy mask. -/
theorem physicalCellCartesian_finite (j : ℕ) :
    ∃ A : Space3 → InternalFibre →L[ℂ] InternalFibre,
      (∀ u : MomentumBundle, activeCellCartesian F ϑ j u =ᵐ[volume] fun P => A P (u P)) ∧
      (∀ᵐ P ∂volume, IsStarProjection (A P) ∧
        FiniteDimensional ℂ (A P).toLinearMap.range ∧ freeCellInternalCut c M j P * A P = A P) := by
  obtain ⟨V, W, _, _, hq, hp, hpartial⟩ := physicalCellCartesian_transport F ϑ j
  obtain ⟨L, _, hL, hact⟩ := physicalActiveCartesian_disintegrates F ϑ
  let A := fun P => V P * W P
  let C := freeCellInternalCut c M j
  have hA : ∀ᵐ P ∂volume, A P = C P * L P := by
    apply ae_eq_of_momentumBundle_action
    intro u
    filter_upwards [hp u, activeCellCartesian_ae_freeCell F ϑ j u, hact u] with P hv hc hl
    change V P (W P (u P)) = C P (L P (u P))
    rw [← hv, hc, hl]
  refine ⟨A, hp, ?_⟩
  filter_upwards [hpartial, hA, hL, ae_sourceCell_range_finite F j (fun P => W P * V P) hq]
    with P hpar he hL hspan
  have hC : IsStarProjection (C P) := fibreMask_isStarProjection _ _
  have hAi : A P * A P = A P := by
    change (V P * W P) * (V P * W P) = V P * W P
    rw [← mul_assoc _ (V P) (W P), mul_assoc (V P) (W P), hpar]
  have hAn : ‖A P‖ ≤ 1 := by
    rw [he]
    exact (norm_mul_le _ _).trans (by
      simpa only [one_mul] using
        mul_le_mul (IsStarProjection.norm_le _ hC) (IsStarProjection.norm_le _ hL)
          (norm_nonneg _) zero_le_one)
  have hAP : IsStarProjection (A P) := ⟨hAi, isSelfAdjoint_of_idempotent_norm_le_one hAi hAn⟩
  have hmask : C P * A P = A P := by
    rw [he, ← mul_assoc, hC.1.eq]
  let S := Submodule.span ℂ (Set.range fun a => V P (sourceColumn F j P a))
  let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hSV : (sourceColumnSpan F j P).map (V P).toLinearMap = S := by
    rw [sourceColumnSpan, Submodule.map_span, ← Set.range_comp]
    rfl
  have hf : (A P).toLinearMap.range ≤ S := by
    rintro _ ⟨v, rfl⟩
    have hpv : V P (W P (V P (W P v))) = V P (W P v) :=
      DFunLike.congr_fun hpar (W P v)
    have hmem : W P (V P (W P v)) ∈ sourceColumnSpan F j P := hspan ⟨W P v, rfl⟩
    rw [← hSV]
    change V P (W P v) ∈ _
    rw [← hpv]
    exact ⟨_, hmem, rfl⟩
  exact ⟨hAP, Submodule.finiteDimensional_of_le hf, hmask⟩

end QG.Scalar.Scattering.AnnularFrame
