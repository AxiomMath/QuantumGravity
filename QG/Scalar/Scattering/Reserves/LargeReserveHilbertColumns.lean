import QG.Scalar.Scattering.Reserves.FourReserveInternalMate
import QG.Scalar.Scattering.Reserves.ReserveHalfCartesianReal

/-! The two actual large-reserve halves as strongly measurable columns in
the physical internal fibre. The return uses the same phased real columns. -/

noncomputable section
open Filter MeasureTheory Set TopologicalSpace QG.ScalarModel QG.Scalar.Binding
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay
open Canonical.CellFrame (fibreInner fibrePair)
open BindingSourceBundle (InternalFibre OccupationFibre)
open private sectionLp measurable_sectionLp from QG.Scalar.Scattering.Reserves.FourReserveHilbertColumns
open private stronglyMeasurable_finite_lp from QG.Scalar.Scattering.Reserves.FourReserveAxialClasses
open private shellNeg_measurePreserving shellMate from QG.Scalar.Scattering.Reserves.FourReserveInternalMate

-- Addition is in the occupation-chart order so that `(2 + (m + 1)) + 1`
-- is definitionally `2 + (m + 2)`.
local notation "legs[" m "]" => 2 + (m + 1)

abbrev LargeReserveFibreHilbert (m : ℕ) :=
  Lp (ReserveSpinSpace (legs[m] + 1)) 2 (volume : Measure (Shell legs[m]))

variable {c : Constants} {M : UpperMesh}
variable (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)

private def largeReserveCartesianWave (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    (z : Space3 × Shell legs[m]) : ReserveSpinSpace (legs[m] + 1) :=
  WithLp.toLp 2 (reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k z.1 legs[m] z.2)

private theorem measurable_largeReserveCartesianWave (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) :
    Measurable (largeReserveCartesianWave (c := c) C ϑ j m right s odd k) :=
  (WithLp.measurable_toLp 2 (Spins (legs[m] + 1) → ℂ)).comp
    (Measurable.of_eval (measurable_reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k _))

def largeReserveHilbertColumn (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    (P : Space3) : LargeReserveFibreHilbert m :=
  sectionLp (largeReserveCartesianWave (c := c) C ϑ j m right s odd k) P

theorem measurable_largeReserveHilbertColumn (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) :
    @Measurable Space3 (LargeReserveFibreHilbert m) _ (borel _)
      (largeReserveHilbertColumn (c := c) C ϑ j m right s odd k) :=
  measurable_sectionLp (measurable_largeReserveCartesianWave (c := c) C ϑ j m right s odd k)

theorem ae_largeReserveHilbertColumn_wave (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8)
    (right : Bool) (s : ℤ) (odd : Bool) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ k : ℕ,
      ⇑(largeReserveHilbertColumn (c := c) C ϑ j m right s odd k P) =ᵐ[volume]
        fun q => WithLp.toLp 2 (reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k P legs[m] q) := by
  filter_upwards [ae_reserveHalfCartesianColumn_squareIntegrable (c := c) C ϑ j m hfloor right s odd]
    with P hP hPe k
  have hW : MemLp (fun q => largeReserveCartesianWave (c := c) C ϑ j m right s odd k (P,q)) 2 volume := by
    have hmeas : Measurable (fun q => largeReserveCartesianWave (c := c) C ϑ j m right s odd k (P,q)) :=
      (measurable_largeReserveCartesianWave (c := c) C ϑ j m right s odd k).comp
        (measurable_const.prodMk measurable_id)
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      hmeas.aestronglyMeasurable]
    have hInt : Integrable (fun q : Shell legs[m] =>
        ‖largeReserveCartesianWave (c := c) C ϑ j m right s odd k (P,q)‖ ^ 2) volume := by
      simp only [PiLp.norm_sq_eq_of_L2]
      exact integrable_finsetSum _ fun i _ =>
        (((hP hPe k).1 _ i).const_smul (Complex.I ^ s)).integrable_norm_pow (by decide)
    have hf : ∀ᵐ q : Shell legs[m] ∂volume,
        0 ≤ ‖largeReserveCartesianWave (c := c) C ϑ j m right s odd k (P,q)‖ ^ 2 :=
      ae_of_all _ fun _ => sq_nonneg _
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
      (hasFiniteIntegral_iff_ofReal hf).mp hInt.2
  simp only [largeReserveHilbertColumn, sectionLp, dite_eq_left hW]
  exact MemLp.coeFn_toLp hW

private theorem reserveHalfCartesianRealColumn_other (right : Bool) (s : ℤ) (odd : Bool)
    (k : ℕ) (P : Space3) {l : ℕ} (hl : l ≠ legs[m]) (q : Shell l) (i : Spins (l+1)) :
    reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k P l q i = 0 := by
  have h : l + 1 ≠ 2 + (m + 2) := by omega
  simp [reserveHalfCartesianRealColumn, reserveHalfCartesianColumn, reserveSpatialFibreColumn, h]

private theorem ae_largeReserveHilbertColumn_inner (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8)
    (left right : Bool) (s t : ℤ) (odd even : Bool) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ k l : ℕ,
      ⟪largeReserveHilbertColumn (c := c) C ϑ j m left s odd k P,
        largeReserveHilbertColumn (c := c) C ϑ j m right t even l P⟫_ℂ =
      fibreInner (reserveHalfCartesianRealColumn (c := c) C ϑ j m left s odd k P)
        (reserveHalfCartesianRealColumn (c := c) C ϑ j m right t even l P) := by
  filter_upwards [ae_largeReserveHilbertColumn_wave (c := c) C ϑ j m hfloor left s odd,
    ae_largeReserveHilbertColumn_wave (c := c) C ϑ j m hfloor right t even] with P hL hR hPe k l
  rw [L2.inner_def, fibreInner, tsum_eq_single legs[m]]
  · apply integral_congr_ae
    filter_upwards [hL hPe k, hR hPe l] with q hqL hqR
    rw [hqL, hqR]
    simp only [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  · intro n hn
    simp [fibrePair, reserveHalfCartesianRealColumn_other (c := c) C ϑ j m left s odd k P hn]

private def largeSpinCoordinate (σ : Spins (legs[m] + 1)) :
    LargeReserveFibreHilbert m →L[ℂ] BindingSourceFubini.Fibre legs[m] :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Spins (legs[m] + 1) => ℂ) σ).compLpL 2 volume

private def largeOccupation (f : LargeReserveFibreHilbert m) : OccupationFibre legs[m] :=
  ⟨fun σ => largeSpinCoordinate m σ f, Memℓp.all _⟩

private theorem largeOccupation_apply (f : LargeReserveFibreHilbert m) (σ : Spins (legs[m] + 1)) :
    largeOccupation m f σ = largeSpinCoordinate m σ f := rfl

private theorem largeOccupation_inner (u v : LargeReserveFibreHilbert m) :
    ⟪largeOccupation m u, largeOccupation m v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_fintype, L2.inner_def]
  simp_rw [largeOccupation_apply, L2.inner_def]
  have hInt (σ : Spins (legs[m] + 1)) :
      Integrable (fun q => ⟪largeSpinCoordinate m σ u q, largeSpinCoordinate m σ v q⟫_ℂ) volume :=
    L2.integrable_inner (largeSpinCoordinate m σ u) (largeSpinCoordinate m σ v)
  rw [← integral_finsetSum _ (fun σ _ => hInt σ)]
  apply integral_congr_ae
  have he (f : LargeReserveFibreHilbert m) (σ : Spins (legs[m] + 1)) :
      ∀ᵐ q : Shell legs[m] ∂volume, largeSpinCoordinate m σ f q = (f q).ofLp σ :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Spins (legs[m] + 1) => ℂ) σ).coeFn_compLpL f
  filter_upwards [ae_all_iff.mpr (he u), ae_all_iff.mpr (he v)] with q hu hv
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun σ _ => congrArg₂ (inner ℂ) (hu σ) (hv σ))

/-- The columns of each large half, in the internal Hilbert fibre used by
the physical class process. All other occupations are zero. -/
def largeReserveInternalColumn (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (P : Space3) : InternalFibre :=
  lp.single 2 legs[m]
    (largeOccupation m (largeReserveHilbertColumn (c := c) C ϑ j m right s odd k P))

theorem largeReserveInternalColumn_stronglyMeasurable (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) :
    StronglyMeasurable (largeReserveInternalColumn (c := c) C ϑ j m right s odd k) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (LargeReserveFibreHilbert m) := by
    let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let : MeasureTheory.IsSeparable (volume : Measure (Shell legs[m])) := inferInstance
    let : SeparableSpace (ReserveSpinSpace (legs[m] + 1)) := by
      change SeparableSpace (EuclideanSpace ℂ (Spins (legs[m] + 1)))
      infer_instance
    exact Lp.SecondCountableTopology
  let : MeasurableSpace (LargeReserveFibreHilbert m) := borel _
  let : BorelSpace (LargeReserveFibreHilbert m) := ⟨rfl⟩
  have hf : StronglyMeasurable (largeReserveHilbertColumn (c := c) C ϑ j m right s odd k) :=
    (measurable_largeReserveHilbertColumn (c := c) C ϑ j m right s odd k).stronglyMeasurable
  apply (lp.singleContinuousLinearMap ℂ OccupationFibre 2 legs[m]).continuous.comp_stronglyMeasurable
  refine stronglyMeasurable_finite_lp
    (fun P => largeOccupation m (largeReserveHilbertColumn (c := c) C ϑ j m right s odd k P)) ?_
  intro σ
  exact (largeSpinCoordinate m σ).continuous.comp_stronglyMeasurable hf

theorem ae_largeReserveInternalColumn_wave (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8)
    (right : Bool) (s : ℤ) (odd : Bool) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ k : ℕ, ∀ᵐ q : Shell legs[m] ∂volume,
      ∀ σ : Spins (legs[m] + 1),
        largeReserveInternalColumn (c := c) C ϑ j m right s odd k P legs[m] σ q =
          reserveHalfCartesianRealColumn (c := c) C ϑ j m right s odd k P legs[m] q σ := by
  filter_upwards [ae_largeReserveHilbertColumn_wave (c := c) C ϑ j m hfloor right s odd] with P hP hm k
  apply ae_all_iff.mpr
  intro σ
  let f := largeReserveHilbertColumn (c := c) C ϑ j m right s odd k P
  change lp.single 2 legs[m] (largeOccupation m f) legs[m] σ =ᵐ[volume] _
  rw [lp.single_apply_self, largeOccupation_apply]
  exact ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Spins (legs[m] + 1) => ℂ) σ).coeFn_compLpL f).trans
    ((hP hm k).fun_comp (fun z => z.ofLp σ))

theorem ae_largeReserveInternalColumn_orthonormal (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      (∀ right s odd, Orthonormal ℂ (fun k => largeReserveInternalColumn (c := c) C ϑ j m right s odd k P)) ∧
      (∀ s t odd even k l, ⟪largeReserveInternalColumn (c := c) C ϑ j m false s odd k P,
        largeReserveInternalColumn (c := c) C ϑ j m true t even l P⟫_ℂ = 0) := by
  have hSame (right : Bool) (s : ℤ) (odd : Bool) :=
    (ae_largeReserveHilbertColumn_inner (c := c) C ϑ j m hfloor right right s s odd odd).and
      (ae_reserveHalfCartesianRealColumn_orthonormal (c := c) C ϑ j m hfloor right s odd)
  have hCross (s t : ℤ) (odd even : Bool) :=
    (ae_largeReserveHilbertColumn_inner (c := c) C ϑ j m hfloor false true s t odd even).and
      (ae_reserveHalfCartesianRealColumn_cross_inner_zero (c := c) C ϑ j m hfloor s t odd even)
  filter_upwards [ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun s => ae_all_iff.mpr (hSame r s))),
    ae_all_iff.mpr (fun s => ae_all_iff.mpr (fun t => ae_all_iff.mpr (fun a => ae_all_iff.mpr (hCross s t a))))]
    with P hs hc hPe
  have he (r₁ r₂ : Bool) (s t : ℤ) (odd even : Bool) (k l : ℕ) :
      ⟪largeReserveInternalColumn (c := c) C ϑ j m r₁ s odd k P,
        largeReserveInternalColumn (c := c) C ϑ j m r₂ t even l P⟫_ℂ =
      ⟪largeReserveHilbertColumn (c := c) C ϑ j m r₁ s odd k P,
        largeReserveHilbertColumn (c := c) C ϑ j m r₂ t even l P⟫_ℂ := by
    change ⟪lp.single 2 legs[m] (largeOccupation m _), lp.single 2 legs[m] (largeOccupation m _)⟫_ℂ = _
    rw [lp.inner_single_left, lp.single_apply_self]
    exact largeOccupation_inner m _ _
  exact ⟨fun r s odd => orthonormal_iff_ite.mpr fun k l =>
      (he r r s s odd odd k l).trans (((hs r s odd).1 hPe k l).trans ((hs r s odd).2 hPe k l)),
    fun s t odd even k l =>
      (he false true s t odd even k l).trans (((hc s t odd even).1 hPe k l).trans ((hc s t odd even).2 hPe k l))⟩

theorem ae_largeReserveInternalColumn_mate (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ right s odd k,
      internalFibreMate (largeReserveInternalColumn (c := c) C ϑ j m right s odd k (-P)) =
        largeReserveInternalColumn (c := c) C ϑ j m right s odd k P := by
  have h (right : Bool) (s : ℤ) (odd : Bool) :=
    ae_largeReserveInternalColumn_wave (c := c) C ϑ j m hfloor right s odd
  have hw := ae_all_iff.mpr (fun right => ae_all_iff.mpr (fun s => ae_all_iff.mpr (h right s)))
  have hb := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hw
  filter_upwards [hw, hb] with P hP hneg hE right s odd k
  have hEneg : eligible c M j (-P) := by simpa only [eligible, neg_ne_zero, norm_neg] using hE
  let u := largeReserveInternalColumn (c := c) C ϑ j m right s odd k (-P)
  let v := largeReserveInternalColumn (c := c) C ϑ j m right s odd k P
  change internalFibreMate u = v
  apply lp.ext
  funext n
  apply lp.ext
  funext σ
  by_cases hn : n = legs[m]
  · subst n
    apply Lp.ext
    filter_upwards [internalFibreMate_ae u legs[m] σ, hP right s odd hE k,
      (shellNeg_measurePreserving legs[m]).quasiMeasurePreserving.ae (hneg right s odd hEneg k)]
      with q h₁ h₂ h₃
    change ∀ σ, u legs[m] σ (-q) = _ at h₃
    rw [h₁, h₂ σ, h₃ σ]
    exact reserveHalfCartesianRealColumn_return (c := c) C ϑ j m right s odd k P legs[m] q σ
  · have hu : u n = 0 := lp.single_apply_ne 2 legs[m]
      (largeOccupation m (largeReserveHilbertColumn (c := c) C ϑ j m right s odd k (-P))) hn
    have hv : v n = 0 := lp.single_apply_ne 2 legs[m]
      (largeOccupation m (largeReserveHilbertColumn (c := c) C ϑ j m right s odd k P)) hn
    change shellMate n (u n σ) = v n σ
    rw [hu, hv]
    exact map_zero _

end QG.Scalar.Scattering
