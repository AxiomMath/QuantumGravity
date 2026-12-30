import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShellRepresentative

/-! Bochner sections of the full moving-cell coefficient space in the travelling split. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Recognition
open scoped Classical ENNReal InnerProductSpace

open private assemble assemble_ae lpCongr from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle
open private allCoords coords_add coords_smul from QG.Boson.Coordinates
open private rep rep_norm_sq rep_joint_memLp state_sum from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellCoefficients

namespace QG.Scalar.Binding.MovingCellSections

open QG.Canonical.MovingProduct
open QG.Boson (WaveIndex waveMeasure)
open MovingCellCoefficients (Ambient Base State raw raw_admissible sector SectionCoordinates)
open MovingCellInternal (Allowed travellingClass coordinatesWith)
open MovingShellRepresentative (shellRepresentatives)

set_option maxHeartbeats 1000000

private abbrev JointClass (q : WaveIndex) : Type :=
  Lp ℂ 2 (volume : Measure (Base × Shell q.1))

private abbrev FibreClass (q : WaveIndex) : Type := Lp ℂ 2 (waveMeasure q)

private abbrev FockArray : Type := lp FibreClass 2

private theorem sumLpSq {I : Type} {E : I → Type} [∀ i, NormedAddCommGroup (E i)] (f : lp E 2) :
    HasSum (fun i => ‖f i‖ ^ 2) (‖f‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, ← Real.rpow_natCast, Nat.cast_ofNat] using
    lp.hasSum_norm (p := 2) (by norm_num) f

private def spinClass (q : WaveIndex) : Ambient q.1 →L[ℂ] JointClass q :=
  (PiLp.proj 2 (fun _ : Spins q.1 => ℂ) (𝕜 := ℂ) q.2).compLpL 2 volume

private theorem spinClass_ae (q : WaveIndex) (f : Ambient q.1) :
    ⇑(spinClass q f) =ᵐ[volume] fun z => rep f z.1 z.2 q.2 :=
  (PiLp.proj 2 (fun _ : Spins q.1 => ℂ) (𝕜 := ℂ) q.2).coeFn_compLpL f

private theorem spinClass_sum {n : ℕ} (f : Ambient n) :
    HasSum (fun σ : Spins n => ‖spinClass ⟨n, σ⟩ f‖ ^ 2) (‖f‖ ^ 2) := by
  rw [← rep_norm_sq f, integral_finsetSum]
  · apply (hasSum_fintype _).congr_fun
    intro σ
    have h := rep_joint_memLp f σ
    have he : spinClass ⟨n, σ⟩ f = sqRep volume (fun z => rep f z.1 z.2 σ) :=
      Lp.ext ((spinClass_ae ⟨n, σ⟩ f).trans (sqCoe h).symm)
    exact (congrArg (fun u : JointClass ⟨n, σ⟩ => ‖u‖ ^ 2) he).trans (sqNorm h)
  · exact fun σ _ => sqInt (rep_joint_memLp f σ)

variable {a : Cell} {c : Constants} {first N : ℕ}

private def scalarClass (i : Allowed N) (q : WaveIndex) :
    State a c first N →ₗ[ℂ] JointClass q :=
  (spinClass q).toLinearMap.comp
    ((sector a c first q.1).subtype.comp
      (lp.evalₗ (fun t : MovingCellCoefficients.Label N => sector a c first t.1) 2 (q.1, i)))

private theorem scalarClass_ae (v : State a c first N) (i : Allowed N) (q : WaveIndex) :
    ⇑(scalarClass i q v) =ᵐ[volume] fun z => raw v q.1 i.val z.1 z.2 q.2 := by
  rw [show raw v q.1 i.val = rep (v (q.1, i)).val by rw [raw, dite_eq_left i.property]]
  exact spinClass_ae q (v (q.1, i)).val

private theorem stateSumSwapped (v : State a c first N) :
    HasSum (fun q : Allowed N × ℕ => ‖v q.swap‖ ^ 2) (‖v‖ ^ 2) := by
  change HasSum ((fun q : MovingCellCoefficients.Label N => ‖v q‖ ^ (2 : ℕ)) ∘
    Equiv.prodComm (Allowed N) ℕ) (‖v‖ ^ 2)
  exact (Equiv.prodComm (Allowed N) ℕ).hasSum_iff.mpr (state_sum v)

private theorem scalarClass_summable (v : State a c first N) (i : Allowed N) :
    Summable fun q => ‖scalarClass i q v‖ ^ 2 := by
  apply (summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mpr
  have hs (n : ℕ) : HasSum (fun σ : Spins n => ‖scalarClass i ⟨n, σ⟩ v‖ ^ 2)
      (‖v (n, i)‖ ^ 2) := spinClass_sum (v (n, i)).val
  exact ⟨fun n => (hs n).summable,
    ((stateSumSwapped v).summable.prod_factor i).congr fun n => (hs n).tsum_eq.symm⟩

private def scalarArray (i : Allowed N) : State a c first N →ₗ[ℂ] lp JointClass 2 where
  toFun v := ⟨fun q => scalarClass i q v, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, ← Real.rpow_natCast, Nat.cast_ofNat] using scalarClass_summable v i)⟩
  map_add' v w := lp.ext (funext fun q => map_add (scalarClass i q) v w)
  map_smul' h v := lp.ext (funext fun q => map_smul (scalarClass i q) h v)

private theorem scalarArray_norm (v : State a c first N) (i : Allowed N) :
    ‖scalarArray i v‖ ^ 2 = ∑' n, ‖v (n, i)‖ ^ 2 := by
  exact ((sumLpSq (scalarArray i v)).sigma fun n => spinClass_sum (v (n, i)).val).tsum_eq.symm

local instance shellMeasureSeparable (n : ℕ) : IsSeparable (volume : Measure (Shell n)) :=
  isSeparable_of_sigmaFinite volume

private def scalarFubini (q : WaveIndex) :
    JointClass q ≃ₗᵢ[ℂ] Lp (FibreClass q) 2 (volume : Measure Base) :=
  BindingSourceFubini.productFubini volume volume

private def fockBundle (i : Allowed N) : State a c first N →ₗ[ℂ] Lp FockArray 2 (volume : Measure Base) :=
  ((lpCongr scalarFubini).trans assemble).toLinearEquiv.toLinearMap.comp (scalarArray i)

private theorem fockBundle_norm (v : State a c first N) (i : Allowed N) :
    ‖fockBundle i v‖ ^ 2 = ∑' n, ‖v (n, i)‖ ^ 2 := by
  change ‖((lpCongr scalarFubini).trans assemble) (scalarArray i v)‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map, scalarArray_norm]

private theorem fockBundle_ae (v : State a c first N) (i : Allowed N) (q : WaveIndex) :
    ∀ᵐ z ∂(volume : Measure Base), ⇑(fockBundle i v z q) =ᵐ[volume]
      fun k => raw v q.1 i.val z k q.2 := by
  filter_upwards [assemble_ae (lpCongr scalarFubini (scalarArray i v)) q,
    BindingSourceFubini.ae_productFubini_coe (scalarClass i q v),
    Measure.ae_ae_eq_curry_of_prod (scalarClass_ae v i q)] with z hz hf hg
  change fockBundle i v z q = scalarFubini q (scalarClass i q v) z at hz
  rw [hz]
  exact hf.trans hg

variable (x : Realized c)

private abbrev sectors := RowTableSpectrum.sectors x

private def fockAnalysis : x.H.E →ₗᵢ[ℂ] FockArray where
  toFun := allCoords (sectors x)
  map_add' := coords_add (sectors x)
  map_smul' := coords_smul (sectors x)
  norm_map' v :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((sumLpSq (allCoords (sectors x) v)).unique ((sectors x).coordinate_sum v))

private def fockSynthesis : FockArray →L[ℂ] x.H.E :=
  (fockAnalysis x).toContinuousLinearMap.adjoint

private theorem fockSynthesis_analysis (v : x.H.E) :
    fockSynthesis x (fockAnalysis x v) = v :=
  DFunLike.congr_fun (fockAnalysis x).adjoint_comp_self v

private theorem fockSynthesis_bound : ‖fockSynthesis x‖ ≤ 1 := by
  rw [fockSynthesis, ContinuousLinearMap.adjoint.norm_map]
  exact (fockAnalysis x).norm_toContinuousLinearMap_le

private theorem sectorInner_mass {n : ℕ} (g : Sector n) (h : SymmetricSector g) :
    (sectorInner g g).re = ∑ σ, ‖sqRep volume (fun k => g k σ)‖ ^ 2 := by
  simp_rw [sqNorm (h.1 _)]
  rw [sectorInner]
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    integral_complex_ofReal, Complex.ofReal_re]
  exact integral_finsetSum _ (fun σ _ => sqInt (h.1 σ))

private theorem fockAnalysis_full (f : FockArray) (g : ∀ n, Sector n)
    (hg : ∀ n, SymmetricSector (g n))
    (hf : ∀ q : WaveIndex, ⇑(f q) =ᵐ[volume] fun k => g q.1 k q.2) :
    ∃ u : x.H.E, fockAnalysis x u = f := by
  have hsq (q : WaveIndex) : sqRep volume (fun k => g q.1 k q.2) = f q :=
    Lp.ext ((sqCoe ((hg q.1).1 q.2)).trans (hf q).symm)
  have hs (n : ℕ) : HasSum (fun σ : Spins n => ‖f ⟨n, σ⟩‖ ^ 2) (sectorInner (g n) (g n)).re := by
    have he : (∑ σ : Spins n, ‖sqRep volume (fun k => g n k σ)‖ ^ 2) =
        ∑ σ : Spins n, ‖f ⟨n, σ⟩‖ ^ 2 :=
      Finset.sum_congr rfl fun σ _ =>
        congrArg (fun u : FibreClass ⟨n, σ⟩ => ‖u‖ ^ (2 : ℕ)) (hsq ⟨n, σ⟩)
    rw [sectorInner_mass (g n) (hg n), he]
    exact hasSum_fintype _
  obtain ⟨u, hu⟩ := x.F.full g hg ((sumLpSq f).sigma hs).summable
  refine ⟨u, lp.ext (funext fun q => ?_)⟩
  apply Lp.ext
  exact (((sectors x).coordinate_ae q u).trans ((hu q.1).mono fun k h => congrFun h q.2)).trans (hf q).symm

private def fockSection (i : Allowed N) : State a c first N →ₗ[ℂ] Lp x.H.E 2 (volume : Measure Base) :=
  ((fockSynthesis x).compLpL 2 volume).toLinearMap.comp (fockBundle i)

private theorem fockSection_norm_le (v : State a c first N) (i : Allowed N) :
    ‖fockSection x i v‖ ≤ ‖fockBundle i v‖ := by
  have h := (fockSynthesis x).norm_compLp_le (fockBundle i v)
  exact h.trans ((mul_le_mul_of_nonneg_right (fockSynthesis_bound x) (norm_nonneg _)).trans_eq (one_mul _))

private theorem fockSection_ae (v : State a c first N) (i : Allowed N) :
    ∀ᵐ z ∂(volume : Measure Base), ∀ q : WaveIndex,
      ⇑(travellingClass x q (fockSection x i v z)) =ᵐ[volume]
        fun k => raw v q.1 i.val z k q.2 := by
  have hv := (raw_admissible v).2.1
  filter_upwards [ae_all_iff.mpr (fun q : WaveIndex => fockBundle_ae v i q),
    ae_all_iff.mpr (fun n => (hv n i.val).mono fun _ h => h.1),
    (fockSynthesis x).coeFn_compLpL (fockBundle i v)] with z hclass hsym hs q
  obtain ⟨u, hu⟩ := fockAnalysis_full x (fockBundle i v z) (fun n => raw v n i.val z) hsym hclass
  change fockSection x i v z = fockSynthesis x (fockBundle i v z) at hs
  rw [← hu, fockSynthesis_analysis] at hs
  rw [hs]
  change ⇑(fockAnalysis x u q) =ᵐ[volume] _
  rw [hu]
  exact hclass q

private def sectionArray : State a c first N →ₗ[ℂ] lp (fun _ : Allowed N => Lp x.H.E 2 (volume : Measure Base)) 2 where
  toFun v := ⟨fun i => fockSection x i v, memℓp_gen (by
    have hs : Summable fun i : Allowed N => ‖fockBundle i v‖ ^ 2 :=
      (stateSumSwapped v).summable.prod.congr fun i => (fockBundle_norm v i).symm
    have ht := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i =>
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (fockSection_norm_le x v i)) hs
    simpa only [ENNReal.toReal_ofNat, ← Real.rpow_natCast, Nat.cast_ofNat] using ht)⟩
  map_add' v w := lp.ext (funext fun i => map_add (fockSection x i) v w)
  map_smul' h v := lp.ext (funext fun i => map_smul (fockSection x i) h v)

/-- Bochner disintegration over hard energy and centre momentum into the exact internal split. -/
def curry : State a c first N →ₗ[ℂ] Lp (MovingCellInternal.internal x.H N).E 2 (volume : Measure Base) :=
  assemble.toLinearEquiv.toLinearMap.comp (sectionArray x)

/-- Every scalar reading agrees jointly almost everywhere, including forbidden labels. -/
theorem curry_reads (v : State a c first N) (n : ℕ) (i : Internal) (σ : Spins n) :
    (fun z : Base × Shell n =>
      MovingCellInternal.coefficient x shellRepresentatives N n (curry x v z.1) i z.2 σ)
      =ᵐ[volume] fun z => raw v n i z.1 z.2 σ := by
  by_cases hi : i.allowed N
  · have hslice : ∀ᵐ z ∂(volume : Measure Base),
        ⇑(travellingClass x ⟨n, σ⟩ (curry x v z ⟨i, hi⟩)) =ᵐ[volume]
          fun k => raw v n i z k σ := by
      filter_upwards [assemble_ae (sectionArray x v) ⟨i, hi⟩,
        fockSection_ae x v ⟨i, hi⟩] with z ha hf
      change curry x v z ⟨i, hi⟩ = fockSection x ⟨i, hi⟩ v z at ha
      rw [ha]
      exact hf ⟨n, σ⟩
    exact MovingShellRepresentative.coefficient_joint x (curry x v) ⟨i, hi⟩ σ
      ((raw_admissible v).2.2.1 n i σ).aestronglyMeasurable hslice
  · rw [(raw_admissible v).1 n i hi]
    exact Eventually.of_forall fun z => congrFun
      (congrFun (MovingCellInternal.coefficient_forbidden x shellRepresentatives N n i hi (curry x v z.1))
        z.2) σ

/-- The prescribed internal coordinates carry a Bochner section for every moving cell. -/
def sections (hN : 0 < N) : SectionCoordinates (coordinatesWith x shellRepresentatives hN) a first where
  curry := curry x
  reads := curry_reads x

/-- The full frozen moving-cell product for every positive digit count. -/
def product (hN : 0 < N) : ProductCoordinates x first a :=
  MovingCellCoefficients.productCoordinates (coordinatesWith x shellRepresentatives hN) (sections x hN)

end QG.Scalar.Binding.MovingCellSections
