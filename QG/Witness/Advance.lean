import QG.Witness.RecordEvents

/-! Assemble one adaptive step, retaining the joint record. A posterior
exists on the whole product, with all its measurable event readings
determined. No selection of derivatives jointly in the old controls
is assumed. -/

noncomputable section
open MeasureTheory Filter InnerProductSpace
open scoped Topology ComplexOrder InnerProductSpace ENNReal
namespace QG.Witness
open ScalarModel Recognition

variable {H K : Hilbert} {X Y ι : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]
    (W : Ensemble H X) (I : Instrument H K X Y)

theorem jointLaw :
    ∃ μ : Measure (X × Y), IsProbabilityMeasure μ ∧
      ∀ D, MeasurableSet D → μ.real D = (observedSum W I D 1).re := by
  let p := fun D => (observedSum W I D 1).re
  have h0 : p ∅ = 0 := by simp [p,(observedAdd W I 1).empty]
  have hp (D) (hd : MeasurableSet D) : 0 ≤ p D := by
    unfold p observedSum
    rw [← RCLike.re_eq_complex_re, ← integral_re (observedInt W I hd 1)]
    exact integral_nonneg fun x => (probabilityBounds (eventOn I D x) _).1
  have ha (D : ℕ → Set (X × Y)) (hd : ∀ i, MeasurableSet (D i))
      (h : Pairwise (fun i j => Disjoint (D i) (D j))) :
      ENNReal.ofReal (p (⋃ i, D i)) = ∑' i, ENNReal.ofReal (p (D i)) := by
    have hs : HasSum (fun i => p (D i)) (p (⋃ i, D i)) :=
      Complex.hasSum_re (observedAdd W I 1 D hd h)
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => hp _ (hd i)) hs.summable]
  let μ := Measure.ofMeasurable (fun D _ => ENNReal.ofReal (p D))
    (by rw [h0,ENNReal.ofReal_zero]) (fun {D} => ha D)
  have he (D) (hd : MeasurableSet D) : μ D = ENNReal.ofReal (p D) :=
    Measure.ofMeasurable_apply D hd
  have h1 : p Set.univ = 1 := by simp [p,observedSum,observed,eventOn,I.total,readOne]
  exact ⟨μ,⟨by rw [he _ .univ,h1,ENNReal.ofReal_one]⟩, fun D hd =>
    by rw [measureReal_def,he D hd,ENNReal.toReal_ofReal (hp D hd)]⟩

variable (b : HilbertBasis ι ℂ K.E) {D : Set (X × Y)}

theorem observedPositive (hd : MeasurableSet D) :
    (Matrix.of fun i j => observedSum W I D (matrixUnit b i j)).PosSemidef := by
  let Q := fun x => Matrix.of fun i j => observed W I D (matrixUnit b i j) x
  apply positiveIntegral (Q := Q) (μ := W.law) (fun i j => observedInt W I hd _)
  intro x
  obtain ⟨v,hs,_,he⟩ := (eventOn I D x).normal (W.state x)
  simp only [Q,observed,he]
  exact entryPositive b hs

theorem observedTrace (hd : MeasurableSet D) :
    HasSum (fun i => (observedSum W I D (matrixUnit b i i)).re)
      (observedSum W I D 1).re := by
  let _ := Registration.countableBasisIndex b
  have h (x : X) :
      HasSum (fun i => (observed W I D (matrixUnit b i i) x).re)
        (observed W I D 1 x).re ∧
      ∀ i, 0 ≤ (observed W I D (matrixUnit b i i) x).re := by
    obtain ⟨v,hs,_,he⟩ := operationMass (eventOn I D x) (W.state x)
    change HasSum _ ((eventOn I D x).probability (W.state x)) ∧ _
    simp only [observed,he]
    exact ⟨traceAtBasis b hs,fun i => (Complex.le_def.mp
      ((entryPositive b hs.summable).diag_nonneg (i := i))).1⟩
  have hr (T : Op K) :
      (observedSum W I D T).re = ∫ x, (observed W I D T x).re ∂W.law :=
    (integral_re (observedInt W I hd T)).symm
  simp_rw [hr]
  apply boundedIntegralSum (c := 1) (fun _ => (observedMeas W I hd _).re) _ (fun x => (h x).1)
  intro s x
  simp only [RCLike.re_eq_complex_re]
  rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => (h x).2 i))]
  exact (((h x).1.summable.sum_le_tsum s (fun i _ => (h x).2 i)).trans_eq
    (h x).1.tsum_eq).trans (probabilityBounds (eventOn I D x) _).2

theorem observedSections (hd : MeasurableSet D) (T : Op K) :
    Tendsto (fun s : Finset ι =>
      ∑ i ∈ s, ∑ j ∈ s, ⟪b i,T (b j)⟫_ℂ * observedSum W I D (matrixUnit b i j))
      atTop (𝓝 (observedSum W I D T)) := by
  let _ := Registration.countableBasisIndex b
  have h (x) : Tendsto (fun s => observed W I D (compress b s T) x)
      atTop (𝓝 (observed W I D T x)) := by
    obtain ⟨v,hs,_,he⟩ := (eventOn I D x).normal (W.state x)
    simp only [observed,he]
    exact compressLimit b hs T
  apply (boundedIntegralLimit (μ := W.law) (c := ‖T‖)
    (fun s => observedMeas W I hd (compress b s T))
    (fun s x => (observedBound W I D _ x).trans (compressBound b s T)) h).congr
  intro s
  have he (x) : observed W I D (compress b s T) x =
      ∑ i ∈ s, ∑ j ∈ s, ⟪b i,T (b j)⟫_ℂ * observed W I D (matrixUnit b i j) x := by
    change readFunctional (W.state x) ((eventOn I D x).pull _) = _
    rw [compressed]
    simp only [map_sum,map_smul]
    rfl
  simp_rw [he]
  have hi (i j) := (observedInt W I hd (matrixUnit b i j)).const_mul ⟪b i,T (b j)⟫_ℂ
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hi _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun _ _ => hi i _]
  simp only [integral_const_mul,observedSum]

theorem nextExists :
    ∃ V : Ensemble K (X × Y), ∀ D, MeasurableSet D →
      ∀ T : Op K, V.read D T = observedSum W I D T := by
  obtain ⟨μ,hμ,he⟩ := jointLaw W I
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ K.E
  obtain ⟨V,_,hv⟩ := posterior b (μ := μ)
    (fun D => Matrix.of fun i j => observedSum W I D (matrixUnit b i j))
    (fun _ _ => observedAdd W I _) (fun _ hd => observedPositive W I b hd)
    (fun D hd => (he D hd).symm ▸ observedTrace W I b hd)
  refine ⟨V,fun D hd T => ?_⟩
  apply tendsto_nhds_unique (V.sections b D T)
  simpa only [hv D hd,Matrix.of_apply] using observedSections W I b hd T

def advance : Ensemble K (X × Y) := (nextExists W I).choose

theorem advanceRead (hd : MeasurableSet D) (T : Op K) :
    (advance W I).read D T = ∫ x, (W.state x).read
      ((I.event x (Prod.mk x ⁻¹' D)).pull T) ∂W.law :=
  (nextExists W I).choose_spec D hd T

end QG.Witness
