import QG.Scalar.Laboratory.Dials.DialTensorTotal
import QG.Scalar.Laboratory.Dials.DialOrderedSeparation
import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit

/-! Ordered tensor coordinates in the original physical sector measures. -/

noncomputable section

open Filter MeasureTheory Set QG.Recognition
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private AmbientSector sectorRep sectorRep_memLp sectorInner_rep
  from QG.Boson.Completion
open private orderedPoint ambientWave_rep orderedPoint_inner ambient_eq
  from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison

/-- Complex Hilbert space of unrestricted physical one-particle screen amplitudes. -/
def dialScreen : Submodule ℂ RealFrameAmbient where
  carrier := Fields.screenSpace
  zero_mem' := Fields.screenSpace.zero_mem
  add_mem' := Fields.screenSpace.add_mem
  smul_mem' := by
    intro z v hv
    change ∀ᵐ k ∂volume, Screen k (frameRep (z • v) k)
    filter_upwards [hv, frameRep_smul z v] with k hs he
    rw [he, Pi.smul_apply]
    exact screen_smul _ hs

private theorem dialScreen_valid (v : dialScreen) : Amplitude (frameRep (v : RealFrameAmbient)) :=
  Fields.screen_valid ⟨v, v.property⟩

private theorem dialScreen_rep (v : dialScreen) : ampLp (frameRep (v : RealFrameAmbient)) = v :=
  Fields.screen_rep ⟨v, v.property⟩

private def dialScreenPoint (f : Amp) (hf : Amplitude f) : dialScreen := by
  refine ⟨ampLp f, ?_⟩
  change ∀ᵐ k ∂volume, Screen k (frameRep (ampLp f) k)
  filter_upwards [frameRep_ampLp hf, hf.2] with k he hk
  rwa [he]

private def DialOrderedValid {n : ℕ} (f : Sector n) : Prop :=
  ∀ᵐ k ∂volume, ∀ i j, Screen (k j) fun a => f k (Function.update i j a)

private theorem dialOrdered_congr {n : ℕ} {f g : Sector n} (h : f =ᵐ[volume] g)
    (hf : DialOrderedValid f) : DialOrderedValid g := by
  filter_upwards [hf, h] with k hk he
  simpa only [← he] using hk

/-- Original Lebesgue sector waves with one physical screen in each ordered slot. -/
def dialOrderedSpace (n : ℕ) : Submodule ℂ (AmbientSector n) where
  carrier := {v | DialOrderedValid (sectorRep v)}
  zero_mem' := by
    refine dialOrdered_congr (f := (0 : Sector n)) ?_ ?_
    · filter_upwards [Lp.coeFn_zero (EuclideanSpace ℂ (Spins n)) 2
        (volume : Measure (Shell n))] with k hk
      exact congrArg WithLp.ofLp hk.symm
    · exact Eventually.of_forall fun k _ j => screen_zero (k j)
  add_mem' := by
    intro u v hu hv
    change DialOrderedValid (sectorRep (u + v))
    filter_upwards [hu, hv, Lp.coeFn_add u v] with k hku hkv he i j
    have h : sectorRep (u + v) k = sectorRep u k + sectorRep v k :=
      congrArg WithLp.ofLp he
    rw [h]
    exact screen_add (hku i j) (hkv i j)
  smul_mem' := by
    intro z u hu
    change DialOrderedValid (sectorRep (z • u))
    filter_upwards [hu, Lp.coeFn_smul z u] with k hku he i j
    have h : sectorRep (z • u) k = z • sectorRep u k := congrArg WithLp.ofLp he
    rw [h]
    exact screen_smul _ (hku i j)

private theorem dialOrderedSpace_closed (n : ℕ) : IsClosed (dialOrderedSpace n : Set (AmbientSector n)) := by
  apply IsSeqClosed.isClosed
  intro v w hv hw
  obtain ⟨u, -, hu⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  have hscreen : ∀ᵐ k ∂volume, ∀ m i j,
      Screen (k j) fun a => sectorRep (v (u m)) k (Function.update i j a) :=
    ae_all_iff.mpr fun m => hv (u m)
  change DialOrderedValid (sectorRep w)
  filter_upwards [hu, hscreen] with k hk hs i j
  change (fun a => sectorRep w k (Function.update i j a)) ∈ {g : Fibre | Screen (k j) g}
  refine (frame_screen_closed (k j)).mem_of_tendsto (b := atTop) (f := fun m a =>
    sectorRep (v (u m)) k (Function.update i j a)) ?_ (Eventually.of_forall fun m => hs m i j)
  exact tendsto_pi_nhds.mpr fun a =>
    (PiLp.continuous_apply 2 (fun _ : Spins n => ℂ) (Function.update i j a)).continuousAt.tendsto.comp hk

instance (n : ℕ) : CompleteSpace (dialOrderedSpace n) :=
  (dialOrderedSpace_closed n).completeSpace_coe

/-- The original product wave of ordered one-particle columns. -/
def dialOrderedPoint (n : ℕ) (f : Fin n → dialScreen) : dialOrderedSpace n := by
  let a (i : Fin n) := frameRep (f i : RealFrameAmbient)
  let ha (i : Fin n) := dialScreen_valid (f i)
  refine ⟨orderedPoint a ha, ?_⟩
  exact dialOrdered_congr (ambientWave_rep _ _).symm (product_screen ha)

theorem dialOrderedPoint_rep (n : ℕ) (f : Fin n → dialScreen) :
    sectorRep (dialOrderedPoint n f : AmbientSector n) =ᵐ[volume]
      productSector (fun j => frameRep (f j : RealFrameAmbient)) :=
  ambientWave_rep _ (product_mem fun j => dialScreen_valid (f j))

private theorem dialOrderedPoint_inner (n : ℕ) (f g : Fin n → dialScreen) :
    ⟪dialOrderedPoint n f, dialOrderedPoint n g⟫_ℂ = ∏ j, ⟪f j, g j⟫_ℂ := by
  change ⟪(dialOrderedPoint n f : AmbientSector n), (dialOrderedPoint n g : AmbientSector n)⟫_ℂ = _
  rw [dialOrderedPoint, dialOrderedPoint, orderedPoint_inner]
  apply Finset.prod_congr rfl
  intro i _
  rw [← ampLp_inner (dialScreen_valid (f i)) (dialScreen_valid (g i)), dialScreen_rep, dialScreen_rep]
  rfl

theorem dialOrderedPoint_total (n : ℕ) : Total (dialOrderedPoint n) := by
  apply (totalSpan _).mpr
  let U := Submodule.span ℂ (range (dialOrderedPoint n))
  change Dense (U : Set (dialOrderedSpace n))
  rw [dense_iff_closure_eq]
  change (U.topologicalClosure : Set (dialOrderedSpace n)) = Set.univ
  suffices Uᗮ = ⊥ by rw [Submodule.topologicalClosure_eq_top_iff.mpr this]; rfl
  apply le_antisymm _ bot_le
  intro v hv
  have hz : sectorRep (v : AmbientSector n) =ᵐ[volume] 0 := by
    apply dialOrdered_zero_of_products (sectorRep_memLp (v : AmbientSector n)) v.property
    intro f hf
    let g (i : Fin n) := dialScreenPoint (f i) (hf i)
    have hg : productSector (fun i => frameRep (g i : RealFrameAmbient)) =ᵐ[volume] productSector f := by
      have hi (i : Fin n) := (Measure.quasiMeasurePreserving_eval
        (μ := fun _ : Fin n => (volume : Measure Space3)) i).ae (frameRep_ampLp (hf i))
      filter_upwards [ae_all_iff.mpr hi] with k hk
      funext σ
      exact Finset.prod_congr rfl fun i _ => congrFun (hk i) (σ i)
    have he := (dialOrderedPoint_rep n g).trans hg
    rw [← sectorInner_congr he EventuallyEq.rfl, sectorInner_rep]
    exact (U.mem_orthogonal v).mp hv (dialOrderedPoint n g) (Submodule.subset_span ⟨g, rfl⟩)
  have hzero : sectorRep (0 : AmbientSector n) =ᵐ[volume] 0 := by
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℂ (Spins n)) 2
      (volume : Measure (Shell n))] with k hk
    exact congrArg WithLp.ofLp hk
  rw [Submodule.mem_bot]
  exact Subtype.ext (ambient_eq (hz.trans hzero.symm))

private theorem dialOrderedChart_exists (n : ℕ) :
    ∃ U : DialTensorPower dialScreen n ≃ₗᵢ[ℂ] dialOrderedSpace n,
      ∀ f, U (dialTensorPoint n f) = dialOrderedPoint n f := by
  apply totalEquiv (dialTensorPoint_total n) (dialOrderedPoint_total n)
  ext f g
  simp only [Matrix.gram_apply, dialTensorPoint_inner, dialOrderedPoint_inner]

/-- The completed ordered tensor coordinates, isometric and onto the original screen wave space. -/
def dialOrderedChart (n : ℕ) : DialTensorPower dialScreen n ≃ₗᵢ[ℂ] dialOrderedSpace n :=
  (dialOrderedChart_exists n).choose

theorem dialOrderedChart_point (n : ℕ) (f : Fin n → dialScreen) :
    dialOrderedChart n (dialTensorPoint n f) = dialOrderedPoint n f :=
  (dialOrderedChart_exists n).choose_spec f

end QG.Scalar.Laboratory
