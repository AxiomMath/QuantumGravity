import QG.Boson.Cut
import QG.Scalar.Fields.Peierls.WaitPhaseDensity
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadCompactWeight
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadMenuBase
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadWeightDilate

/-! Compact quantum images of compact parameter families and laboratory impulses. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- A strongly continuous unitary family has a totally bounded joint image
of a compact parameter set and a totally bounded set of input vectors. -/
theorem broad_compact_apply {T : Type} [TopologicalSpace T] {K : Set T} (hk : IsCompact K)
    (U : T → Unitary completedHilbert completedHilbert)
    (hu : ∀ v, ContinuousOn (fun t => U t v) K)
    {A : Set completedHilbert.E} (hA : TotallyBounded A) :
    TotallyBounded {z | ∃ t ∈ K, ∃ v ∈ A, U t v = z} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let F (p : K × completedHilbert.E) := U p.1.val p.2
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro p
    refine unitary_tendsto_apply (U := fun q : K × completedHilbert.E => U q.1.val)
      (V := U p.1.val) ?_ (continuous_snd.tendsto p)
    intro v
    exact ((continuousOn_iff_continuous_domRestrict.mp (hu v)).tendsto p.1).comp
      (continuous_fst.tendsto p)
  have hProduct : IsCompact ((univ : Set K) ×ˢ closure A) :=
    isCompact_univ.prod (hA.closure.isCompact_of_isClosed isClosed_closure)
  refine (hProduct.image hF).totallyBounded.subset ?_
  rintro _ ⟨t, ht, v, hv, rfl⟩
  exact ⟨(⟨t, ht⟩, v), ⟨mem_univ _, subset_closure hv⟩, rfl⟩

/-- The laboratory impulses act on any totally bounded set of quantum
vectors through a compact family at the rounded physical scale. -/
theorem broad_compact_impulses (c : Constants) :
    ∃ F : ℕ → Set completedHilbert.E → Set completedHilbert.E,
      (∀ n H, TotallyBounded H → TotallyBounded (F n H)) ∧
      ∀ {L b : ℕ → ℝ}, SmallSignal L b → ∀ z : Label, ∀ᶠ i in atTop,
        ∀ H : Set completedHilbert.E, ∀ v ∈ H,
          (lateShear c).W completedSectors whiteBasis
            (dilate (L i) ((L i*b i) • amplitude c.hbar z)) v ∈ F ⌈L i⌉₊ H := by
  obtain ⟨B, hB, _, hCover⟩ := broad_menu_base c
  let C (n : ℕ) : Set RealFrameAmbient := {u | ∃ f : Amp, Amplitude f ∧
    Amplitude (weightAmp (labelWeight 2) f) ∧ ampLp (weightAmp (labelWeight 2) f) ∈ B n ∧
    ampLp f = u}
  let K (n : ℕ) : Set RealFrameAmbient := closure (C n) ∩ (screenSpace : Set RealFrameAmbient)
  let U (u : RealFrameAmbient) := (lateShear c).W completedSectors whiteBasis (frameRep u)
  have hValid {n : ℕ} (u : K n) : Amplitude (frameRep u.val) :=
    screen_valid ⟨u.val, u.property.2⟩
  have hRep {n : ℕ} (u : K n) : ampLp (frameRep u.val) = u.val :=
    screen_rep ⟨u.val, u.property.2⟩
  have hU (n : ℕ) (v : completedHilbert.E) : ContinuousOn (fun u => U u v) (K n) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_iff_continuousAt.mpr
    intro u
    refine (lateShear c).W_tendsto completedSectors whiteBasis (fun p : K n => hValid p)
      (hValid u) ?_ v
    simpa only [hRep] using continuous_subtype_val.tendsto u
  have hK (n : ℕ) : IsCompact (K n) :=
    ((broad_compact_unweight (hB n)).closure.isCompact_of_isClosed
      isClosed_closure).inter_right screen_closed
  refine ⟨fun n H => {z | ∃ u ∈ K n, ∃ v ∈ H, U u v = z},
    fun n _ hH => broad_compact_apply (hK n) U (hU n) hH, ?_⟩
  intro L b hs z
  filter_upwards [hCover hs z, hs.1.eventually_ge_atTop 1] with i hi hl
  intro H v hv
  let a := (L i*b i) • amplitude c.hbar z
  let f := dilate (L i) a
  have ha : Amplitude a := line_valid (amplitude_valid c.quantum z) _
  have haWeight : Amplitude (weightAmp (labelWeight 2) a) := by
    dsimp only [a]
    rw [weightAmp_real_smul]
    exact line_valid (weighted_amplitude_valid 2 c.quantum z) _
  have hf : Amplitude f := dilate_valid (zero_lt_one.trans_le hl) ha
  obtain ⟨_, _, hWeight⟩ := broad_weight_dilate hl 2
  have hfWeight := (hWeight ha haWeight).1
  have hMenu : ampLp (weightAmp (labelWeight 2) f) ∈ B ⌈L i⌉₊ := by
    simpa only [f, a, smul_smul] using hi
  have hu : ampLp f ∈ K ⌈L i⌉₊ :=
    ⟨subset_closure ⟨f, hf, hfWeight, hMenu, rfl⟩, ampLp_mem_screenSpace hf⟩
  refine ⟨ampLp f, hu, v, hv, ?_⟩
  have hFrame := frameRep_ampLp hf
  have hFrameValid := hValid (⟨ampLp f, hu⟩ : K ⌈L i⌉₊)
  change (lateShear c).W completedSectors whiteBasis (frameRep (ampLp f)) v =
    (lateShear c).W completedSectors whiteBasis f v
  simp only [Shear.W, shift_congr hFrameValid hf hFrame,
    completedSectors.displacement_congr hFrameValid hf hFrame]

end QG.Scalar.Dynamics.Radiation
