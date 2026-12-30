import QG.Scalar.Scattering.AnnularFrames.CellFittedContinuationLists
import QG.Scalar.Fields.Operators.LabelDual
import QG.Oscillator.Dynamics
import QG.Boson.Motion.Continuity
import QG.Scalar.Scattering.Radial.FockRadialAssembly

/-! Physical word factors and the fitted reference energy and boost actions. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel QG.Spectral QG.Scalar.Fields Boson Recognition
open Canonical Canonical.RadialDelay Canonical.UpperClock

variable {H : Hilbert}

/-- Pointwise strong precompactness of whole unitary factors on the original carrier. -/
def PrecompactUnitaryFamily (S : Set (Unitary H H)) : Prop :=
  ∀ v : H.E, TotallyBounded ((fun U : Unitary H H => U v) '' S)

private theorem unitaryOp_norm_le (U : Unitary H H) : ‖unitaryOp U‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    change ‖U v‖ ≤ 1 * ‖v‖
    rw [U.norm_map, one_mul]

theorem PrecompactUnitaryFamily.union {S T : Set (Unitary H H)}
    (hS : PrecompactUnitaryFamily S) (hT : PrecompactUnitaryFamily T) :
    PrecompactUnitaryFamily (S ∪ T) := by
  intro v
  rw [image_union]
  exact (hS v).union (hT v)

theorem PrecompactUnitaryFamily.image_apply {S : Set (Unitary H H)}
    (hS : PrecompactUnitaryFamily S) {K : Set H.E} (hK : TotallyBounded K) :
    TotallyBounded {w | ∃ U ∈ S, ∃ v ∈ K, U v = w} := by
  let T (U : S) := unitaryOp U.val
  have hT (v : H.E) : TotallyBounded (range (fun U : S => T U v)) := by
    apply (hS v).subset
    rintro _ ⟨U, rfl⟩
    exact ⟨U.val, U.property, rfl⟩
  apply (continuationImages_totallyBounded T hT
    (fun U => unitaryOp_norm_le U.val) zero_le_one hK).subset
  rintro _ ⟨U, hU, v, hv, rfl⟩
  exact mem_iUnion.mpr ⟨⟨U, hU⟩, v, hv, rfl⟩

/-- Multiplication here is unitary composition on the physical carrier. -/
def continuationCompose (S T : Set (Unitary H H)) : Set (Unitary H H) :=
  {U | ∃ A ∈ S, ∃ B ∈ T, B.trans A = U}

theorem PrecompactUnitaryFamily.compose {S T : Set (Unitary H H)}
    (hS : PrecompactUnitaryFamily S) (hT : PrecompactUnitaryFamily T) :
    PrecompactUnitaryFamily (continuationCompose S T) := by
  intro v
  apply (hS.image_apply (hT v)).subset
  rintro _ ⟨_, ⟨A, hA, B, hB, rfl⟩, rfl⟩
  exact ⟨A, hA, B v, ⟨B, hB, rfl⟩, rfl⟩

/-- A whole factor may have several components, with no energy cut inside. -/
def continuationWholeFactors (S : Set (Unitary H H)) : ℕ → Set (Unitary H H)
  | 0 => {LinearIsometryEquiv.refl ℂ H.E}
  | n + 1 => continuationWholeFactors S n ∪ continuationCompose S (continuationWholeFactors S n)

theorem PrecompactUnitaryFamily.wholeFactors {S : Set (Unitary H H)}
    (hS : PrecompactUnitaryFamily S) (n : ℕ) :
    PrecompactUnitaryFamily (continuationWholeFactors S n) := by
  induction n with
  | zero =>
    intro v
    rw [continuationWholeFactors, image_singleton]
    exact isCompact_singleton.totallyBounded
  | succ n ih =>
    exact ih.union (hS.compose ih)

/-- Finite menus for the installed factors or their adjoints give the
pointwise strong precompactness needed by the word construction. -/
theorem precompactUnitaryFamily_of_finite_prefix {ι : Type*} (T : ι → Unitary H H)
    (h : ∀ (v : H.E) (ε : ℝ), 0 < ε →
      ∃ m : ℕ, ∃ R : Fin m → Op H, ∀ i, ∃ j, dist (T i v) (R j v) < ε) :
    PrecompactUnitaryFamily (range T) := by
  intro v
  apply (continuation_pointwise_of_finite_prefix (fun a => unitaryOp (T a)) h v).subset
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact mem_range_self a

variable {c : Constants} {x : Realized c}

/-- The fixed cut Weyl on its completed physical one-particle space. -/
def completedCutWeyl (w : Field x) (f : screenSpace) : Unitary x.H x.H :=
  w.W (frameRep f)

theorem completedCutWeyl_strong (w : Field x) (v : x.H.E) :
    Continuous (fun f : screenSpace => completedCutWeyl w f v) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  apply tendsto_iff_seq_tendsto.mpr
  intro a ha
  apply w.strong
  refine ⟨screen_valid f, Eventually.of_forall fun n => screen_valid (a n), ?_⟩
  apply (ampLp_tendsto (fun n => screen_valid (a n)) (screen_valid f)).mp
  simp only [screen_rep]
  have hc : Continuous (Subtype.val : screenSpace → RealFrameAmbient) := continuous_subtype_val
  exact (hc.tendsto f).comp ha

/-- Equality on every actual amplitude, so completion does not change a whole factor. -/
theorem completedCutWeyl_on_amplitude (w : Field x) {f : Amp} (hf : Amplitude f)
    (g : screenSpace) (hg : (g : RealFrameAmbient) = ampLp f) :
    completedCutWeyl w g = w.W f := by
  ext v
  have ht : L2Limit atTop (fun _ : ℕ => frameRep g) f := by
    refine ⟨hf, Eventually.of_forall fun _ => screen_valid g, ?_⟩
    apply (ampLp_tendsto (fun _ : ℕ => screen_valid g) hf).mp
    have he := (screen_rep g).trans hg
    simpa only [he] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => ampLp f) atTop (𝓝 (ampLp f)))
  exact tendsto_nhds_unique tendsto_const_nhds (w.strong _ _ ht v)

/-- The compact completed label list gives the whole cut Weyls of both signs. -/
theorem cutWeylFamily_precompact (w : Field x) {K : Set screenSpace} (hK : IsCompact K) :
    PrecompactUnitaryFamily (completedCutWeyl w '' (K ∪ Neg.neg '' K)) := by
  intro v
  rw [image_image]
  exact ((hK.union (hK.image continuous_neg)).image (completedCutWeyl_strong w v)).totallyBounded

/-- The fixed free spectral group in the reference frame (Y_r^* E Y_r). -/
def continuationReferenceWait (Y : Unitary x.H x.H) (t : ℝ) : Unitary x.H x.H :=
  (Y.trans (QG.Oscillator.waitUnitary c.hbar x.F.energy t)).trans Y.symm

theorem continuationReferenceWait_strong (Y : Unitary x.H x.H) (v : x.H.E) :
    Continuous (fun t : ℝ => continuationReferenceWait Y t v) := by
  refine Y.symm.continuous.comp ?_
  change Continuous (fun t => x.F.energy.bounded (forward c.hbar t) (Y v))
  refine continuousBoundedOrbit x.F.energy (Y v) ?_ zero_le_one ?_
  · unfold Function.uncurry forward
    fun_prop
  · intro t e
    rw [forwardWave, waveNorm]

theorem continuationReferenceWait_precompact (Y : Unitary x.H x.H) (T : ℝ) :
    PrecompactUnitaryFamily (continuationReferenceWait Y '' Icc (-T) T) := by
  intro v
  rw [image_image]
  exact (isCompact_Icc.image (continuationReferenceWait_strong Y v)).totallyBounded

open private fockSectorCoordinates from QG.Scalar.Scattering.Radial.FockRadialAssembly

private theorem continuationBoost_eq (A : Lorentz) :
    x.F.boost A = (fockSectorCoordinates x.F).boost A := by
  apply unitaryOnTotal ((totalSpan _).mpr (coherent_range x.F.expVec ▸ x.F.total))
  rintro ⟨f, hf⟩
  change x.F.boost A (x.F.expVec f) = (fockSectorCoordinates x.F).boost A (x.F.expVec f)
  rw [x.F.helicity A f hf]
  have h := (fockSectorCoordinates x.F).helicity A f hf
  have hf' : (fockSectorCoordinates x.F).expVec f = x.F.expVec f := by
    apply wave_extensionality x.F
    intro n
    exact ((fockSectorCoordinates x.F).exponential hf n).trans (x.F.exponential f hf n).symm
  have hg : (fockSectorCoordinates x.F).expVec (transformAmp A f) = x.F.expVec (transformAmp A f) := by
    apply wave_extensionality x.F
    intro n
    exact ((fockSectorCoordinates x.F).exponential (transform_valid A hf) n).trans
      (x.F.exponential _ (transform_valid A hf) n).symm
  simpa only [hf', hg] using h.symm

/-- Strong continuity of the actual free Lorentz representation, conjugated
by the same reference map as the group. -/
theorem continuationReferenceBoost_strong {X : Type} [TopologicalSpace X]
    (Y : Unitary x.H x.H) {B : X → Lorentz} (hB : Continuous (boostMatrix ∘ B))
    (v : x.H.E) : Continuous (fun u => Y.symm (x.F.boost (B u) (Y v))) := by
  refine Y.symm.continuous.comp ?_
  simp_rw [continuationBoost_eq]
  exact (fockSectorCoordinates x.F).boost_continuous hB (Y v)

end QG.Scalar.Scattering.AnnularFrame
