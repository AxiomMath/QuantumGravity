import QG.Scalar.Geometry.Dirichlet.Density
import QG.Scalar.Geometry.Normalization.AdaptedBasis
import QG.Scalar.Geometry.Normalization.EpochProjection

/-! Assemble the countably many projected polynomial spaces by finite sums.
Taking real sections commutes with Lebesgue identification here because the
annular representatives are continuous. -/

noncomputable section
open Filter MeasureTheory Set Submodule
open scoped InnerProductSpace ComplexConjugate
namespace QG.Scalar.Geometry
open ScalarModel Boson

private theorem annular_add {f g : Amp} (hf : Annular f) (hg : Annular g) :
    Annular (f + g) := by
  obtain ⟨a,b,ha,hab,hf'⟩ := hf.2.2
  obtain ⟨c,d,hc,hcd,hg'⟩ := hg.2.2
  refine ⟨amplitude_add hf.1 hg.1, fun i m => (hf.2.1 i m).add (hg.2.1 i m),
    min a c, max b d, lt_min ha hc, (min_le_left _ _).trans_lt (hab.trans_le (le_max_left _ _)),
    fun k hk => ?_⟩
  have h₁ := hf' k (fun h => hk (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _) h))
  have h₂ := hg' k (fun h => hk (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _) h))
  simp [h₁,h₂]

private theorem annular_unique {f g : Amp} (hf : Annular f) (hg : Annular g)
    (h : f =ᵐ[volume] g) : f = g :=
  Measure.eq_of_ae_eq h (continuous_pi fun i => (hf.2.1 i 0).continuous)
    (continuous_pi fun i => (hg.2.1 i 0).continuous)

/-- Each step appends a whole polynomial block. There is no truncation
inside any angular orbit. -/
structure ProbeBlock where
  V : Submodule ℂ Amp
  finite : FiniteDimensional ℂ V
  annular : ∀ f ∈ V, Annular f
  stable : Invariant V

namespace ProbeBlock

def single (χ : AnnularCutoff) (d : ℕ) : ProbeBlock where
  V := polynomialBlock χ d
  finite := inferInstance
  annular _ hf := polynomialBlock_annular hf
  stable := ⟨fun _ hf => polynomialBlock_sign hf, fun _ hf => polynomialBlock_mate hf,
    fun A hA _ hf => polynomialBlock_transform hf A hA⟩

def join (P Q : ProbeBlock) : ProbeBlock where
  V := P.V ⊔ Q.V
  finite := by
    let := P.finite
    let := Q.finite
    infer_instance
  annular f hf := by
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hf
    exact annular_add (P.annular u hu) (Q.annular v hv)
  stable := by
    constructor
    · intro f hf
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hf
      exact mem_sup.mpr ⟨_,P.stable.sign _ hu,_,Q.stable.sign _ hv,(map_add signAmpLinear u v).symm⟩
    · intro f hf
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hf
      exact mem_sup.mpr ⟨_,P.stable.mate _ hu,_,Q.stable.mate _ hv,(mate_add_apply u v).symm⟩
    · intro A hA f hf
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hf
      exact mem_sup.mpr ⟨_,P.stable.rotations A hA _ hu,_,Q.stable.rotations A hA _ hv,
        (map_add (transformAmpLinear A) u v).symm⟩

def accumulate (P : ℕ → ProbeBlock) : ℕ → ProbeBlock
  | 0 => P 0
  | n+1 => (accumulate P n).join (P (n+1))

theorem exhaustion : ∃ P : ℕ → ProbeBlock, Monotone (fun i => (P i).V) ∧
    ∀ f, Amplitude f → (∀ n g, g ∈ (P n).V → pairAmp g f = 0) → f =ᵐ[volume] 0 := by
  obtain ⟨χ,hχ⟩ := exhaustiveCutoffs
  let B := fun i : ℕ => single (χ i.unpair.1) i.unpair.2
  have hB (i) : (B i).V ≤ (accumulate B i).V := by
    cases i
    · exact le_rfl
    · exact le_sup_right
  refine ⟨accumulate B, monotone_nat_of_le_succ (fun _ => le_sup_left), fun f hf h => ?_⟩
  apply hχ f hf
  intro n d g hg
  apply h (Nat.pair n d) g
  apply hB
  simpa only [B, single, Nat.unpair_pair] using hg

variable (P : ProbeBlock)

def realSpace : Submodule ℝ realFrameSpace where
  carrier := {v | ∃ f ∈ P.V, frameRep v =ᵐ[volume] f}
  zero_mem' := ⟨0, P.V.zero_mem, realFrame_rep_zero⟩
  add_mem' := by
    rintro v w ⟨f,hf,he⟩ ⟨g,hg,he'⟩
    exact ⟨_,P.V.add_mem hf hg,(frameRep_add _ _).trans (he.add he')⟩
  smul_mem' := by
    rintro r v ⟨f,hf,he⟩
    exact ⟨_,P.V.smul_mem (r:ℂ) hf,(frameRep_smul (r:ℂ) _).trans (he.const_smul _)⟩

theorem realSpace_mono {P Q : ProbeBlock} (h : P.V ≤ Q.V) : P.realSpace ≤ Q.realSpace := by
  rintro v ⟨f,hf,he⟩
  exact ⟨f,h hf,he⟩

theorem realSpace_finite : FiniteDimensional ℝ P.realSpace := by
  have h (v : P.realSpace) : ∃ f : P.V, frameRep (v.val : RealFrameAmbient) =ᵐ[volume] f.val := by
    obtain ⟨f,hf,he⟩ := v.property
    exact ⟨⟨f,hf⟩,he⟩
  choose F hF using h
  let L : P.realSpace →ₗ[ℝ] P.V :=
    { toFun := F
      map_add' := fun v w => by
        apply Subtype.ext
        apply annular_unique (P.annular _ (F (v+w)).2) (P.annular _ (F v + F w).2)
        exact (hF _).symm.trans ((frameRep_add _ _).trans ((hF v).add (hF w)))
      map_smul' := fun r v => by
        apply Subtype.ext
        apply annular_unique (P.annular _ (F (r • v)).2) (P.annular _ (r • F v).2)
        exact (hF _).symm.trans ((frameRep_smul (r:ℂ) _).trans ((hF v).const_smul _)) }
  let := P.finite
  let : FiniteDimensional ℝ P.V := Module.Finite.trans ℂ _
  refine FiniteDimensional.of_injective L ?_
  intro v w he
  apply Subtype.ext
  apply Subtype.ext
  apply frameRep_ext
  have e : F v = F w := he
  exact (hF v).trans (e.symm ▸ (hF w).symm)

/-- Both real parts used for the complexification are in the very same block. -/
theorem real_parts {f : Amp} (hf : f ∈ P.V) :
    ∃ g ∈ P.V, ∃ h ∈ P.V, RealSection g ∧ RealSection h ∧
      f = (2 : ℂ)⁻¹ • g + (-Complex.I / 2) • h := by
  let m := realMate f
  have hm : m ∈ P.V := P.stable.mate _ hf
  have hmm : realMate m = f := mate_involutive f
  let g := f + m
  let h := Complex.I • (f + (-1 : ℂ) • m)
  have hg : g ∈ P.V := P.V.add_mem hf hm
  have hh : h ∈ P.V := P.V.smul_mem _ (P.V.add_mem hf (P.V.smul_mem _ hm))
  refine ⟨g, hg, h, hh, ⟨(P.annular _ hg).1, ?_⟩, ⟨(P.annular _ hh).1, ?_⟩, ?_⟩
  · rw [show realMate g = g by rw [show g = f + m from rfl, mate_add_apply, hmm, add_comm]]
  · have he : realMate h = h := by
      unfold h
      rw [mate_smul_apply, mate_add_apply, mate_smul_apply, hmm, Complex.conj_I, map_neg, map_one]
      change -Complex.I • (m + (-1 : ℂ) • f) = _
      simp only [neg_smul, one_smul, ← smul_neg, neg_add_rev, neg_neg]
    rw [he]
  · funext k i
    simp only [g, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (f k i - m k i) / 2 * Complex.I_sq

theorem real_total {P : ℕ → ProbeBlock}
    (ht : ∀ f, Amplitude f → (∀ n g, g ∈ (P n).V → pairAmp g f = 0) → f =ᵐ[volume] 0)
    (v : realFrameSpace) (hv : ∀ n, ∀ u ∈ (P n).realSpace, ⟪u,v⟫_ℝ = 0) : v = 0 := by
  have hz (n : ℕ) (g : Amp) (hg : g ∈ (P n).V) (hr : RealSection g) :
      pairAmp g (frameRep v) = 0 := by
    have hu : realFrameOfAmp g hr ∈ (P n).realSpace := ⟨g,hg,realFrameOfAmp_rep g hr⟩
    rw [← realFrame_pair_congr (realFrameOfAmp_rep g hr) EventuallyEq.rfl, realFrame_pair_rep,
      hv _ _ hu, Complex.ofReal_zero]
  apply Subtype.ext
  apply frameRep_ext
  refine EventuallyEq.trans (ht _ (frameRep_real v).1 ?_) realFrame_rep_zero.symm
  intro n f hf
  obtain ⟨g,hg,h,hh,hr,hs,rfl⟩ := (P n).real_parts hf
  rw [pair_add_left (amplitude_smul _ hr.1) (amplitude_smul _ hs.1) (frameRep_real v).1,
    pair_smul_left, pair_smul_left, hz n g hg hr, hz n h hh hs, mul_zero, mul_zero, add_zero]

theorem complex_span {b : WhiteBasis} {e : ℕ → Amp} {k : ℕ}
    (he : ∀ i, Annular (e i)) (hr : ∀ i, frameRep (b i) =ᵐ[volume] e i)
    (hk : span ℝ (b '' Iio k) = P.realSpace) :
    span ℂ (e '' Iio k) = P.V := by
  let W := span ℂ (e '' Iio k)
  have hW : W ≤ P.V := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have hmem : b i ∈ P.realSpace := hk ▸ (subset_span (R := ℝ) ⟨i,hi,rfl⟩ :
      b i ∈ span ℝ (b '' Iio k))
    obtain ⟨g,hg,h⟩ := hmem
    rwa [annular_unique (he i) (P.annular _ hg) ((hr i).symm.trans h)]
  have rep (u : realFrameSpace) (hu : u ∈ span ℝ (b '' Iio k)) :
      ∃ f ∈ W, frameRep u =ᵐ[volume] f := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, hi, rfl⟩ := hu
      exact ⟨e i, subset_span ⟨i,hi,rfl⟩, hr i⟩
    | zero => exact ⟨0,W.zero_mem,realFrame_rep_zero⟩
    | add u v _ _ hu hv =>
      obtain ⟨f,hf,he⟩ := hu
      obtain ⟨g,hg,hg'⟩ := hv
      exact ⟨_, W.add_mem hf hg, (frameRep_add _ _).trans (he.add hg')⟩
    | smul r v _ hv =>
      obtain ⟨f,hf,hf'⟩ := hv
      exact ⟨_, W.smul_mem (r:ℂ) hf, (frameRep_smul (r:ℂ) _).trans (hf'.const_smul _)⟩
  have real_mem (f : Amp) (hf : f ∈ P.V) (hs : RealSection f) : f ∈ W := by
    have hu : realFrameOfAmp f hs ∈ P.realSpace := ⟨f,hf,realFrameOfAmp_rep f hs⟩
    obtain ⟨g, hg, h⟩ := rep _ (hk.symm ▸ hu)
    rwa [annular_unique (P.annular _ hf) (P.annular _ (hW hg)) ((realFrameOfAmp_rep f hs).symm.trans h)]
  refine le_antisymm hW ?_
  intro f hf
  obtain ⟨g,hg,h,hh,hr',hs,rfl⟩ := P.real_parts hf
  exact W.add_mem (W.smul_mem _ (real_mem g hg hr')) (W.smul_mem _ (real_mem h hh hs))

end ProbeBlock

open ScalarModel.BH.Composite

/-- A real annular frame with a cofinal sequence of invariant finite spans. -/
def AnnularRealBlocks (e : ℕ → Amp) : Prop :=
  RealFrame e ∧ (∀ i, Annular (e i)) ∧ ∃ count : ℕ → ℕ, StrictMono count ∧
    ∀ m, Invariant (span ℂ (e '' Iio (count m)))

theorem frames : ∃ e, AnnularRealBlocks e := by
  obtain ⟨P, hm, ht⟩ := ProbeBlock.exhaustion
  obtain ⟨b, count, hc, hP⟩ := adaptedBasis whiteBasis whiteBasis.orthonormal.linearIndependent
    (fun i => (P i).realSpace) (fun _ _ h => ProbeBlock.realSpace_mono (hm h))
    (fun i => (P i).realSpace_finite) (ProbeBlock.real_total ht)
  have hex (i : ℕ) : ∃ f, Annular f ∧ frameRep (b i) =ᵐ[volume] f := by
    obtain ⟨n,hn⟩ := hP (i+1)
    have hi : i < count (i+1) := lt_of_lt_of_le (Nat.lt_succ_self i) (hc.id_le _)
    have hu : b i ∈ (P n).realSpace := by rw [← hn]; exact subset_span ⟨i,hi,rfl⟩
    obtain ⟨f,hf,he⟩ := hu
    exact ⟨f, (P n).annular _ hf, he⟩
  choose e he hr using hex
  refine ⟨e, ⟨fun i => ⟨(he i).1, ?_⟩, fun i j => ?_, fun f hf h => ?_⟩, he, count, hc, fun m => ?_⟩
  · exact (realMate_congr (hr i)).symm.trans (((frame_real b).1 i).2.trans (hr i))
  · exact (realFrame_pair_congr (hr i) (hr j)).symm.trans ((frame_real b).2.1 i j)
  · exact (frame_real b).2.2 f hf fun i =>
      (realFrame_pair_congr (hr i) EventuallyEq.rfl).trans (h i)
  · obtain ⟨n,hn⟩ := hP m
    rw [(P n).complex_span he hr hn]
    exact (P n).stable

/-- Fix the epoch before choosing any reference or any experiment. -/
def prior : Prior where
  date := 1
  positive := one_pos
  e := frames.choose
  modes := ⟨frames.choose_spec.1, frames.choose_spec.2.1⟩
  count := frames.choose_spec.2.2.choose
  grows := frames.choose_spec.2.2.choose_spec.1

theorem complete : ScalarModel.BH.Composite.complete prior :=
  complete_of_invariant prior frames.choose_spec.2.2.choose_spec.2

end QG.Scalar.Geometry
