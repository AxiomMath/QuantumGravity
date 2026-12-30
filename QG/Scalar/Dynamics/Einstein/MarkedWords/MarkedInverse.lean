import QG.Scalar.Fields.Operators.MarkedReachedRms
import QG.Scalar.Integration.Charts.RegisteredMarkedWait
import QG.Scalar.Integration.Experiments.RegisteredCommonChart

/-! On the common signed Einstein slab, the inverse tangent on physical
amplitudes is bounded at every mark of a good family. -/

noncomputable section

open Set
open scoped Interval

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Witness Fields QG.Approximation
open _root_.QG.Scalar.Geometry (EinsteinFlow solveEinsteinFlow)
open _root_.QG.Scalar.Geometry.DifferenceProof (mapValid normCongr)
open private prefixAt_eq_atDate from QG.Scalar.Fields.Operators.MarkedReachedRms
open private prefixAt_eq from QG.Scalar.Geometry.Spacetime.Restart
open private norm_add_le_amp from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c}

/-- Each stored wait costs at most the signed Green transport constant,
including when its closing face is replaced by an earlier signed date. -/
theorem markedInverse_le_pow_of_signedGreen (e : Canonical.Background x)
    (S : History → Tangent) (hS : Canonical.Linearizes e S) {F : EinsteinFlow c}
    {K : ℝ} (hK : 1 ≤ K) (hGreen : QG.Scalar.Integration.SignedGreen F e K)
    {d : History} (hd : Canonical.Regular e d) {h : History} (hh : Mark d h)
    {f : Amp} (hf : Amplitude f) :
    normAmp ((S h).inverse f) ≤ K ^ d.length * normAmp f := by
  have hEmpty {a : Amp} (ha : Amplitude a) : normAmp ((S []).inverse a) = normAmp a :=
    normCongr (QG.Scalar.Integration.instantaneous_inverse_tangent e hS (Canonical.emptyRegular e) (by simp) ha)
  have hStep {i : ℕ} (hi : i < d.length)
      (hPrev : ∀ a, Amplitude a → normAmp ((S (d.take i)).inverse a) ≤ K ^ i * normAmp a)
      {t : ℝ} (ht : t ∈ uIcc 0 (waitTime d i)) {a : Amp} (ha : Amplitude a) :
      normAmp ((S (atDate d i t)).inverse a) ≤ K ^ (i + 1) * normAmp a := by
    obtain ⟨R,hR,_,hFactor,_⟩ := hGreen hd hi
    have hEq := normCongr (hFactor S hS t ht a ha)
    calc
      _ = normAmp ((S (d.take i)).inverse ((R t).inverse a)) := hEq
      _ ≤ K ^ i * normAmp ((R t).inverse a) := hPrev _ (mapValid (R t).continuous.2 ha)
      _ ≤ K ^ i * (K * normAmp a) :=
        mul_le_mul_of_nonneg_left (((hR t ht).2 a ha).2) (pow_nonneg (zero_le_one.trans hK) i)
      _ = K ^ (i + 1) * normAmp a := by rw [pow_succ,mul_assoc]
  have hPrefix (i : ℕ) (hi : i ≤ d.length) :
      ∀ a, Amplitude a → normAmp ((S (d.take i)).inverse a) ≤ K ^ i * normAmp a := by
    induction i with
    | zero =>
      intro a ha
      simp only [List.take_zero,hEmpty ha,pow_zero,one_mul,le_refl]
    | succ i ih =>
      have hi' := Nat.lt_of_succ_le hi
      have hOne : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
      have hClose : atDate d i (waitTime d i) = d.take (i + 1) := by
        rw [← (by simpa only [one_mul] using (prefixAt_eq_atDate d i hOne).2 :
          prefixAt d i 1 = atDate d i (waitTime d i))]
        rw [prefixAt_eq d hi',List.take_succ_eq_append_getElem hi']
        simp only [one_mul,Prod.mk.eta]
      intro a ha
      rw [← hClose]
      exact hStep hi' (ih hi'.le) right_mem_uIcc ha
  rcases hh with rfl | ⟨i,hi,s,hs,rfl⟩
  · rw [hEmpty hf]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ hK)
  · obtain ⟨ht,he⟩ := prefixAt_eq_atDate d i hs
    rw [he]
    refine (hStep hi (hPrefix i hi.le) ht hf).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (Nat.succ_le_of_lt hi))
      (Real.sqrt_nonneg _)

/-- The common history length of a compact family gives a single inverse
bound. The regular singleton branch uses its own length and the same
closed signed transport, including boundary waits. -/
theorem markedInverseBound_of_signedGreen (e : Canonical.Background x)
    (S : History → Tangent) (hS : Canonical.Linearizes e S) {F : EinsteinFlow c}
    {K : ℝ} (hK : 1 ≤ K) (hGreen : QG.Scalar.Integration.SignedGreen F e K)
    {U : Set History} (hU : Canonical.GoodFamily e U) :
    ∃ B ≥ 1, ∀ d ∈ U, ∀ h, Mark d h → ∀ f, Amplitude f →
      normAmp ((S h).inverse f) ≤ B * normAmp f := by
  have hLength : ∃ n : ℕ, ∀ d ∈ U, d.length = n := by
    rcases hU with hU | ⟨d,_,rfl⟩
    · obtain ⟨n,P,_,rfl⟩ := hU.1
      refine ⟨n,?_⟩
      rintro _ ⟨a,_,rfl⟩
      exact List.length_ofFn
    · exact ⟨d.length, fun b hb => congrArg List.length (show b = d from hb)⟩
  obtain ⟨n,hn⟩ := hLength
  refine ⟨K ^ n,one_le_pow₀ hK,fun d hd h hh f hf => ?_⟩
  simpa only [hn d hd] using
    markedInverse_le_pow_of_signedGreen e S hS hK hGreen (goodFamily_regular e hU hd) hh hf

/-- The selected slab already carries the required signed Green transport
on its original chart, with no further restrictions on size or duration. -/
theorem markedInverseBound {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {U : Set History} (hU : Canonical.GoodFamily D.e U) :
    ∃ B ≥ 1, ∀ d ∈ U, ∀ h, Mark d h → ∀ f, Amplitude f →
      normAmp ((D.S h).inverse f) ≤ B * normAmp f :=
  markedInverseBound_of_signedGreen (x := (elementaryInputs c).witness)
    D.e D.S D.linearizes D.greenPos
    (D.green (x := (elementaryInputs c).witness) D.e rfl rfl le_rfl le_rfl le_rfl) hU

/-- The same inverse bound applies on the actual registered final cut at
the smaller common chart radius, with the original history tangent. -/
theorem registeredMarkedInverseBound {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)
    {U : Set History} (hU : Canonical.GoodFamily (D.background F p o) U) :
    ∃ B ≥ 1, ∀ d ∈ U, ∀ h, Mark d h → ∀ f, Amplitude f →
      normAmp ((D.S h).inverse f) ≤ B * normAmp f :=
  markedInverseBound_of_signedGreen (D.background F p o) D.S D.linearizes D.greenPos
    (D.green (D.background F p o) rfl rfl le_rfl le_rfl le_rfl) hU

/-- The actual coherent column for a marked zip has an amplitude label
whose norm is bounded by the same constant times the fixed probe-norm sum. -/
theorem markedInverseZipBound (S : History → Tangent) {d : History} {B : ℝ}
    (hBound : ∀ h, Mark d h → ∀ f, Amplitude f →
      normAmp ((S h).inverse f) ≤ B * normAmp f)
    (F : List Amp) (hF : ∀ f ∈ F, Amplitude f)
    (h : List History) (hLen : h.length = F.length) (hMark : ∀ a ∈ h, Mark d a) :
    let g := ((h.zip F).map fun a => (S a.1).inverse a.2).sum
    Amplitude g ∧ normAmp g ≤ B * (F.map normAmp).sum := by
  let g (a : History × Amp) := (S a.1).inverse a.2
  have hSum (s : List (History × Amp)) (hs : ∀ a ∈ s, Mark d a.1 ∧ Amplitude a.2) :
      Amplitude (s.map g).sum ∧ normAmp (s.map g).sum ≤ B * (s.map (normAmp ∘ Prod.snd)).sum := by
    induction s with
    | nil => simpa only [List.map_nil,List.sum_nil,normAmp_zero,mul_zero,le_refl,and_true] using
        (zero_amplitude : Amplitude (0 : Amp))
    | cons a s ih =>
      obtain ⟨ha,hf⟩ := hs a List.mem_cons_self
      obtain ⟨hsa,hNorm⟩ := ih fun b hb => hs b (List.mem_cons_of_mem _ hb)
      have hg := mapValid (S a.1).continuous.2 hf
      refine ⟨amplitude_add hg hsa,?_⟩
      simp only [List.map_cons,List.sum_cons,Function.comp_apply,mul_add]
      exact (norm_add_le_amp hg hsa).trans (add_le_add (hBound a.1 ha a.2 hf) hNorm)
  have hActual := hSum (h.zip F) fun a ha => by
    obtain ⟨hh,hf⟩ := List.of_mem_zip ha
    exact ⟨hMark a.1 hh,hF a.2 hf⟩
  rwa [← List.map_map,List.map_snd_zip hLen.ge] at hActual

end QG.Scalar.Dynamics.Einstein
