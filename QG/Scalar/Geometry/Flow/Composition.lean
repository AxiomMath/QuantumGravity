import QG.Canonical.Evolution
import QG.Boson.AmpSpace
import QG.Scalar.Fields.Operators.Restart

/-! Composition and a.e. inverse transport of actual history tangents. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Classical

namespace QG.Scalar.Geometry

open ScalarModel QG.Boson
variable {c : Constants} {C : Chart c}

private theorem amplitude_congr {f g : Amp} (he : f =ᵐ[volume] g) (hf : Amplitude f) :
    Amplitude g := by
  refine ⟨fun j => (memLp_congr_ae (he.fun_comp fun v => v j)).mp (hf.1 j), ?_⟩
  filter_upwards [hf.2, he] with k hk hfg
  simpa only [← hfg] using hk

private theorem norm_congr {f g : Amp} (h : f =ᵐ[volume] g) : normAmp f = normAmp g := by
  simp only [normAmp, realFrame_pair_congr h h]

theorem norm_eq_zero_ae {f : Amp} (hf : Amplitude f) (h : normAmp f = 0) :
    f =ᵐ[volume] 0 := by
  have hz : ampLp f = 0 := norm_eq_zero.mp ((ampLp_norm hf).trans h)
  exact (frameRep_ampLp hf).symm.trans (hz ▸ realFrame_rep_zero)

private theorem boundedReal_amp {F : Amp → Amp} (h : BoundedReal F) {f : Amp}
    (hf : Amplitude f) : Amplitude (F f) := by
  obtain ⟨_, hB⟩ := h
  exact (hB f hf).1

private theorem boundedReal_sub {F : Amp → Amp} (h : BoundedReal F) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) : F (f-g) =ᵐ[volume] F f - F g := by
  obtain ⟨_, hB⟩ := h
  simpa only [neg_one_smul, neg_add_eq_sub] using (hB g hg).2.2 f hf (-1)

/-- Bounded real-linear maps respect the Lebesgue a.e. amplitude classes. -/
theorem boundedReal_congr {F : Amp → Amp} (h : BoundedReal F) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (he : f =ᵐ[volume] g) :
    F f =ᵐ[volume] F g := by
  obtain ⟨B, hB⟩ := h
  have hnorm : normAmp (f-g) = 0 := by
    have he' : f-g =ᵐ[volume] 0 := by
      filter_upwards [he] with k hk
      simp only [Pi.sub_apply, hk, sub_self, Pi.zero_apply]
    rw [norm_congr he', normAmp_zero]
  have hnorm' : normAmp (F (f-g)) = 0 := by
    have hle := (hB (f-g) (amplitude_sub hf hg)).2.1
    rw [hnorm, mul_zero] at hle
    exact le_antisymm hle (Real.sqrt_nonneg _)
  have hzero := norm_eq_zero_ae ((hB _ (amplitude_sub hf hg)).1) hnorm'
  have hsub := (boundedReal_sub ⟨B, hB⟩ hf hg).symm.trans hzero
  filter_upwards [hsub] with k hk
  exact sub_eq_zero.mp hk

/-- Bounded real-linear maps transport the L² first-variation limit. -/
theorem boundedReal_limit {F : Amp → Amp} (h : BoundedReal F)
    {α : Type} {l : Filter α} {u : α → Amp} {v : Amp} (hu : L2Limit l u v) :
    L2Limit l (fun i => F (u i)) (F v) := by
  obtain ⟨B, hB⟩ := h
  have hBlim : Tendsto (fun i => B * normAmp (u i-v)) l (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hu.2.2
  refine ⟨(hB v hu.1).1, hu.2.1.mono (fun i hi => (hB (u i) hi).1), ?_⟩
  apply squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) _ hBlim
  filter_upwards [hu.2.1] with i hi
  change normAmp (F (u i) - F v) ≤ B * normAmp (u i - v)
  rw [← norm_congr (boundedReal_sub ⟨B, hB⟩ hi hu.1)]
  exact (hB _ (amplitude_sub hi hu.1)).2.1

private theorem boundedReal_comp {F G : Amp → Amp} (hF : BoundedReal F) (hG : BoundedReal G) :
    BoundedReal (F ∘ G) := by
  obtain ⟨A, hA⟩ := hF
  obtain ⟨B, hB⟩ := hG
  let A' := max 1 A
  have hA' (f : Amp) (hf : Amplitude f) : normAmp (F f) ≤ A' * normAmp f :=
    (hA f hf).2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  refine ⟨A' * B, fun f hf => ⟨(hA _ (hB f hf).1).1, ?_, ?_⟩⟩
  · calc
      normAmp (F (G f)) ≤ A' * normAmp (G f) := hA' _ (hB f hf).1
      _ ≤ A' * (B * normAmp f) := mul_le_mul_of_nonneg_left (hB f hf).2.1
        (zero_le_one.trans (le_max_left _ _))
      _ = (A' * B) * normAmp f := (mul_assoc _ _ _).symm
  · intro g hg a
    have hcomp := (hB f hf).2.2 g hg a
    have hvalid := (hB (a • f + g) (amplitude_add (by
      exact_mod_cast amplitude_smul (a : ℂ) hf) hg)).1
    exact (boundedReal_congr ⟨A, hA⟩ hvalid (amplitude_congr hcomp hvalid) hcomp).trans
      ((hA _ (hB f hf).1).2.2 _ (hB g hg).1 a)

/-- The tangent of an addition at fixed prescribed data. -/
def tangentId : Tangent where
  direct := id
  inverse := id
  continuous := by
    have h : BoundedReal id := ⟨1, fun f hf => ⟨hf, by simp, fun _ _ _ => EventuallyEq.rfl⟩⟩
    exact ⟨h, h⟩
  onto := fun _ _ => ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩
  symplectic := fun _ _ _ _ => rfl

/-- Apply the first tangent, then the second. The inverse acts in reverse order. -/
def tangentComp (S T : Tangent) : Tangent where
  direct := T.direct ∘ S.direct
  inverse := S.inverse ∘ T.inverse
  continuous := ⟨boundedReal_comp T.continuous.1 S.continuous.1,
    boundedReal_comp S.continuous.2 T.continuous.2⟩
  onto := by
    intro f hf
    have hTi := boundedReal_amp T.continuous.2 hf
    have hSd := boundedReal_amp S.continuous.1 hf
    refine ⟨?_, ?_⟩
    · exact (boundedReal_congr T.continuous.1
        (boundedReal_amp S.continuous.1 (boundedReal_amp S.continuous.2 hTi))
        hTi (S.onto _ hTi).1).trans (T.onto f hf).1
    · exact (boundedReal_congr S.continuous.2
        (boundedReal_amp T.continuous.2 (boundedReal_amp T.continuous.1 hSd))
        hSd (T.onto _ hSd).2).trans (S.onto f hf).2
  symplectic := by
    intro f g hf hg
    exact (T.symplectic _ _ (boundedReal_amp S.continuous.1 hf)
      (boundedReal_amp S.continuous.1 hg)).trans (S.symplectic _ _ hf hg)

/-- The inverse is itself a bounded real-linear symplectic tangent. -/
def tangentInv (S : Tangent) : Tangent where
  direct := S.inverse
  inverse := S.direct
  continuous := S.continuous.symm
  onto := fun f hf => (S.onto f hf).symm
  symplectic := by
    intro f g hf hg
    have hs := S.symplectic _ _ (boundedReal_amp S.continuous.2 hf)
      (boundedReal_amp S.continuous.2 hg)
    rw [realFrame_pair_congr (S.onto f hf).1 (S.onto g hg).1] at hs
    exact hs.symm

theorem tangentInv_comp (S T : Tangent) :
    tangentInv (tangentComp S T) = tangentComp (tangentInv T) (tangentInv S) := rfl

/-- A common bound on the direct and inverse amplitude maps. -/
def TangentBound (B : ℝ) (S : Tangent) : Prop :=
  1 ≤ B ∧ ∀ f, Amplitude f →
    normAmp (S.direct f) ≤ B * normAmp f ∧ normAmp (S.inverse f) ≤ B * normAmp f

theorem tangentBound_exists (S : Tangent) : ∃ B, TangentBound B S := by
  obtain ⟨A, hA⟩ := S.continuous.1
  obtain ⟨B, hB⟩ := S.continuous.2
  refine ⟨max 1 (max A B), le_max_left _ _, fun f hf => ⟨?_, ?_⟩⟩
  · exact (hA f hf).2.1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left A B).trans (le_max_right 1 _)) (Real.sqrt_nonneg _))
  · exact (hB f hf).2.1.trans (mul_le_mul_of_nonneg_right
      ((le_max_right A B).trans (le_max_right 1 _)) (Real.sqrt_nonneg _))

theorem tangentBound_id : TangentBound 1 tangentId := ⟨le_rfl, fun _ _ => by simp [tangentId]⟩

theorem tangentBound_comp {A B : ℝ} {S T : Tangent} (hS : TangentBound A S)
    (hT : TangentBound B T) : TangentBound (A*B) (tangentComp S T) := by
  refine ⟨one_le_mul_of_one_le_of_one_le hS.1 hT.1, fun f hf => ⟨?_, ?_⟩⟩
  · calc
      normAmp (T.direct (S.direct f)) ≤ B * normAmp (S.direct f) :=
        (hT.2 _ (boundedReal_amp S.continuous.1 hf)).1
      _ ≤ B * (A * normAmp f) := mul_le_mul_of_nonneg_left (hS.2 f hf).1 (zero_le_one.trans hT.1)
      _ = (A*B) * normAmp f := by ring
  · calc
      normAmp (S.inverse (T.inverse f)) ≤ A * normAmp (T.inverse f) :=
        (hS.2 _ (boundedReal_amp T.continuous.2 hf)).2
      _ ≤ A * (B * normAmp f) := mul_le_mul_of_nonneg_left (hT.2 f hf).2 (zero_le_one.trans hS.1)
      _ = (A*B) * normAmp f := (mul_assoc _ _ _).symm

private theorem norm_add_le_amp {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    normAmp (f+g) ≤ normAmp f + normAmp g := by
  rw [← ampLp_norm (amplitude_add hf hg), ampLp_add hf hg, ← ampLp_norm hf, ← ampLp_norm hg]
  exact norm_add_le _ _

private theorem L2Limit_add {α : Type} {l : Filter α} {u w : α → Amp} {v x : Amp}
    (hu : L2Limit l u v) (hw : L2Limit l w x) : L2Limit l (fun i => u i + w i) (v+x) := by
  have ht : Tendsto (fun i => normAmp (u i-v) + normAmp (w i-x)) l (𝓝 0) := by
    simpa only [add_zero] using hu.2.2.add hw.2.2
  refine ⟨amplitude_add hu.1 hw.1, ?_, ?_⟩
  · filter_upwards [hu.2.1, hw.2.1] with i hi hj using amplitude_add hi hj
  · apply squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) _ ht
    filter_upwards [hu.2.1, hw.2.1] with i hi hj
    change normAmp (u i + w i - (v+x)) ≤ normAmp (u i-v) + normAmp (w i-x)
    have he : u i + w i - (v+x) = (u i-v) + (w i-x) := by abel
    rw [he]
    exact norm_add_le_amp (amplitude_sub hi hu.1) (amplitude_sub hj hw.1)

/-- If a step sends the incoming variation through its tangent up to a vanishing
L² remainder, it sends the actual limit through that same tangent. -/
theorem stepVariationLimit {α : Type} {l : Filter α} {u w : α → Amp} {v : Amp}
    (S : Tangent) (hu : L2Limit l u v)
    (hstep : L2Limit l (fun i => w i - S.direct (u i)) 0) : L2Limit l w (S.direct v) := by
  simpa only [sub_add_cancel, zero_add] using L2Limit_add hstep (boundedReal_limit S.continuous.1 hu)

/-- A vanishing coefficient multiplying the bounded incoming quotients gives
an actual L² remainder estimate. This applies to a differentiable step map
stated on its reachable data. -/
theorem stepVariationLimit_of_estimate {α : Type} {l : Filter α} {u w : α → Amp} {v : Amp}
    (S : Tangent) (hu : L2Limit l u v) (hw : ∀ᶠ i in l, Amplitude (w i))
    {err : α → ℝ} (herr : Tendsto err l (𝓝 0))
    (hest : ∀ᶠ i in l, normAmp (w i - S.direct (u i)) ≤ |err i| * normAmp (u i)) :
    L2Limit l w (S.direct v) := by
  apply stepVariationLimit S hu
  refine ⟨zero_amplitude, ?_, ?_⟩
  · filter_upwards [hw, hu.2.1] with i hi hj
    exact amplitude_sub hi (boundedReal_amp S.continuous.1 hj)
  · have ht : Tendsto (fun i => |err i| * (normAmp v + 1)) l (𝓝 0) := by
      have ha : Tendsto (fun i => |err i|) l (𝓝 0) := by
        simpa only [Function.comp_def, abs_zero] using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.comp herr
      simpa only [zero_mul] using ha.mul_const (normAmp v + 1)
    have hnear : ∀ᶠ i in l, normAmp (u i-v) < 1 := hu.2.2.eventually (gt_mem_nhds zero_lt_one)
    apply squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) _ ht
    filter_upwards [hest, hu.2.1, hnear] with i hi hj hk
    change normAmp (w i - S.direct (u i) - 0) ≤ |err i| * (normAmp v + 1)
    rw [sub_zero]
    refine hi.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    calc
      normAmp (u i) = normAmp (v + (u i-v)) := by rw [add_sub_cancel]
      _ ≤ normAmp v + normAmp (u i-v) := norm_add_le_amp hu.1 (amplitude_sub hj hu.1)
      _ ≤ normAmp v + 1 := add_le_add_right hk.le _

private theorem L2Limit_target_congr {α : Type} {l : Filter α} {u : α → Amp} {v w : Amp}
    (h : L2Limit l u v) (he : v =ᵐ[volume] w) : L2Limit l u w := by
  refine ⟨amplitude_congr he h.1, h.2.1, h.2.2.congr' ?_⟩
  exact Eventually.of_forall fun i => norm_congr (EventuallyEq.rfl.sub he)

/-- The transported inverse recovers the initial variation in L². -/
theorem inverseVariationLimit {α : Type} {l : Filter α} {u : α → Amp} {v : Amp}
    (S : Tangent) (hv : Amplitude v) (hu : L2Limit l u (S.direct v)) :
    L2Limit l (fun i => S.inverse (u i)) v :=
  L2Limit_target_congr (boundedReal_limit S.continuous.2 hu) (S.onto v hv).2

/-- The true addition feeds the last wait in the fold. The same formula holds
with arbitrary perturbed initial data. -/
theorem followAppendWait (e : Canonical.Evolution C) (h : History) (a : Label × ℝ) (y : Amp) :
    Canonical.follow e (h ++ [a]) y = e.flow (Canonical.follow e h y + energyData c a.1) a.2 := by
  simp [Canonical.follow, List.foldl_append]

/-- The restart before the last wait is the actual prefix plus the fixed kick. Its
qualification is tested on this sum and on the stored signed duration. -/
theorem qualifiedAppendWait (e : Canonical.Evolution C) {h : History} {a : Label × ℝ}
    (hh : Canonical.Regular e (h ++ [a])) :
    SmoothEnergy (Canonical.follow e h + energyData c a.1) ∧
      ∃ δ ∈ Set.Ioc 0 e.small, xNorm 6 (Canonical.follow e h + energyData c a.1) ≤ δ ∧
        |a.2| ≤ e.time/δ := by
  have hi : h.length < (h ++ [a]).length := by simp
  have hdata : Canonical.restart e (h ++ [a]) h.length = Canonical.follow e h + energyData c a.1 := by
    simp only [Canonical.restart, List.take_append_length, List.getElem?_append_right le_rfl,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hwait : (h ++ [a])[h.length] = a := by
    rw [List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_cons_zero]
  obtain ⟨hsm, δ, hδ, hsize, hsmall, htime⟩ := hh ⟨h.length, hi⟩
  change |(h ++ [a])[h.length].2| * δ + 0 ≤ e.time at htime
  rw [hwait, add_zero] at htime
  rw [hdata] at hsm hsize
  exact ⟨hsm, δ, ⟨hδ, by simpa only [add_zero] using hsmall⟩, hsize, (le_div_iff₀ hδ).mpr htime⟩

/-- The perturbation of a fixed addition passes through in the same coordinates. -/
theorem kickVariation (e : Canonical.Evolution C) (h : History) (z n : Label) (t : ℝ) :
    toAmp c (t⁻¹ • ((Canonical.follow e h (t • energyData c z) + energyData c n) -
      (Canonical.follow e h + energyData c n))) =
      toAmp c (t⁻¹ • (Canonical.follow e h (t • energyData c z) - Canonical.follow e h)) := by
  rw [add_sub_add_right_eq_sub]

private theorem regularAppendLeft (e : Canonical.Evolution C) {h d : History}
    (hd : Canonical.Regular e (h ++ d)) : Canonical.Regular e h := by
  intro i
  have hi : (i : ℕ) < (h ++ d).length := by simp; omega
  have her : Canonical.restart e (h ++ d) i = Canonical.restart e h i := by
    simp only [Canonical.restart, List.take_append_of_le_length i.isLt.le,
      List.getElem?_append_left i.isLt]
  obtain ⟨hsm, δ, hδ, hsize, hsmall, hwait⟩ := hd ⟨i, hi⟩
  change |(h ++ d)[(i : ℕ)].2| * δ + 0 ≤ e.time at hwait
  rw [List.getElem_append_left i.isLt] at hwait
  rw [her] at hsm hsize
  exact ⟨hsm, δ, hδ, hsize, hsmall, hwait⟩

private def historyTangentFold (step : History → Label × ℝ → Tangent) (h : History) :
    History × Tangent :=
  h.foldl (fun p a => (p.1 ++ [a], tangentComp p.2 (step p.1 a))) ([], tangentId)

private theorem historyTangentFold_history (step : History → Label × ℝ → Tangent) (h : History) :
    (historyTangentFold step h).1 = h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h a ih => simp [historyTangentFold, List.foldl_append] at ih ⊢; rw [ih]

/-- Compose the tangents of the actual waits in chronological list order. -/
def historyTangent (step : History → Label × ℝ → Tangent) (h : History) : Tangent :=
  (historyTangentFold step h).2

@[simp] theorem historyTangent_nil (step : History → Label × ℝ → Tangent) :
    historyTangent step [] = tangentId := rfl

theorem historyTangent_append (step : History → Label × ℝ → Tangent) (h : History)
    (a : Label × ℝ) :
    historyTangent step (h ++ [a]) = tangentComp (historyTangent step h) (step h a) := by
  have hprefix := historyTangentFold_history step h
  simpa only [historyTangent, historyTangentFold, List.foldl_append, List.foldl_cons, List.foldl_nil]
    using congrArg (fun p => tangentComp (historyTangent step h) (step p a)) hprefix

/-- The inverse cancels the last actual wait first and then the prefix. -/
theorem historyTangent_inverse_append (step : History → Label × ℝ → Tangent) (h : History)
    (a : Label × ℝ) (f : Amp) (hf : Amplitude f) :
    (historyTangent step (h ++ [a])).inverse ((step h a).direct f) =ᵐ[volume]
      (historyTangent step h).inverse f := by
  rw [historyTangent_append]
  exact boundedReal_congr (historyTangent step h).continuous.2
    (boundedReal_amp (step h a).continuous.2 (boundedReal_amp (step h a).continuous.1 hf))
    hf ((step h a).onto f hf).2

/-- A uniform per-wait bound gives the same product estimate for the full direct
and inverse tangent. -/
theorem historyTangent_bound (e : Canonical.Evolution C) {B : ℝ}
    {step : History → Label × ℝ → Tangent}
    (hstep : ∀ h a, Canonical.Regular e (h ++ [a]) → TangentBound B (step h a))
    {h : History} (hh : Canonical.Regular e h) : TangentBound (B ^ h.length) (historyTangent step h) := by
  induction h using List.reverseRecOn with
  | nil => simpa only [List.length_nil, pow_zero, historyTangent_nil] using tangentBound_id
  | append_singleton h a ih =>
    rw [historyTangent_append, List.length_append, List.length_singleton, pow_succ]
    exact tangentBound_comp (ih (regularAppendLeft e hh)) (hstep _ _ hh)

/-- Difference quotients are taken in amplitude coordinates after the actual
folded evolution, with no independently varied path in a suffix. -/
def historyVariation (e : Canonical.Evolution C) (h : History) (z : Label) (t : ℝ) : Amp :=
  toAmp c (t⁻¹ • (Canonical.follow e h (t • energyData c z) - Canonical.follow e h))

/-- The first-order error at the actual signed wait, applied to the actual
incoming perturbation. The fixed addition leaves that perturbation unchanged. -/
def StepLinearizes (e : Canonical.Evolution C) (h : History) (a : Label × ℝ) (S : Tangent) : Prop :=
  ∀ z, L2Limit (𝓝[≠] (0 : ℝ))
    (fun t => historyVariation e (h ++ [a]) z t - S.direct (historyVariation e h z t)) 0

private theorem emptyHistoryVariation (e : Canonical.Evolution C) (z : Label) :
    L2Limit (𝓝[≠] (0 : ℝ)) (historyVariation e [] z) (amplitude c.hbar z) := by
  have hf := amplitude_valid c.quantum z
  have ha : ∀ᶠ t in 𝓝[≠] (0 : ℝ), historyVariation e [] z t =ᵐ[volume] amplitude c.hbar z := by
    filter_upwards [self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)) (a := 0)] with t ht
    have hne : t ≠ 0 := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using ht
    simpa only [historyVariation, Canonical.follow, List.foldl_nil, sub_zero, smul_smul,
      inv_mul_cancel₀ hne, one_smul] using Fields.energy_toAmp_ae c z
  refine ⟨hf, ha.mono (fun _ ht => amplitude_congr ht.symm hf), ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ha] with t ht
  rw [norm_congr (ht.sub EventuallyEq.rfl), sub_self, normAmp_zero]

/-- A step supplies its first variation on the actual incoming curves of all
prescribed initial additions. -/
def StepTransports (e : Canonical.Evolution C) (h : History) (a : Label × ℝ) (S : Tangent) : Prop :=
  ∀ z v, L2Limit (𝓝[≠] (0 : ℝ)) (historyVariation e h z) v →
    L2Limit (𝓝[≠] (0 : ℝ)) (historyVariation e (h ++ [a]) z) (S.direct v)

theorem StepLinearizes.transports {e : Canonical.Evolution C} {h : History} {a : Label × ℝ}
    {S : Tangent} (hS : StepLinearizes e h a S) : StepTransports e h a S :=
  fun z _ hv => stepVariationLimit S hv (hS z)

/-- Actual first-order transport on each qualified wait gives the first
variation of each regular history and the inverse transport of that variation. -/
theorem historyTangent_of_transport (e : Canonical.Evolution C) {step : History → Label × ℝ → Tangent}
    (hstep : ∀ h a, Canonical.Regular e (h ++ [a]) → StepTransports e h a (step h a))
    {h : History} (hh : Canonical.Regular e h) (z : Label) :
    L2Limit (𝓝[≠] (0 : ℝ)) (historyVariation e h z)
      ((historyTangent step h).direct (amplitude c.hbar z)) ∧
    L2Limit (𝓝[≠] (0 : ℝ)) (fun t => (historyTangent step h).inverse (historyVariation e h z t))
      (amplitude c.hbar z) := by
  suffices hf : L2Limit (𝓝[≠] (0 : ℝ)) (historyVariation e h z)
      ((historyTangent step h).direct (amplitude c.hbar z)) from
    ⟨hf, inverseVariationLimit _ (amplitude_valid c.quantum z) hf⟩
  induction h using List.reverseRecOn with
  | nil => exact emptyHistoryVariation e z
  | append_singleton h a ih =>
    rw [historyTangent_append]
    exact hstep _ _ hh z _ (ih (regularAppendLeft e hh))

/-- The first-order remainder test suffices on the actual reachable curves. -/
theorem historyTangent_linearizes (e : Canonical.Evolution C) {step : History → Label × ℝ → Tangent}
    (hstep : ∀ h a, Canonical.Regular e (h ++ [a]) → StepLinearizes e h a (step h a))
    {h : History} (hh : Canonical.Regular e h) (z : Label) :
    L2Limit (𝓝[≠] (0 : ℝ)) (historyVariation e h z)
      ((historyTangent step h).direct (amplitude c.hbar z)) ∧
    L2Limit (𝓝[≠] (0 : ℝ)) (fun t => (historyTangent step h).inverse (historyVariation e h z t))
      (amplitude c.hbar z) :=
  historyTangent_of_transport e (fun h a ha => (hstep h a ha).transports) hh z

/-- Supply the canonical linearization once the same history also has the
required buffered neighborhoods at its regular starts. -/
theorem historyTangent_canonicalLinearizes (e : Canonical.Evolution C)
    {step : History → Label × ℝ → Tangent}
    (hstep : ∀ h a, Canonical.Regular e (h ++ [a]) → StepLinearizes e h a (step h a))
    (hbuffer : ∀ h, Canonical.Regular e h → ∀ z, Canonical.TangentRestarts e h z) :
    Canonical.Linearizes e (historyTangent step) :=
  fun h hh z => ⟨hbuffer h hh z, (historyTangent_linearizes e hstep hh z).1⟩

/-- Tangents need only be supplied at the actual qualified restarts. Choosing
one there and composing them gives a single canonical tangent on histories. -/
theorem exists_historyTangent (e : Canonical.Evolution C)
    (hstep : ∀ h a, Canonical.Regular e (h ++ [a]) → ∃ S, StepTransports e h a S)
    (hbuffer : ∀ h, Canonical.Regular e h → ∀ z, Canonical.TangentRestarts e h z) :
    ∃ S : History → Tangent, Canonical.Linearizes e S ∧
      ∀ h, Canonical.Regular e h → ∀ z,
        L2Limit (𝓝[≠] (0 : ℝ)) (fun t => (S h).inverse (historyVariation e h z t)) (amplitude c.hbar z) := by
  let step (h : History) (a : Label × ℝ) : Tangent :=
    if hh : Canonical.Regular e (h ++ [a]) then (hstep h a hh).choose else tangentId
  have hs h a (hh : Canonical.Regular e (h ++ [a])) : StepTransports e h a (step h a) := by
    simpa only [step, dite_eq_left hh] using (hstep h a hh).choose_spec
  exact ⟨historyTangent step, fun h hh z => ⟨hbuffer h hh z,
    (historyTangent_of_transport e hs hh z).1⟩,
    fun _ hh z => (historyTangent_of_transport e hs hh z).2⟩

end QG.Scalar.Geometry
