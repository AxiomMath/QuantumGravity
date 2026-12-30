import QG.Scalar.Geometry.Flow.RayHistory
import QG.Scalar.Geometry.Dirichlet.Agreement
import QG.Scalar.Geometry.Flow.WordNorm

/-! Actual history differentials obtained by composing qualified signed waits. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Classical

namespace QG.Scalar.Geometry
open ScalarModel QG.Boson Dirichlet Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem history_limit_congr {α : Type} {l : Filter α} {u : α → Amp} {v w : Amp}
    (h : L2Limit l u v) (he : v =ᵐ[volume] w) : L2Limit l u w := by
  refine ⟨⟨fun i => (h.1.1 i).ae_eq (he.mono fun k hk => congrFun hk i), ?_⟩,
    h.2.1, h.2.2.congr' ?_⟩
  · filter_upwards [h.1.2, he] with k hk hw
    simpa only [← hw] using hk
  · exact Eventually.of_forall fun _ => by
      simp only [normAmp, realFrame_pair_congr (EventuallyEq.rfl.sub he) (EventuallyEq.rfl.sub he)]

/-- The label ray has its exact label energy as derivative in every weighted
coordinate and in physical amplitude. -/
theorem rayDerivative_label (c : Constants) (z : Label) :
    RayDerivative c (fun h : ℝ => h • energyData c z) (energyData c z) := by
  let v := energyData c z
  have hv := Canonical.CarrierLabels.smoothLabels c z
  have hA := Fields.energy_toAmp c z
  have hq (h : ℝ) (hh : h ≠ 0) : variationQuotient h (h • v) ((0 : ℝ) • v) = v := by
    simp only [variationQuotient, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ hh, one_smul]
  refine ⟨⟨1, zero_lt_one, normAmp v, Real.sqrt_nonneg _, fun m => xNorm m v, ?_, ?_, ?_⟩,
    ⟨hv, hA⟩, ?_, ?_⟩
  · intro h hh
    exact ⟨fun m => x_smul h (hv m), fun m => by
      change xNorm m (h • v) ≤ xNorm m v
      rw [xNorm_smul h (hv m)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (xNorm_nonneg m v)⟩
  · intro h _
    change normAmp (h • v - (0 : ℝ) • v) ≤ normAmp v * |h|
    rw [zero_smul, sub_zero, ← xNorm_zero_eq_normAmp, xNorm_smul h (hv 0), xNorm_zero_eq_normAmp,
      mul_comm]
  · intro a b ha _ hb _
    change normAmp (variationQuotient a (a • v) ((0 : ℝ) • v) -
      variationQuotient b (b • v) ((0 : ℝ) • v)) ≤ _
    rw [hq a ha, hq b hb, sub_self, normAmp_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · intro m
    have hd := (hasDerivAt_id' (0 : ℝ)).smul_const (coordinates m v)
    apply (by simpa only [one_smul] using hd :
      HasDerivAt (fun h : ℝ => h • coordinates m v) (coordinates m v) 0).congr_of_eventuallyEq
    exact Eventually.of_forall fun h => coordinates_smul h (hv m)
  · have he : ∀ᶠ h in 𝓝[≠] (0 : ℝ), variationQuotient h (h • v) ((0 : ℝ) • v) = v := by
      filter_upwards [self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)) (a := 0)] with h hh
      exact hq h hh
    refine ⟨hA, he.mono (fun h hh => ?_), tendsto_const_nhds.congr' ?_⟩
    · change Amplitude (toAmp c (variationQuotient h (h • v) ((0 : ℝ) • v)))
      rw [hh]
      exact hA
    filter_upwards [he] with h hh
    change 0 = normAmp (toAmp c (variationQuotient h (h • v) ((0 : ℝ) • v)) - toAmp c v)
    rw [hh, sub_self, normAmp_zero]

/-- A fixed smooth kick preserves the ray derivative and its physical limit. -/
theorem RayDerivative.kick {c : Constants} {x : ℝ → Amp} {w k : Amp}
    (hx : RayDerivative c x w) (hk : SmoothEnergy k) :
    RayDerivative c (fun h => x h + k) w := by
  obtain ⟨ρ, hρ, L, hL, M, hM, hLip, hq⟩ := hx.control
  refine ⟨⟨ρ, hρ, L, hL, fun m => M m + xNorm m k, ?_, ?_, ?_⟩, hx.core, ?_, ?_⟩
  · intro h hh
    obtain ⟨hs, hm⟩ := hM h hh
    exact ⟨fun m => x_add (hs m) (hk m), fun m =>
      (xNorm_add_le (hs m) (hk m)).trans (add_le_add_left (hm m) _)⟩
  · simpa only [add_sub_add_right_eq_sub] using hLip
  · simpa only [variationQuotient, add_sub_add_right_eq_sub] using hq
  · intro m
    apply ((hx.strong m).add_const (coordinates m k)).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with h hh
    have hb : |h| < ρ := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hh
    exact coordinates_add ((hM h hb.le).1 m) (hk m)
  · simpa only [variationQuotient, add_sub_add_right_eq_sub] using hx.physical

/-- Follow the actual fixed kicks and signed waits of a history for a raw flow. -/
def followFlow (c : Constants) (flow : Amp → ℝ → Amp) (h : History) (y : Amp := 0) : Amp :=
  h.foldl (fun x a => flow (x + energyData c a.1) a.2) y

theorem followFlow_append (c : Constants) (flow : Amp → ℝ → Amp) (h : History)
    (a : Label × ℝ) (y : Amp) :
    followFlow c flow (h ++ [a]) y = flow (followFlow c flow h y + energyData c a.1) a.2 := by
  simp [followFlow, List.foldl_append]

/-- The actual restart of the raw flow at the stored wait index. -/
def restartFlow (c : Constants) (flow : Amp → ℝ → Amp) (h : History) (i : ℕ) : Amp :=
  followFlow c flow (h.take i) + energyData c (h[i]?.getD (0, 0)).1

/-- Each kick and signed wait is qualified along the raw unperturbed history. -/
def RegularFlowHistory (c : Constants) (flow : Amp → ℝ → Amp) (d τ : ℝ) (h : History) : Prop :=
  ∀ i : Fin h.length, SmoothEnergy (restartFlow c flow h i) ∧
    ∃ δ ∈ Ioc 0 d, xNorm 6 (restartFlow c flow h i) ≤ δ ∧ |h[i].2| ≤ τ / δ

private theorem regularFlowHistory_prefix {c : Constants} {flow : Amp → ℝ → Amp} {d τ : ℝ}
    {h : History} {a : Label × ℝ} (hh : RegularFlowHistory c flow d τ (h ++ [a])) :
    RegularFlowHistory c flow d τ h := by
  intro i
  have hi : (i : ℕ) < (h ++ [a]).length := by simp
  obtain ⟨hs, δ, hδ, hb, ht⟩ := hh ⟨i, hi⟩
  have hdata : restartFlow c flow (h ++ [a]) i = restartFlow c flow h i := by
    simp only [restartFlow, List.take_append_of_le_length i.isLt.le, List.getElem?_append_left i.isLt]
  change |(h ++ [a])[(i : ℕ)].2| ≤ τ / δ at ht
  rw [List.getElem_append_left i.isLt] at ht
  rw [hdata] at hs hb
  exact ⟨hs, δ, hδ, hb, ht⟩

private theorem regularFlowHistory_last {c : Constants} {flow : Amp → ℝ → Amp} {d τ : ℝ}
    {h : History} {a : Label × ℝ} (hh : RegularFlowHistory c flow d τ (h ++ [a])) :
    SmoothEnergy (followFlow c flow h + energyData c a.1) ∧
      ∃ δ ∈ Ioc 0 d, xNorm 6 (followFlow c flow h + energyData c a.1) ≤ δ ∧ |a.2| ≤ τ / δ := by
  have hi : h.length < (h ++ [a]).length := by simp
  obtain ⟨hs, δ, hδ, hb, ht⟩ := hh ⟨h.length, hi⟩
  have hdata : restartFlow c flow (h ++ [a]) h.length = followFlow c flow h + energyData c a.1 := by
    simp only [restartFlow, List.take_append_length, List.getElem?_append_right le_rfl,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have ha : (h ++ [a])[h.length] = a := by
    rw [List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_cons_zero]
  change |(h ++ [a])[h.length].2| ≤ τ / δ at ht
  rw [ha] at ht
  rw [hdata] at hs hb
  exact ⟨hs, δ, hδ, hb, ht⟩

/-- A common bound on signed-wait differentials multiplies along the actual raw
history. The tangent is chosen once for each history, independently of the label. -/
theorem historyDifferential {c : Constants} {flow : Amp → ℝ → Amp} {d τ K : ℝ}
    (hwait : WaitDerivative c flow d τ K) (_hK : 1 ≤ K) :
    ∃ S : History → ScalarModel.Tangent, ∀ h, RegularFlowHistory c flow d τ h →
      TangentBound (K ^ h.length) (S h) ∧ ∀ z,
        L2Limit (𝓝[≠] (0 : ℝ))
          (fun t => toAmp c (t⁻¹ • (followFlow c flow h (t • energyData c z) - followFlow c flow h)))
          ((S h).direct (amplitude c.hbar z)) := by
  have hstep (h : History) (a : Label × ℝ) : ∃ S : ScalarModel.Tangent,
      RegularFlowHistory c flow d τ (h ++ [a]) → TangentBound K S ∧
      ∀ (x : ℝ → Amp) (w : Amp), x 0 = followFlow c flow h + energyData c a.1 →
        RayDerivative c x w → ∃ v : Amp, RayDerivative c (fun t => flow (x t) a.2) v ∧
          S.direct (toAmp c w) =ᵐ[volume] toAmp c v := by
    by_cases hh : RegularFlowHistory c flow d τ (h ++ [a])
    · obtain ⟨hs, δ, hδ, hb, ht⟩ := regularFlowHistory_last hh
      obtain ⟨S, hS⟩ := hwait hδ hs hb ht
      exact ⟨S, fun _ => hS⟩
    · exact ⟨tangentId, fun h => (hh h).elim⟩
  choose step hstep using hstep
  have hfull (h : History) (hh : RegularFlowHistory c flow d τ h) :
      TangentBound (K ^ h.length) (historyTangent step h) ∧
      ∀ z, ∃ v, RayDerivative c (fun t => followFlow c flow h (t • energyData c z)) v ∧
        (historyTangent step h).direct (amplitude c.hbar z) =ᵐ[volume] toAmp c v := by
    induction h using List.reverseRecOn with
    | nil =>
      refine ⟨by simpa only [List.length_nil, pow_zero, historyTangent_nil] using tangentBound_id, ?_⟩
      intro z
      exact ⟨energyData c z, rayDerivative_label c z, (Fields.energy_toAmp_ae c z).symm⟩
    | append_singleton h a ih =>
      obtain ⟨hB, hv⟩ := ih (regularFlowHistory_prefix hh)
      obtain ⟨hBA, hA⟩ := hstep h a hh
      rw [historyTangent_append, List.length_append, List.length_singleton, pow_succ]
      refine ⟨tangentBound_comp hB hBA, ?_⟩
      intro z
      obtain ⟨v, hv, he⟩ := hv z
      have hk := hv.kick (Canonical.CarrierLabels.smoothLabels c a.1)
      obtain ⟨w, hw, hwe⟩ := hA _ _ (by simp only [zero_smul]) hk
      refine ⟨w, ?_, ?_⟩
      · simpa only [followFlow_append] using hw
      · obtain ⟨_, hB⟩ := (historyTangent step h).continuous.1
        exact (boundedReal_congr (step h a).continuous.1
          ((hB _ (amplitude_valid c.quantum z)).1) hv.core.2 he).trans hwe
  refine ⟨historyTangent step, fun h hh => ⟨(hfull h hh).1, fun z => ?_⟩⟩
  obtain ⟨v, hv, he⟩ := (hfull h hh).2 z
  simpa only [variationQuotient, zero_smul] using history_limit_congr hv.physical he.symm

/-- A canonical evolution with the signed-wait derivative linearizes all its
regular histories and satisfies the same bound in both amplitude directions. -/
theorem canonical_linearizes_of_waitDerivative {c : Constants} {C : Chart c}
    (e : Canonical.Evolution C) {K : ℝ} (hwait : WaitDerivative c e.flow e.small e.time K) (hK : 1 ≤ K) :
    ∃ S : History → ScalarModel.Tangent, Canonical.Linearizes e S ∧
      ∀ h, Canonical.Regular e h → TangentBound (K ^ h.length) (S h) := by
  have hregular (h : History) (hh : Canonical.Regular e h) :
      RegularFlowHistory c e.flow e.small e.time h := by
    intro i
    obtain ⟨hs, δ, hδ, hb, hd, ht⟩ := hh i
    exact ⟨hs, δ, ⟨hδ, by simpa only [add_zero] using hd⟩, hb,
      (le_div_iff₀ hδ).mpr (by simpa only [add_zero] using ht)⟩
  obtain ⟨S, hS⟩ := historyDifferential hwait hK
  exact ⟨S, fun h hh z => ⟨tangentRestarts e h hh z, (hS h (hregular h hh)).2 z⟩,
    fun h hh => (hS h (hregular h hh)).1⟩

end QG.Scalar.Geometry
