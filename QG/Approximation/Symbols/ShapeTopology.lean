import QG.Approximation.Symbols.Growth

/-! Joint continuity in the shape and the Schwartz input. Use compact
balls for each fixed input and a uniform seminorm bound for increments. -/

noncomputable section
open Set Filter SchwartzMap
open scoped ContDiff Topology
namespace QG.Approximation
open ScalarModel

abbrev SpectrumTest := SchwartzMap Space3 ℂ

def envelope (k n : ℕ) : Seminorm ℝ SpectrumTest :=
  (Finset.Iic (k,n)).sup (schwartzSeminormFamily ℝ Space3 ℂ)

theorem continuous_envelope (k n : ℕ) : Continuous ⇑(envelope k n) := by
  unfold envelope
  generalize Finset.Iic (k,n) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact continuous_const
  | insert i s hi ih =>
    rw [Finset.sup_insert, Seminorm.coe_sup]
    exact ((schwartz_withSeminorms ℝ Space3 ℂ).continuous_seminorm i).sup ih

theorem envelope_bound (u : SpectrumTest) (k n : ℕ) {i : ℕ} (hi : i ≤ n) (x : Space3) :
    (1 + ‖x‖)^k * ‖iteratedFDeriv ℝ i u x‖ ≤ 2^k * envelope k n u :=
  one_add_le_sup_seminorm_apply (m := (k,n)) le_rfl hi _ _

abbrev Actions := Code → SpectrumTest →L[ℝ] SpectrumTest

def UniformBound (A : Actions) : Prop :=
  ∀ K : Set Code, IsCompact K → ∀ k n : ℕ, ∃ b : SpectrumTest → ℝ,
    Continuous b ∧ b 0 = 0 ∧ ∀ t ∈ K, ∀ u x,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (A t u) x‖ ≤ b u

variable {T : Type} [TopologicalSpace T] [CompactSpace T]
variable {A : Actions} {e : T → Code}

omit [CompactSpace T] in
theorem variation {E : Type} [NormedAddCommGroup E] (F : T → Space3 → E)
    (hc : Continuous (fun p : T × Space3 => F p.1 p.2)) {C : ℝ}
    (hb : ∀ s x, ‖x‖ * ‖F s x‖ ≤ C) (t : T) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ x, ‖F s x - F t x‖ ≤ ε / 2 := by
  let R := max 1 (4 * C / ε)
  have hR : 1 ≤ R := le_max_left _ _
  let B := Metric.closedBall (0:Space3) R
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let G : T → C(B, E) := fun s =>
    ⟨fun x => F s x.val, hc.comp (continuous_const.prodMk continuous_subtype_val)⟩
  have hg : Continuous G := ContinuousMap.continuous_of_continuous_uncurry _ (hc.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hout (s : T) (x : Space3) (hx : R < ‖x‖) : ‖F s x‖ ≤ ε / 4 := by
    apply le_of_mul_le_mul_left _ (show 0 < ‖x‖ by linarith)
    refine (hb s x).trans ?_
    have := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hx.le : 4*C/ε ≤ ‖x‖)
    linarith
  filter_upwards [hg.continuousAt (Metric.ball_mem_nhds (G t) (half_pos hε))] with s hs'
  intro x
  rcases le_or_gt ‖x‖ R with hx|hx
  · have hdist : ‖G s - G t‖ < ε / 2 := by
      rw [← dist_eq_norm]
      exact hs'
    exact (ContinuousMap.norm_coe_le_norm (G s - G t) ⟨x,by simpa [B]⟩).trans hdist.le
  · exact (norm_sub_le _ _).trans (by linarith [hout s x hx, hout t x hx])

omit [CompactSpace T] in
theorem continuous_schwartz {u : T → SpectrumTest}
    (hs : ∀ n : ℕ, Continuous (fun p : T × Space3 => iteratedFDeriv ℝ n (u p.1) p.2))
    (h : ∀ k n : ℕ, ∃ C : ℝ, ∀ t x, ‖x‖^k * ‖iteratedFDeriv ℝ n (u t) x‖ ≤ C) :
    Continuous u := by
  rw [continuous_iff_continuousAt]
  intro t
  apply ((schwartz_withSeminorms ℝ Space3 ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,n⟩ ε hε
  obtain ⟨b,hb⟩ := h (k+1) n
  let F (s : T) (x : Space3) := ‖x‖^k • iteratedFDeriv ℝ n (u s) x
  have hc : Continuous (fun p : T × Space3 => F p.1 p.2) :=
    (continuous_snd.norm.pow _).smul (hs n)
  have hbound (s : T) (x : Space3) : ‖x‖ * ‖F s x‖ ≤ b := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc, ← pow_succ']
    exact hb s x
  filter_upwards [variation F hc hbound t ε hε] with s hs'
  refine lt_of_le_of_lt (seminorm_le_bound ℝ k n _ (half_pos hε).le fun x => ?_) (half_lt_self hε)
  have heq : ‖F s x - F t x‖ =
      ‖x‖^k * ‖iteratedFDeriv ℝ n (⇑(u s - u t)) x‖ := by
    change ‖‖x‖^k • _ - ‖x‖^k • _‖ =
      ‖x‖^k * ‖iteratedFDeriv ℝ n (⇑(u s) - ⇑(u t)) x‖
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
      iteratedFDeriv_sub ((u s).smooth n) ((u t).smooth n), Pi.sub_apply]
  exact heq.symm.trans_le (hs' x)

theorem UniformBound.continuous_apply (h : UniformBound A)
    (hs : ∀ u, SmoothFamily fun t => ⇑(A t u)) (he : Continuous e) (u : SpectrumTest) :
    Continuous (fun t => A (e t) u) := by
  apply continuous_schwartz
  · intro n
    exact ((hs u).iterated n).continuous.comp ((he.comp continuous_fst).prodMk continuous_snd)
  intro k n
  obtain ⟨b,_,_,hb⟩ := h _ (isCompact_range he) k n
  exact ⟨b u,fun s => hb _ (mem_range_self s) u⟩

theorem UniformBound.continuous (h : UniformBound A)
    (hs : ∀ u, SmoothFamily fun t => ⇑(A t u)) (he : Continuous e) :
    Continuous (fun z : T × SpectrumTest => A (e z.1) z.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hc := (h.continuous_apply hs he p.2).comp
    (continuous_fst (X := T) (Y := SpectrumTest))
  have hz : Tendsto (fun z : T × SpectrumTest => A (e z.1) (z.2 - p.2)) (𝓝 p) (𝓝 0) := by
    rw [(schwartz_withSeminorms ℝ Space3 ℂ).tendsto_nhds]
    rintro ⟨k,n⟩ ε hε
    obtain ⟨b,hc',h0,hb⟩ := h _ (isCompact_range he) k n
    have hε' : b (p.2-p.2) < ε := by simpa [h0]
    filter_upwards [(hc'.comp (continuous_snd.sub continuous_const)).continuousAt.eventually
      (eventually_lt_nhds hε')] with z hz
    rw [sub_zero]
    have hb' := hb _ (mem_range_self z.1) (z.2 - p.2)
    have hnn := (mul_nonneg (pow_nonneg (norm_nonneg _) k) (norm_nonneg _)).trans (hb' 0)
    exact (seminorm_le_bound ℝ k n _ hnn hb').trans_lt hz
  have hlim := hz.add (hc.tendsto p)
  simpa only [ContinuousAt, Function.comp_def, map_sub, sub_add_cancel, zero_add] using hlim

end QG.Approximation
