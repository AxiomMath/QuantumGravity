import QG.Witness.Design

/-! Volume V · Trials, on the reached input before the true suffix. A record may be
continuous. Its reference measure and comparison column are fixed as the two regulators are
removed. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Witness
open ScalarModel Recognition

variable {ι X : Type} [MeasurableSpace X] {μ : Measure X} {l : Filter ι}
    {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

theorem flagIntegral [l.IsCountablyGenerated] {u : X → E} (hu : MemLp u 2 μ)
    {e : ι → X → F} (hm : ∀ᶠ i in l, AEStronglyMeasurable (fun x => ‖e i x‖ ^ 2) μ)
    (hb : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖e i x‖ ≤ 2 * ‖u x‖)
    (he : ∀ᵐ x ∂μ, Tendsto (fun i => e i x) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ‖e i x‖ ^ 2 ∂μ) l (𝓝 0) := by
  have hi := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hl : Tendsto (fun i => ∫ x, ‖e i x‖ ^ 2 ∂μ) l (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 4 * ‖u x‖ ^ 2)
      hm ?_ (hi.const_mul 4) ?_
    · filter_upwards [hb] with i hi
      filter_upwards [hi] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq (by ring)
    · filter_upwards [he] with x hx
      simpa using hx.norm.pow 2
  rwa [integral_zero] at hl

omit [MeasurableSpace X] in
theorem limitOfSquare {y : ι → G} {a : ι → ℝ}
    (h : ∀ᶠ i in l, ‖y i‖ ^ 2 ≤ a i) (ha : Tendsto a l (𝓝 0)) :
    Tendsto y l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ (show
    Tendsto (fun i => Real.sqrt (a i)) l (𝓝 0) by simpa using ha.sqrt)
  filter_upwards [h] with i hi using Real.le_sqrt_of_sq_le hi

variable {n : ℕ} {K : Set (Fin n → ℝ)} {hbar : ℝ} {A : Arrays hbar}
    {C : Continuum hbar} {J : Identifications A C} {L : Hilbert}

/-- The comparison word, idle and decoder may vary with the record.
The integral measures the full reached error, including failure arms. -/
def RecordTest (A : Arrays hbar) (C : Continuum hbar) (J : Identifications A C)
    (K : Set (Fin n → ℝ)) (e : A.grid.Index → (Fin n → ℝ) → L.E) : Prop :=
  ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (F G : Hilbert)
    (u : X → F.E) (δ : A.grid.Index → (Fin n → ℝ) → X → G.E), MemLp u 2 μ ∧
    (∀ᵐ x ∂μ, WordTest A C J K (fun i t => δ i t x)) ∧
    ∀ᶠ i in A.grid.tail, ∀ t ∈ K,
      AEStronglyMeasurable (fun x => ‖δ i t x‖ ^ 2) μ ∧
      (∀ᵐ x ∂μ, ‖δ i t x‖ ≤ 2 * ‖u x‖) ∧ ‖e i t‖ ^ 2 ≤ ∫ x, ‖δ i t x‖ ^ 2 ∂μ

theorem RecordTest.limit {e : A.grid.Index → (Fin n → ℝ) → L.E}
    (ht : RecordTest A C J K e) (h : Products A C J) (hK : IsCompact K) :
    Tendsto (fun p : A.grid.Index × (Fin n → ℝ) => e p.1 p.2) (A.grid.tail ×ˢ 𝓟 K) (𝓝 0) := by
  obtain ⟨X,_,μ,F,G,u,δ,hu,hw,hb⟩ := ht
  let _ := gridCountable A.grid
  have hf : ∀ᶠ p in A.grid.tail ×ˢ 𝓟 K,
      AEStronglyMeasurable (fun x => ‖δ p.1 p.2 x‖ ^ 2) μ ∧
      (∀ᵐ x ∂μ, ‖δ p.1 p.2 x‖ ≤ 2 * ‖u x‖) ∧
      ‖e p.1 p.2‖ ^ 2 ≤ ∫ x, ‖δ p.1 p.2 x‖ ^ 2 ∂μ :=
    eventually_prod_principal_iff.mpr hb
  have he := flagIntegral (l := A.grid.tail ×ˢ 𝓟 K) hu (e := fun p => δ p.1 p.2)
    (hf.mono fun _ hp => hp.1) (hf.mono fun _ hp => hp.2.1)
    (hw.mono fun _ hx => hx.limit h hK)
  exact limitOfSquare (hf.mono fun _ hp => hp.2.2) he

theorem recordTestOfContractions {P Q : Hilbert} {u : X → P.E} (hu : MemLp u 2 μ)
    {e : A.grid.Index → (Fin n → ℝ) → L.E}
    (U V : A.grid.Index → (Fin n → ℝ) → X → Between P Q)
    (hw : ∀ᵐ x ∂μ, WordTest A C J K (fun i t => U i t x (u x) - V i t x (u x)))
    (hc : ∀ᶠ i in A.grid.tail, ∀ t ∈ K,
      let δ := fun x => U i t x (u x) - V i t x (u x)
      AEStronglyMeasurable (fun x => ‖δ x‖ ^ 2) μ ∧
      (∀ᵐ x ∂μ, ‖U i t x‖ ≤ 1 ∧ ‖V i t x‖ ≤ 1) ∧
      ‖e i t‖ ^ 2 ≤ ∫ x, ‖δ x‖ ^ 2 ∂μ) :
    RecordTest A C J K e := by
  refine ⟨X,_,μ,P,Q,u,fun i t x => U i t x (u x) - V i t x (u x),hu,hw,?_⟩
  filter_upwards [hc] with i hi t ht
  obtain ⟨hm,hb,he⟩ := hi t ht
  refine ⟨hm,?_,he⟩
  filter_upwards [hb] with x hx
  rw [two_mul]
  exact norm_sub_le_of_le
    (((U i t x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hx.1))
    (((V i t x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hx.2))

variable {H : ℕ → Hilbert} {d m : ℕ} {b : OrthonormalBasis (Fin d) ℂ (H 0).E}

/-- Direct tests and integrated record tests can occur at different
steps and on different columns of the same finite design. -/
theorem reachedOfFlags (h : Products A C J) (hK : IsCompact K)
    {U : A.grid.Index → (Fin n → ℝ) → Stages H} {V : (Fin n → ℝ) → Stages H}
    (hw : ∀ i < m, ∀ j, let e := fun a t => reachedError (U a t) (V t) i (b j)
      WordTest A C J K e ∨ RecordTest A C J K e) :
    Reached A.grid.tail K b m U V := by
  intro i hi j
  rcases hw i hi j with h' | h'
  · exact h'.limit h hK
  exact h'.limit h hK

end QG.Witness
