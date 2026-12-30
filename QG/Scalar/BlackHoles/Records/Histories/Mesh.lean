import QG.ScalarModel.BlackHoles.Levels

/-! Degree exhaustion, refinement schedules, and the finite driven mesh. -/

noncomputable section

namespace QG.Scalar.Records

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.Driven
open scoped Classical Topology

private def species : Finset Species := {.scalar, .odd, .polar}

private theorem mem_species (s : Species) : s ∈ species := by
  cases s <;> simp [species]

private abbrev ModesThrough (n : ℕ) :=
  Σ s : ↥species, Σ l : Fin (n + 1), {_k : Fin (2 * (l : ℕ) + 1) // validMode s l}

private def toMode {n : ℕ} (q : ModesThrough n) : ModeIndex :=
  ⟨q.1, q.2.1, q.2.2, q.2.2.property⟩

/-- All valid magnetic components in all species up to the given degree. -/
def degreeLines (n : ℕ) : Finset ModeIndex :=
  Finset.univ.image (toMode (n := n))

theorem mem_degreeLines (n : ℕ) (i : ModeIndex) : i ∈ degreeLines n ↔ i.degree ≤ n := by
  unfold degreeLines
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q, _, rfl⟩
    exact Nat.le_of_lt_succ q.2.1.isLt
  · intro hin
    exact ⟨⟨⟨i.type, mem_species i.type⟩, ⟨i.degree, Nat.lt_succ_of_le hin⟩,
      ⟨i.component, i.high⟩⟩, Finset.mem_univ _, rfl⟩

theorem degreeLines_complete (n : ℕ) : completeLines (degreeLines n) := by
  refine ⟨(mem_degreeLines n monopole).mpr (Nat.zero_le _), ?_⟩
  intro i hi k hk _
  exact (mem_degreeLines n k).mpr (hk ▸ (mem_degreeLines n i).mp hi)

private def meshReciprocal (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private theorem meshReciprocal_bounds (n : ℕ) : 0 < meshReciprocal n ∧ meshReciprocal n < 1 := by
  unfold meshReciprocal
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

private theorem meshReciprocal_antitone : Antitone meshReciprocal := by
  intro i j hij
  unfold meshReciprocal
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast
    (Nat.add_le_add_right hij 2))

private theorem meshReciprocal_tendsto : Tendsto meshReciprocal atTop (𝓝 0) := by
  have hshift : Tendsto (fun n : ℕ => n + 2) atTop atTop :=
    (tendsto_add_atTop_iff_nat 2).mpr tendsto_id
  change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0)
  simpa [Function.comp_def] using
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hshift

/-- Independent indices let the degree bound and each scalar margin refine at their own pace. -/
def meshAt (degree δIndex ζIndex θIndex vIndex rateIndex : ℕ) : Driven.Mesh where
  list := degreeLines degree
  δ := meshReciprocal δIndex
  ζ := meshReciprocal ζIndex / 16
  θ := meshReciprocal θIndex
  v := 1 - meshReciprocal vIndex / 4
  rate := 4 * Real.pi * (1 - meshReciprocal rateIndex)
  positive := by
    have hζ := meshReciprocal_bounds ζIndex
    have hv := meshReciprocal_bounds vIndex
    have hr := meshReciprocal_bounds rateIndex
    refine ⟨degreeLines_complete degree, (meshReciprocal_bounds δIndex).1,
      ⟨by linarith [hζ.1], by linarith [hζ.2]⟩, meshReciprocal_bounds θIndex,
      ⟨by linarith [hv.2], by linarith [hv.1]⟩, ?_, ?_⟩
    · exact mul_pos (by positivity) (sub_pos.mpr hr.2)
    · exact mul_lt_of_lt_one_right (by positivity) (sub_lt_self _ hr.1)

theorem refines_meshAt (degree δIndex ζIndex θIndex vIndex rateIndex : ℕ → ℕ)
    (hd : Tendsto degree atTop atTop) (hδ : Tendsto δIndex atTop atTop)
    (hζ : Tendsto ζIndex atTop atTop) (hθ : Tendsto θIndex atTop atTop)
    (hv : Tendsto vIndex atTop atTop) (hr : Tendsto rateIndex atTop atTop)
    (hrMono : Monotone rateIndex) :
    refines (fun n => meshAt (degree n) (δIndex n) (ζIndex n) (θIndex n) (vIndex n) (rateIndex n)) := by
  refine ⟨?_, meshReciprocal_tendsto.comp hδ, ?_, meshReciprocal_tendsto.comp hθ, ?_, ?_, ?_⟩
  · intro i
    exact ((tendsto_atTop.mp hd) i.degree).mono fun n hn =>
      (mem_degreeLines (degree n) i).mpr hn
  · simpa [meshAt] using (meshReciprocal_tendsto.comp hζ).div_const (16 : ℝ)
  · simpa [meshAt] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((meshReciprocal_tendsto.comp hv).div_const (4 : ℝ))
  · intro n m hnm
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (meshReciprocal_antitone (hrMono hnm)) 1) (by positivity)
  · simpa [meshAt] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (meshReciprocal_tendsto.comp hr)).const_mul (4 * Real.pi)

def refiningMesh (n : ℕ) : Driven.Mesh :=
  meshAt n n n n n n

theorem refiningMesh_refines : refines refiningMesh :=
  refines_meshAt id id id id id id tendsto_id tendsto_id tendsto_id tendsto_id tendsto_id
    tendsto_id monotone_id

theorem nearest (t : ℝ) (ht : 0 ≤ t) : |(Driven.nearest t : ℝ) - t| ≤ 1 / 2 := by
  unfold Driven.nearest
  have hlo := Nat.le_ceil (t - 1 / 2)
  have hhi := Nat.ceil_lt_add_one_of_gt_neg_one (show -1 < t - 1 / 2 by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem massLevel_nearest (d : Driven.Mesh) {R m : ℝ} (hR : 0 < R) (hm : 0 ≤ m) :
    |massLevel d R (Driven.nearest (m / gap d R)) - m| ≤ d.δ / (2 * R) := by
  have hg : 0 < gap d R := div_pos d.positive.2.1 hR
  have hround := nearest (m / gap d R) (div_nonneg hm hg.le)
  have hdiff : ((Driven.nearest (m / gap d R) : ℝ) - m / gap d R) * gap d R =
      massLevel d R (Driven.nearest (m / gap d R)) - m := by
    rw [massLevel, sub_mul, div_mul_cancel₀ _ hg.ne']
  calc
    _ = |(Driven.nearest (m / gap d R) : ℝ) - m / gap d R| * gap d R := by
      rw [← hdiff, abs_mul, abs_of_pos hg]
    _ ≤ (1 / 2) * gap d R := mul_le_mul_of_nonneg_right hround hg.le
    _ = d.δ / (2 * R) := by unfold gap; ring

theorem dim_pos (d : Driven.Mesh) (R : ℝ) (s : ℕ) : 0 < Driven.D d R s := by
  unfold Driven.D dim
  exact (Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr
    (mul_nonneg d.positive.2.2.2.2.2.1.le (sq_nonneg _)))

private def layerTarget (d : Driven.Mesh) (R : ℝ) (s₀ : ℕ) : ℕ :=
  32 * (1 + s₀) * Driven.D d R s₀ ^ 2

def layerModulus (d : Driven.Mesh) (R : ℝ) (s₀ : ℕ) : ℕ :=
  2 ^ (Nat.log 2 (layerTarget d R s₀)).succ

theorem layerModulus_layers (d : Driven.Mesh) (R : ℝ) (s₀ : ℕ) :
    ∃ k : ℕ, layerModulus d R s₀ = 2 ^ k ∧
      32 * (1 + s₀) * Driven.D d R s₀ ^ 2 < layerModulus d R s₀ ∧
      layerModulus d R s₀ ≤ 64 * (1 + s₀) * Driven.D d R s₀ ^ 2 := by
  have hD := dim_pos d R s₀
  have htarget : 0 < layerTarget d R s₀ := by unfold layerTarget; positivity
  refine ⟨_, rfl, Nat.lt_pow_succ_log_self (by decide) _, ?_⟩
  calc
    layerModulus d R s₀ ≤ layerTarget d R s₀ * 2 := by
      unfold layerModulus
      rw [pow_succ]
      exact Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 htarget.ne')
    _ = 64 * (1 + s₀) * Driven.D d R s₀ ^ 2 := by unfold layerTarget; ring

theorem eventually_jMax_pos (d : Driven.Mesh) :
    ∀ᶠ R : ℝ in atTop, 1 ≤ jMax d R := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 d.δ))]
    with R hR
  have hlog1 : 1 ≤ Real.log R := (le_max_left _ _).trans hR
  have hlogδ : d.δ ≤ Real.log R := (le_max_right _ _).trans hR
  rw [jMax, Nat.one_le_floor_iff, le_div_iff₀ d.positive.2.1, one_mul]
  nlinarith [mul_nonneg (show 0 ≤ Real.log R by linarith) (sub_nonneg.mpr hlog1)]

def slotCount (d : Driven.Mesh) (R : ℝ) : ℕ :=
  jMax d R * d.list.card

theorem slotCount_pos (d : Driven.Mesh) {R : ℝ} (hR : 1 ≤ jMax d R) :
    0 < slotCount d R :=
  Nat.mul_pos hR (Finset.card_pos.mpr ⟨monopole, d.positive.1.1⟩)

private def slotCode (d : Driven.Mesh) (R : ℝ) :
    Fin (slotCount d R) ≃ Fin (jMax d R) × ↥d.list :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) d.list.equivFin.symm)

def slotLine (d : Driven.Mesh) (R : ℝ) (p : Fin (slotCount d R)) : ModeIndex :=
  (slotCode d R p).2

def slotFrequency (d : Driven.Mesh) (R : ℝ) (p : Fin (slotCount d R)) : ℕ :=
  ((slotCode d R p).1 : ℕ) + 1

theorem slotWhole (d : Driven.Mesh) (R : ℝ) :
    Set.BijOn (fun p => (slotLine d R p, slotFrequency d R p)) Set.univ
      ((d.list : Set ModeIndex) ×ˢ Set.Icc 1 (jMax d R)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _
    exact ⟨(slotCode d R p).2.property, Nat.succ_pos _, (slotCode d R p).1.isLt⟩
  · intro p _ q _ hpq
    apply (slotCode d R).injective
    apply Prod.ext
    · apply Fin.ext
      exact Nat.add_right_cancel (congrArg Prod.snd hpq)
    · exact Subtype.ext (congrArg Prod.fst hpq)
  · rintro ⟨line, k⟩ ⟨hline, hlo, hhi⟩
    have hlo' : 1 ≤ k := hlo
    have hhi' : k ≤ jMax d R := hhi
    let code : Fin (jMax d R) × ↥d.list := (⟨k - 1, by omega⟩, ⟨line, hline⟩)
    refine ⟨(slotCode d R).symm code, Set.mem_univ _, ?_⟩
    simp [slotLine, slotFrequency, code, Nat.sub_add_cancel hlo']

theorem slotOrdered (d : Driven.Mesh) (R : ℝ) : Monotone (slotFrequency d R) := by
  intro p q hpq
  change (p : ℕ) / d.list.card + 1 ≤ (q : ℕ) / d.list.card + 1
  exact Nat.add_le_add_right (Nat.div_le_div_right hpq) 1

end QG.Scalar.Records
