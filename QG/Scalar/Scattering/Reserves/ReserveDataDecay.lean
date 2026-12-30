import QG.Scalar.Scattering.Reserves.ReserveLaneDecay
import QG.Scalar.Scattering.Delay.DelaySectorLimit
import QG.Scalar.Scattering.Collision.Generators.CoreDense

/-! Decay of the full completed reserve sum, with one lane in each count. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay
open private Data.spaceComplete from QG.Canonical.CellReserve
open private delayStrongZero_of_dense from QG.Scalar.Scattering.Delay.DelaySectorLimit
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}

private def reserveDataLane (V : Data x M ϑ) (j k : ℕ) : Submodule ℂ x.H.E :=
  if k = 4 then V.fourSpace j else if 4 < k then V.largeSpace j (k - 4) else ⊥

private theorem reserveDataLane_closed (V : Data x M ϑ) (j k : ℕ) :
    IsClosed (reserveDataLane V j k : Set x.H.E) := by
  unfold reserveDataLane
  split
  · unfold Data.fourSpace
    split
    next h => exact (V.four j h).lane.closed
    next _ => exact isClosed_singleton
  · split
    · unfold Data.largeSpace
      split
      next h => exact (V.large j (k-4) h.1 h.2).lane.closed
      next _ => exact isClosed_singleton
    · exact isClosed_singleton

private def reserveDataProjection (V : Data x M ϑ) (j k : ℕ) : Op x.H :=
  letI := (reserveDataLane_closed V j k).completeSpace_coe
  (reserveDataLane V j k).starProjection

private theorem reserveDataLane_space (V : Data x M ϑ) (j : ℕ) :
    V.space j = (⨆ k, reserveDataLane V j k).topologicalClosure := by
  have h0 : V.largeSpace j 0 = ⊥ := by
    unfold Data.largeSpace
    split
    next h =>
      have hh : 0 ≤ (V.blocks.d j)^8 := by positivity
      exact (not_lt_of_ge hh (by simpa using h.2)).elim
    next _ => rfl
  apply congrArg Submodule.topologicalClosure
  apply le_antisymm
  · apply sup_le
    · exact le_iSup_of_le 4 (by simp [reserveDataLane])
    · apply iSup_le
      intro m
      by_cases hm : m = 0
      · rw [hm, h0]
        exact bot_le
      · refine le_iSup_of_le (m+4) ?_
        simp [reserveDataLane, hm, show 4 < m+4 by omega]
  · apply iSup_le
    intro k
    unfold reserveDataLane
    split
    · exact le_sup_left
    · split
      · exact (le_iSup (V.largeSpace j) (k-4)).trans le_sup_right
      · exact bot_le

private def reserveOnlyCount (x : Realized c) (k : ℕ) (v : x.H.E) : Prop :=
  ∀ l, l ≠ k → x.F.wave l v =ᵐ[volume] 0

private theorem reserveDataLane_count (V : Data x M ϑ) (j k : ℕ) {v : x.H.E}
    (hv : v ∈ reserveDataLane V j k) : reserveOnlyCount x k v := by
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have h0 : reserveOnlyCount x k 0 := fun l _ => Fields.wave_zero S l
  unfold reserveDataLane at hv
  split at hv
  next hk =>
    subst k
    unfold Data.fourSpace at hv
    split at hv
    next h => exact (((V.four j h).lane.exactRange _).mp hv).1
    next _ => simpa only [(Submodule.mem_bot ℂ).mp hv] using h0
  next _ =>
    split at hv
    next hk =>
      unfold Data.largeSpace at hv
      split at hv
      next ha =>
        have h := (((V.large j (k-4) ha.1 ha.2).lane.exactRange _).mp hv).1
        rwa [show k-4+4 = k by omega] at h
      next _ => simpa only [(Submodule.mem_bot ℂ).mp hv] using h0
    next _ => simpa only [(Submodule.mem_bot ℂ).mp hv] using h0

private theorem reserveLane_decay_count {l : ℕ} (hl : 2 ≤ l) {j : ℕ}
    {p : Profile c M ϑ j} {shapes : Space3 → Set (Shell l)} (L : Lane x p shapes) :
    letI := L.closed.completeSpace_coe
    Canonical.CellFrame.decaysOnFree x L.range.starProjection := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hl
  exact reserveLane_decays L

private theorem reserveDataLane_decay (V : Data x M ϑ) (j k : ℕ) :
    Canonical.CellFrame.decaysOnFree x (reserveDataProjection V j k) := by
  have changeRange (L : Submodule ℂ x.H.E) (hL : IsClosed (L : Set x.H.E))
      (h : L = reserveDataLane V j k) :
      (letI := hL.completeSpace_coe; Canonical.CellFrame.decaysOnFree x L.starProjection) →
      Canonical.CellFrame.decaysOnFree x (reserveDataProjection V j k) := by
    subst L
    exact id
  have hbot (h : (⊥ : Submodule ℂ x.H.E) = reserveDataLane V j k) :
      Canonical.CellFrame.decaysOnFree x (reserveDataProjection V j k) := by
    apply changeRange ⊥ isClosed_singleton h
    rw [Submodule.starProjection_bot]
    intro o v
    simpa only [zero_apply] using tendsto_const_nhds (x := (0 : x.H.E))
  by_cases hk : k = 4
  · by_cases hj : V.blocks.active j
    · let L := (V.four j hj).lane
      exact changeRange L.range L.closed (by simp [L, reserveDataLane, hk, Data.fourSpace, hj])
        (reserveLane_decays (n := 2) L)
    · exact hbot (by simp [reserveDataLane, hk, Data.fourSpace, hj])
  · by_cases hlt : 4 < k
    · by_cases hj : V.blocks.active j ∧ (V.blocks.d j)^8 < ((k-4 : ℕ) : ℝ)
      · let L := (V.large j (k-4) hj.1 hj.2).lane
        exact changeRange L.range L.closed (by simp [L, reserveDataLane, hk, hlt, Data.largeSpace, hj])
          (reserveLane_decay_count (by omega : 2 ≤ k-4+4) L)
      · exact hbot (by simp [reserveDataLane, hk, hlt, Data.largeSpace, hj])
    · exact hbot (by simp [reserveDataLane, hk, hlt])

private theorem reserveData_single (V : Data x M ϑ) (j k : ℕ) {v : x.H.E}
    (hv : reserveOnlyCount x k v) : V.R j v = reserveDataProjection V j k v := by
  let L := reserveDataLane V j k
  let : CompleteSpace L := (reserveDataLane_closed V j k).completeSpace_coe
  let w := reserveDataProjection V j k v
  have hw : w ∈ L := L.starProjection_apply_mem v
  have hmem : w ∈ V.space j := by
    rw [reserveDataLane_space]
    exact Submodule.le_topologicalClosure _ (le_iSup (reserveDataLane V j) k hw)
  change (V.space j).starProjection v = w
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem
  let Z := (innerSL ℂ (v-w)).ker
  have hZ : IsClosed (Z : Set x.H.E) := (innerSL ℂ (v-w)).isClosed_ker
  have hm : V.space j ≤ Z := by
    rw [reserveDataLane_space]
    apply Submodule.topologicalClosure_minimal _ _ hZ
    apply iSup_le
    intro l z hz
    change ⟪v-w,z⟫_ℂ = 0
    by_cases hl : l = k
    · subst l
      exact L.starProjection_inner_eq_zero v z hz
    · let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
      have hwk := reserveDataLane_count V j k hw
      have hzl := reserveDataLane_count V j l hz
      have hvw : x.F.wave l (v-w) =ᵐ[volume] 0 := by
        refine (fock_wave_sub x.F l v w).trans ?_
        simpa only [sub_zero] using (hv l hl).sub (hwk l hl)
      rw [Fields.sector_only_pairing S hzl (v-w),
        Boson.sectorInner_congr hvw EventuallyEq.rfl]
      simp [sectorInner]
  exact fun z hz => hm hz

private theorem reserve_freeCount (x : Realized c) (k : ℕ) {v : x.H.E}
    (hv : reserveOnlyCount x k v) (t : ℝ) : reserveOnlyCount x k (x.F.free t v) := by
  intro l hl
  filter_upwards [fock_energy_bounded_wave x.F (Recognition.forwardBB c.hbar t) l v, hv l hl]
    with k hk hz
  rw [Fock.free, hk, hz]
  exact smul_zero _

private theorem reserveData_single_decay (V : Data x M ϑ) (j k : ℕ) {v : x.H.E}
    (hv : reserveOnlyCount x k v) (out : Bool) :
    Tendsto (fun t => V.R j (x.F.free t v)) (if out then atTop else atBot) (𝓝 0) :=
  (reserveDataLane_decay V j k out v).congr fun t => (reserveData_single V j k (reserve_freeCount x k hv t)).symm

private def reserveCountCut (x : Realized c) (N : ℕ) : Op x.H :=
  x.F.number.P (Iic (N : ℝ))

private def reserveCountOnly (x : Realized c) (k : ℕ) : Op x.H :=
  x.F.number.P ({(k : ℝ)} : Set ℝ)

private theorem reserveCountOnly_count (x : Realized c) (k : ℕ) (v : x.H.E) :
    reserveOnlyCount x k (reserveCountOnly x k v) := by
  intro l hl
  filter_upwards [x.F.count _ (measurableSet_singleton (k : ℝ)) l v] with p hp
  simpa [reserveCountOnly, hl] using hp

private theorem reserveCountCut_sum (x : Realized c) (N : ℕ) (v : x.H.E) :
    reserveCountCut x N v = ∑ k ∈ Finset.range (N+1), reserveCountOnly x k v := by
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  apply S.ext
  intro l
  have hcut : x.F.wave l (reserveCountCut x N v) =ᵐ[volume]
      (fun k => if (l : ℝ) ∈ Iic (N : ℝ) then x.F.wave l v k else 0) :=
    x.F.count (Iic (N : ℝ)) measurableSet_Iic l v
  change x.F.wave l (reserveCountCut x N v) =ᵐ[volume]
    x.F.wave l (∑ k ∈ Finset.range (N+1), reserveCountOnly x k v)
  refine hcut.trans ?_
  refine EventuallyEq.trans ?_ (Fields.wave_sum S _ _ l).symm
  filter_upwards [ae_all_iff.2 (fun k : ℕ => x.F.count _ (measurableSet_singleton (k : ℝ)) l v)] with p h
  simp only [Finset.sum_apply]
  change (if (l : ℝ) ∈ Iic (N : ℝ) then x.F.wave l v p else 0) =
    ∑ k ∈ Finset.range (N+1), x.F.wave l (reserveCountOnly x k v) p
  have he (k : ℕ) : x.F.wave l (reserveCountOnly x k v) p = if l = k then x.F.wave l v p else 0 := by
    simpa only [reserveCountOnly, mem_singleton_iff, Nat.cast_inj] using h k
  simp [he]

/-- The full completed sum of reserves decays on both ends of the actual free orbit. -/
theorem reserveData_decays (V : Data x M ϑ) (j : ℕ) :
    Canonical.CellFrame.decaysOnFree x (V.R j) := by
  intro out v
  let A (t : ℝ) := (V.R j).comp (x.F.free t)
  let U : Set x.H.E := {u | ∃ k, reserveOnlyCount x k u}
  let S := Submodule.span ℂ U
  have hS : Dense (S : Set x.H.E) := by
    intro w
    apply mem_closure_of_tendsto (spectrum_Iic_tendsto x.F.number w)
    exact Eventually.of_forall fun N => by
      change reserveCountCut x N w ∈ S
      rw [reserveCountCut_sum]
      exact Submodule.sum_mem S fun k _ =>
        Submodule.subset_span ⟨k, reserveCountOnly_count x k w⟩
  have h (w : x.H.E) (hw : w ∈ S) : Tendsto (fun t => A t w) (cocompact ℝ) (𝓝 0) := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨k, hk⟩ := hw
      rw [cocompact_eq_atBot_atTop, tendsto_sup]
      exact ⟨reserveData_single_decay V j k hk false, reserveData_single_decay V j k hk true⟩
    | zero => simp [map_zero]
    | add _ _ _ _ h₁ h₂ => simpa only [map_add, add_zero] using h₁.add h₂
    | smul a _ _ h₁ => simpa only [map_smul, smul_zero] using h₁.const_smul a
  have hA (t : ℝ) (w : x.H.E) : ‖A t w‖ ≤ 1 * ‖w‖ := by
    rw [one_mul]
    change ‖(V.space j).starProjection (x.F.free t w)‖ ≤ ‖w‖
    exact ((V.space j).norm_starProjection_apply_le (x.F.free t w)).trans_eq (free_norm t w)
  have hv := delayStrongZero_of_dense zero_le_one hA hS h v
  cases out
  · exact hv.mono_left atBot_le_cocompact
  · exact hv.mono_left atTop_le_cocompact

end QG.Scalar.Scattering
