import QG.Scalar.Laboratory.Communication.Apertures.PacketCap
import QG.Scalar.Laboratory.Dials.DialCompactStock

/-! The genuine sharp zero-clock cut approximates compact profiles and
finitely many normalized presentations at one common threshold. -/

noncomputable section
open Filter Set
open scoped Classical ENNReal Topology

namespace QG.Scalar.Measurements.Laboratory.CompactStockCap

open ScalarModel Canonical.Timing Canonical.InstalledSupply QG.Scalar.Laboratory PacketCap
open ScalarModel.Lab (Frequency)

variable {c : Constants} {x : Realized c} {r : ℕ}
  {T : Columns x.H (Clock r → ℕ)} {f : Preset → Frequency r → Amp}

/-- The sharp zero-clock projection gives the least error among
capped zero-clock vectors. -/
theorem cap_error_le_candidate (T : Columns x.H (Clock r → ℕ)) (d : ℝ)
    (v : x.H.E) {w : x.H.E} (hw : w ∈ zeroClockCapSpace T d) :
    ‖v - zeroClockCapProjection T d v‖ ≤ ‖v - w‖ := by
  rw [zeroClockCapProjection_dist, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hw

/-- A finite packet net for the compact set fits into the genuine
energy cut for every sufficiently large cap. -/
theorem exists_uniform_cutoff (P : DialPacketCore T f) {K : Set x.H.E}
    (hK : IsCompact K) (hZero : K ⊆ range (T.V 0)) {α : ℝ} (hα : 0 < α) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ d ≥ D, ∀ v ∈ K, ‖v - zeroClockCapProjection T d v‖ ≤ α := by
  have hHalf : 0 < α / 2 := by positivity
  obtain ⟨L, hLK, hL, hCover⟩ := hK.finite_cover_balls hHalf
  have hLocal (v : L) : ∃ p ∈ P.space, ‖(v : x.H.E) - T.V 0 p‖ < α / 2 := by
    have hClose : (v : x.H.E) ∈ closure (T.V 0 '' (P.space : Set T.rem.E)) := by
      obtain ⟨u, hu⟩ := hZero (hLK v.property)
      rw [← hu]
      exact mem_closure_image (T.V 0).continuous.continuousAt (P.dense u)
    obtain ⟨z, ⟨p, hp, hpz⟩, hd⟩ := Metric.mem_closure_iff.mp hClose _ hHalf
    exact ⟨p, hp, by simpa only [hpz, dist_eq_norm] using hd⟩
  choose p hp hNear using hLocal
  let : Finite L := hL.to_subtype
  obtain ⟨D, hD, hFix⟩ :=
    finitePacket_family_fixed_above (fun v => T.V 0 (p v)) (fun v => P.packet (p v) (hp v))
  refine ⟨D, hD, fun d hd v hv => ?_⟩
  obtain ⟨z, hz, hDist⟩ := by simpa only [mem_iUnion, exists_prop] using hCover hv
  let w : L := ⟨z, hz⟩
  have hMem : T.V 0 (p w) ∈ zeroClockCapSpace T d :=
    (mem_zeroClockCapSpace_iff T d _).mpr ⟨mem_range_self (p w), hFix d hd w⟩
  have hCenter : ‖v - z‖ < α / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hDist
  have hSum := add_lt_add hCenter (hNear w)
  change ‖v - z‖ + ‖z - T.V 0 (p w)‖ < α / 2 + α / 2 at hSum
  exact (cap_error_le_candidate T d v hMem).trans
    ((norm_sub_le_norm_sub_add_norm_sub v z _).trans (by linarith))

/-- A single threshold pays both stock selection budgets. Only the
finite head of each presentation is added to the compact net, while
the remaining error is bounded by its original trace tail. -/
theorem exists_cutoff_for_budgets (P : DialPacketCore T f)
    {J : Type*} [Finite J] (u : J → ℕ → x.H.E)
    (hu : ∀ i, HasSum (fun k => ‖u i k‖ ^ 2) 1)
    (huZero : ∀ i k, u i k ∈ range (T.V 0))
    {K : Set x.H.E} (hK : IsCompact K) (hKZero : K ⊆ range (T.V 0))
    {ε ε₀ η η₀ : ℝ} (hε₀ : 0 < ε₀) (hε : ε₀ < ε)
    (hη₀ : 0 < η₀) (hη : η₀ < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ d ≥ D,
      (∀ i, (∑' k, ENNReal.ofReal (‖u i k - zeroClockCapProjection T d (u i k)‖ ^ 2)) +
        ENNReal.ofReal (ε₀ ^ 2) ≤ ENNReal.ofReal (ε ^ 2)) ∧
      ∀ v ∈ K, ‖v - zeroClockCapProjection T d v‖ ^ 2 + η₀ ^ 2 ≤ η ^ 2 := by
  let δ := (ε ^ 2 - ε₀ ^ 2) / 2
  let γ := η ^ 2 - η₀ ^ 2
  have hδ : 0 < δ := by
    dsimp [δ]
    nlinarith only [mul_pos (sub_pos.mpr hε) (show 0 < ε + ε₀ by linarith)]
  have hγ : 0 < γ := by
    dsimp [γ]
    nlinarith only [mul_pos (sub_pos.mpr hη) (show 0 < η + η₀ by linarith)]
  let m (i : J) (k : ℕ) := ENNReal.ofReal (‖u i k‖ ^ 2)
  have hMass (i : J) : (∑' k, m i k) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hu i).summable,
      (hu i).tsum_eq, ENNReal.ofReal_one]
  have hTail (i : J) : ∀ᶠ s : Finset ℕ in atTop,
      (∑' k : {k // k ∉ s}, m i k) < ENNReal.ofReal δ := by
    have h := ENNReal.tendsto_tsum_compl_atTop_zero (f := m i)
      (by rw [hMass]; exact ENNReal.one_ne_top)
    exact h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))
  obtain ⟨s, hs⟩ := (eventually_all.mpr hTail).exists
  let head : J × ↥s → x.H.E := fun p => u p.1 p.2
  let K' := K ∪ range head
  have hK' : IsCompact K' := hK.union (finite_range head).isCompact
  have hK'Zero : K' ⊆ range (T.V 0) := by
    rintro v (hv | ⟨p, rfl⟩)
    · exact hKZero hv
    · exact huZero p.1 p.2
  let α := min 1 (min (δ / ((s.card : ℝ) + 1)) γ)
  have hCardPos : 0 < (s.card : ℝ) + 1 := by positivity
  have hα : 0 < α := lt_min zero_lt_one (lt_min (div_pos hδ hCardPos) hγ)
  have hOne : α ≤ 1 := min_le_left _ _
  have hCard : α * ((s.card : ℝ) + 1) ≤ δ :=
    (le_div_iff₀ hCardPos).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hγ' : α ≤ γ := (min_le_right _ _).trans (min_le_right _ _)
  have hSquare : α ^ 2 ≤ α := by nlinarith [mul_nonneg hα.le (sub_nonneg.mpr hOne)]
  obtain ⟨D, hD, hProj⟩ := exists_uniform_cutoff P hK' hK'Zero hα
  refine ⟨D, hD, fun d hd => ⟨fun i => ?_, fun v hv => ?_⟩⟩
  · let error (k : ℕ) := ENNReal.ofReal (‖u i k - zeroClockCapProjection T d (u i k)‖ ^ 2)
    have hHead : (∑ k ∈ s, error k) ≤ ENNReal.ofReal δ := by
      calc
        _ ≤ ∑ _ ∈ s, ENNReal.ofReal (α ^ 2) := by
          apply Finset.sum_le_sum
          intro k hk
          have hHeadMem : u i k ∈ range head := ⟨(i, ⟨k, hk⟩), rfl⟩
          have hb := hProj d hd (u i k) (Or.inr hHeadMem)
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hb 2)
        _ = ENNReal.ofReal ((s.card : ℝ) * α ^ 2) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg α)]
          simp
        _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal
          ((mul_le_mul_of_nonneg_left hSquare (Nat.cast_nonneg _)).trans (by nlinarith))
    have hAll (k : ℕ) : error k ≤ m i k := by
      have h0 : (0 : x.H.E) ∈ zeroClockCapSpace T d := (zeroClockCapSpace T d).zero_mem
      have hBound := cap_error_le_candidate T d (u i k) h0
      rw [sub_zero] at hBound
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hBound 2)
    have hRest : (∑' k : {k // k ∉ s}, error k) ≤ ENNReal.ofReal δ :=
      (ENNReal.tsum_le_tsum fun k : {k // k ∉ s} => hAll k).trans ((hs i).le)
    change (∑' k, error k) + ENNReal.ofReal (ε₀ ^ 2) ≤ _
    rw [← ENNReal.sum_add_tsum_compl s error]
    refine (add_le_add_left (add_le_add hHead hRest) _).trans_eq ?_
    rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (add_nonneg hδ.le hδ.le) (sq_nonneg _)]
    congr 1
    dsimp [δ]
    ring
  · have hBound := hProj d hd v (Or.inl hv)
    have hSq := (pow_le_pow_left₀ (norm_nonneg _) hBound 2).trans (hSquare.trans hγ')
    dsimp [γ] at hSq
    linarith

end QG.Scalar.Measurements.Laboratory.CompactStockCap
