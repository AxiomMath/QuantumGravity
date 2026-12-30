import QG.Scalar.Laboratory.Dials.DialOrdinaryColumns

/-! A common finite stock compression for two normalized reset presentations. -/

noncomputable section

open Filter
open scoped Classical ENNReal Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Canonical.InstalledSupply

variable {c : Constants} {x : Realized c} {r : ℕ}
  {f : Preset → Frequency r → Amp}

/-- A dense linear packet core on the unaffected factor of the ordinary
clock occupation columns. The one-quantum and mate laws concern the same
columns on this core. -/
structure DialPacketCore (T : Columns x.H (Clock r → ℕ)) (f : Preset → Frequency r → Amp) where
  space : Submodule ℂ T.rem.E
  dense : Dense (space : Set T.rem.E)
  packet : ∀ v ∈ space, finitePacket x (T.V 0 v)
  one : ∀ i v, v ∈ space →
    excite x (f i.1 i.2) (T.V 0 v) (T.V (occupiedClock i false) v)
  mate : ∀ i v, v ∈ space → x.θ.boundary.symmetry.mate (T.V (occupiedClock i false) v) ∈
    Set.range (T.V (occupiedClock i true))

namespace DialPacketCore

variable {T : Columns x.H (Clock r → ℕ)}

/-- A finite subspace carries the induced complete Hilbert structure. -/
abbrev finiteStock {H : Hilbert} (V : Submodule ℂ H.E) [Module.Finite ℂ V] : Hilbert :=
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  .mk V

/-- Use the exact same ordinary excitation columns on a finite part of
the packet core. -/
def slice (P : DialPacketCore T f) (V : Submodule ℂ T.rem.E) [Module.Finite ℂ V]
    (hV : V ≤ P.space) : DialOccupationSlice (x := x) f (finiteStock V) :=
  DialOccupationSlice.ofOrdinaryColumns T V.subtypeₗᵢ
    (fun v => let a : V := v; P.packet a (hV a.property))
    (fun i v => let a : V := v; P.one i a (hV a.property))
    (fun i v => let a : V := v; P.mate i a (hV a.property))

private theorem normalizedColumnMass (u : ℕ → T.rem.E)
    (hu : HasSum (fun j => ‖u j‖ ^ 2) 1) :
    ∑' j, ENNReal.ofReal (‖u j‖ ^ 2) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hu.summable, hu.tsum_eq,
    ENNReal.ofReal_one]

/-- A common finite subspace in the supplied packet subspace controls
both normalized presentations in their original squared column sums. -/
theorem exists_slice_within (P : DialPacketCore T f)
    (G : Submodule ℂ T.rem.E) (hGP : G ≤ P.space) (u : Bool → ℕ → T.rem.E)
    (hu : ∀ b, HasSum (fun j => ‖u b j‖ ^ 2) 1)
    (hU : ∀ b j, u b j ∈ closure (G : Set T.rem.E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Submodule ℂ T.rem.E) (hVfin : Module.Finite ℂ V) (hV : V ≤ G),
      letI := hVfin
      let A := P.slice V (hV.trans hGP)
      A.stockProjection ≠ 0 ∧ ∀ b,
        (∑' j, ENNReal.ofReal (‖T.V 0 (u b j) - A.stockProjection (T.V 0 (u b j))‖ ^ 2))
          ≤ ENNReal.ofReal (ε ^ 2) := by
  let η := min (ε / 2) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  let β := ENNReal.ofReal (η ^ 2)
  have hβ : 0 < β := ENNReal.ofReal_pos.mpr (by positivity)
  let mass (b : Bool) (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal (‖u b j‖ ^ 2)
  have mass_one (b : Bool) : ∑' j, mass b j = 1 := normalizedColumnMass (u b) (hu b)
  have tail (b : Bool) : ∀ᶠ s : Finset ℕ in atTop, (∑' j : {j // j ∉ s}, mass b j) < β := by
    have h := ENNReal.tendsto_tsum_compl_atTop_zero
      (f := mass b) (by rw [mass_one]; exact ENNReal.one_ne_top)
    exact h.eventually (gt_mem_nhds hβ)
  obtain ⟨s, hs₀, hs₁⟩ := ((tail false).and (tail true)).exists
  have hs (b : Bool) : (∑' j : {j // j ∉ s}, mass b j) < β := by
    cases b
    · exact hs₀
    · exact hs₁
  have exists_approx (b : Bool) (j : ℕ) :
      ∃ p ∈ G, ‖u b j - p‖ ≤ η * ‖u b j‖ := by
    by_cases hz : u b j = 0
    · exact ⟨0, G.zero_mem, by simp [hz]⟩
    · obtain ⟨p, hp, hdist⟩ :=
        Metric.mem_closure_iff.mp (hU b j) _ (mul_pos hη (norm_pos_iff.mpr hz))
      refine ⟨p, hp, ?_⟩
      simpa only [dist_comm p (u b j), dist_eq_norm] using hdist.le
  choose p hp herr using exists_approx
  let z : Bool × ↥s → T.rem.E := fun a => p a.1 a.2
  let V := Submodule.span ℂ (Set.range z)
  let hVfin : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ (Set.finite_range z)
  have hV : V ≤ G := Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hp a.1 a.2)
  let A := P.slice V (hV.trans hGP)
  let gap (b : Bool) (j : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal (‖T.V 0 (u b j) - A.stockProjection (T.V 0 (u b j))‖ ^ 2)
  have head (b : Bool) (j : ℕ) (hj : j ∈ s) : gap b j ≤ β * mass b j := by
    let v : (finiteStock V).E := ⟨p b j, Submodule.subset_span ⟨(b, ⟨j, hj⟩), rfl⟩⟩
    have h := A.stockProjection_error_le (T.V 0 (u b j)) v
    change ‖_‖ ≤ ‖T.V 0 (u b j) - T.V 0 (p b j)‖ at h
    rw [← map_sub, (T.V 0).norm_map] at h
    refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (h.trans (herr b j)) 2)).trans_eq ?_
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg η)]
  have whole (b : Bool) (j : ℕ) : gap b j ≤ mass b j := by
    have h := A.stockProjection_error_le (T.V 0 (u b j)) 0
    simp only [map_zero, sub_zero, (T.V 0).norm_map] at h
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h 2)
  have hsum (b : Bool) : (∑' j, gap b j) < β + β := by
    have hHead : ∑ j ∈ s, gap b j ≤ β := calc
      _ ≤ ∑ j ∈ s, β * mass b j := Finset.sum_le_sum (head b)
      _ = β * (∑ j ∈ s, mass b j) := by rw [Finset.mul_sum]
      _ ≤ β * 1 :=
        mul_le_mul_of_nonneg_left (ENNReal.sum_le_tsum s |>.trans_eq (mass_one b)) (by positivity)
      _ = β := mul_one _
    have hTail : (∑' j : {j // j ∉ s}, gap b j) < β :=
      (ENNReal.tsum_le_tsum fun j : {j // j ∉ s} => whole b j).trans_lt (hs b)
    rw [← ENNReal.sum_add_tsum_compl s (gap b)]
    exact ENNReal.add_lt_add_of_le_of_lt
      (ne_top_of_le_ne_top (by simp [β]) hHead) hHead hTail
  have hηε : η ≤ ε / 2 := min_le_left _ _
  have hηone : η ≤ 1 / 2 := min_le_right _ _
  have hadd : β + β = ENNReal.ofReal (η ^ 2 + η ^ 2) :=
    (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)).symm
  have hsmall : β + β < 1 := by
    rw [hadd, ← ENNReal.ofReal_one]
    have hSq := pow_le_pow_left₀ hη.le hηone 2
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)
  have hbudget : β + β ≤ ENNReal.ofReal (ε ^ 2) := by
    rw [hadd]
    have hSq := pow_le_pow_left₀ hη.le hηε 2
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  refine ⟨V, hVfin, hV, ?_, fun b => ((hsum b).trans_le hbudget).le⟩
  intro hz
  change A.stockProjection = 0 at hz
  have h := (hsum false).trans hsmall
  have he : (∑' j, gap false j) = 1 := by
    simpa only [mass, gap, hz, zero_apply, sub_zero, (T.V 0).norm_map]
      using mass_one false
  rw [he] at h
  exact (lt_irrefl _) h

/-- One finite stock projection simultaneously approximates both
normalized zero-clock presentations in their original squared column
sums. Its range lies in the supplied packet core. -/
theorem exists_slice (P : DialPacketCore T f) (u : Bool → ℕ → T.rem.E)
    (hu : ∀ b, HasSum (fun j => ‖u b j‖ ^ 2) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Submodule ℂ T.rem.E) (hVfin : Module.Finite ℂ V) (hV : V ≤ P.space),
      letI := hVfin
      let A := P.slice V hV
      A.stockProjection ≠ 0 ∧ ∀ b,
        (∑' j, ENNReal.ofReal (‖T.V 0 (u b j) - A.stockProjection (T.V 0 (u b j))‖ ^ 2))
          ≤ ENNReal.ofReal (ε ^ 2) := by
  exact P.exists_slice_within P.space le_rfl u hu (fun _ _ => P.dense _) hε

end DialPacketCore

end QG.Scalar.Laboratory
