import QG.Scalar.Laboratory.Dials.DialStockCompression

/-! Compress the whole compact set of reached zero-clock vectors in the
original ordinary clock coordinates. -/

noncomputable section

open Set
open scoped Classical ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Frequency)

variable {c : Constants} {x : Realized c} {r : ℕ}
  {T : Columns x.H (Clock r → ℕ)} {f : Preset → Frequency r → Amp}

namespace DialPacketCore

/-- Approximate a compact family from one selected packet subspace. -/
theorem exists_slice_of_compact_within (P : DialPacketCore T f)
    (G : Submodule ℂ T.rem.E) (hGP : G ≤ P.space) {K : Set x.H.E}
    (hK : IsCompact K) (hApprox : K ⊆ closure (T.V 0 '' (G : Set T.rem.E))) {η : ℝ} (hη : 0 < η) :
    ∃ (V : Submodule ℂ T.rem.E) (hVfin : Module.Finite ℂ V) (hV : V ≤ G),
      letI := hVfin
      let A := P.slice V (hV.trans hGP)
      ∀ w ∈ K, ‖w - A.stockProjection w‖ ≤ η := by
  have hHalf : 0 < η / 2 := by positivity
  obtain ⟨L, hLK, hL, hCover⟩ := hK.finite_cover_balls hHalf
  have hLocal (v : L) : ∃ p ∈ G, ‖(v : x.H.E) - T.V 0 p‖ < η / 2 := by
    obtain ⟨z, ⟨p, hp, hpz⟩, hd⟩ :=
      Metric.mem_closure_iff.mp (hApprox (hLK v.property)) _ hHalf
    exact ⟨p, hp, by simpa only [hpz, dist_eq_norm] using hd⟩
  choose p hp herr using hLocal
  let V : Submodule ℂ T.rem.E := Submodule.span ℂ (range p)
  let : Finite L := hL.to_subtype
  let hVfin : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ (finite_range p)
  let := hVfin
  have hV : V ≤ G := Submodule.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact hp v)
  refine ⟨V, hVfin, hV, ?_⟩
  dsimp only
  intro w hw
  obtain ⟨z, hz, hd⟩ := by simpa only [mem_iUnion, exists_prop] using hCover hw
  let v : L := ⟨z, hz⟩
  let u : (finiteStock V).E := ⟨p v, Submodule.subset_span (mem_range_self v)⟩
  have he := (P.slice V (hV.trans hGP)).stockProjection_error_le w u
  change ‖w - (P.slice V (hV.trans hGP)).stockProjection w‖ ≤ ‖w - T.V 0 (p v)‖ at he
  have hDist : ‖w - z‖ < η / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hd
  have hSum := add_lt_add hDist (herr v)
  change ‖w-z‖ + ‖z - T.V 0 (p v)‖ < η / 2 + η / 2 at hSum
  exact he.trans ((norm_sub_le_norm_sub_add_norm_sub w z _).trans (by linarith))

/-- A single finite stock projection covers every member of a compact
set of reached ordinary zero-clock vectors, which can include multiple
continuous dates, offsets and both preset families. -/
theorem exists_slice_of_compact (P : DialPacketCore T f) {K : Set x.H.E}
    (hK : IsCompact K) (hZero : K ⊆ range (T.V 0)) {η : ℝ} (hη : 0 < η) :
    ∃ (V : Submodule ℂ T.rem.E) (hVfin : Module.Finite ℂ V) (hV : V ≤ P.space),
      letI := hVfin
      let A := P.slice V hV
      ∀ w ∈ K, ‖w - A.stockProjection w‖ ≤ η := by
  apply P.exists_slice_of_compact_within P.space le_rfl hK _ hη
  intro w hw
  obtain ⟨v, rfl⟩ := hZero hw
  exact mem_closure_image (T.V 0).continuous.continuousAt (P.dense v)

/-- Enlarging the same ordinary stock slice improves every projection
error on the original physical Hilbert space. -/
theorem slice_error_mono (P : DialPacketCore T f)
    {V W : Submodule ℂ T.rem.E} [Module.Finite ℂ V] [Module.Finite ℂ W]
    (hV : V ≤ P.space) (hW : W ≤ P.space) (hVW : V ≤ W) (v : x.H.E) :
    ‖v - (P.slice W hW).stockProjection v‖ ≤ ‖v - (P.slice V hV).stockProjection v‖ := by
  let A := P.slice V hV
  let B := P.slice W hW
  let q : V := A.empty.toContinuousLinearMap.adjoint v
  let p : W := ⟨q, hVW q.property⟩
  have h := B.stockProjection_error_le v p
  change _ ≤ ‖v - T.V 0 (p : T.rem.E)‖ at h
  exact h

/-- Approximate the two normalized reset sums and the entire compact
family inside one supplied packet subspace. -/
theorem exists_slice_prepared_of_compact_within (P : DialPacketCore T f)
    (G : Submodule ℂ T.rem.E) (hGP : G ≤ P.space)
    (u : Bool → ℕ → T.rem.E) (hu : ∀ b, HasSum (fun j => ‖u b j‖ ^ 2) 1)
    (hU : ∀ b j, u b j ∈ closure (G : Set T.rem.E))
    {K : Set x.H.E} (hK : IsCompact K) (hApprox : K ⊆ closure (T.V 0 '' (G : Set T.rem.E)))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (W : Submodule ℂ T.rem.E) (hWfin : Module.Finite ℂ W) (hW : W ≤ G),
      letI := hWfin
      let B := P.slice W (hW.trans hGP)
      B.stockProjection ≠ 0 ∧
      (∀ b, (∑' j, ENNReal.ofReal (‖T.V 0 (u b j) - B.stockProjection (T.V 0 (u b j))‖ ^ 2))
        ≤ ENNReal.ofReal (ε ^ 2)) ∧
      ∀ w ∈ K, ‖w - B.stockProjection w‖ ≤ η := by
  obtain ⟨V₁, hFin₁, hV₁, hNZ, hPrep⟩ := P.exists_slice_within G hGP u hu hU hε
  obtain ⟨V₂, hFin₂, hV₂, hProfile⟩ := P.exists_slice_of_compact_within G hGP hK hApprox hη
  let W := V₁ ⊔ V₂
  have hW : W ≤ G := sup_le hV₁ hV₂
  have hWfin : Module.Finite ℂ W := Submodule.finite_sup V₁ V₂
  refine ⟨W, hWfin, hW, ?_, ?_, ?_⟩
  · intro hz
    have hAll (v : x.H.E) : (P.slice V₁ (hV₁.trans hGP)).stockProjection v = 0 := by
      let A := P.slice V₁ (hV₁.trans hGP)
      let q : V₁ := A.empty.toContinuousLinearMap.adjoint v
      let p : W := ⟨q, (le_sup_left : V₁ ≤ W) q.property⟩
      have h := (P.slice W (hW.trans hGP)).stockProjection_fixed p
      change (P.slice W (hW.trans hGP)).stockProjection (A.stockProjection v) = A.stockProjection v at h
      rw [show (P.slice W (hW.trans hGP)).stockProjection = 0 from hz, zero_apply] at h
      exact h.symm
    exact hNZ (ContinuousLinearMap.ext hAll)
  · intro b
    refine (ENNReal.tsum_le_tsum fun j => ?_).trans (hPrep b)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      (P.slice_error_mono (hV₁.trans hGP) (hW.trans hGP) le_sup_left _) 2)
  · intro w hw
    exact (P.slice_error_mono (hV₂.trans hGP) (hW.trans hGP) le_sup_right _).trans (hProfile w hw)

/-- One nonzero finite stock covers the two original reset presentations
in squared column norm and the compact family of physical profiles
in pointwise norm. -/
theorem exists_slice_prepared_of_compact (P : DialPacketCore T f)
    (u : Bool → ℕ → T.rem.E) (hu : ∀ b, HasSum (fun j => ‖u b j‖ ^ 2) 1)
    {K : Set x.H.E} (hK : IsCompact K) (hZero : K ⊆ range (T.V 0))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (W : Submodule ℂ T.rem.E) (hWfin : Module.Finite ℂ W) (hW : W ≤ P.space),
      letI := hWfin
      let B := P.slice W hW
      B.stockProjection ≠ 0 ∧
      (∀ b, (∑' j, ENNReal.ofReal (‖T.V 0 (u b j) - B.stockProjection (T.V 0 (u b j))‖ ^ 2))
        ≤ ENNReal.ofReal (ε ^ 2)) ∧
      ∀ w ∈ K, ‖w - B.stockProjection w‖ ≤ η := by
  apply P.exists_slice_prepared_of_compact_within P.space le_rfl u hu
    (fun _ _ => P.dense _) hK _ hε hη
  intro w hw
  obtain ⟨v, rfl⟩ := hZero hw
  exact mem_closure_image (T.V 0).continuous.continuousAt (P.dense v)

end DialPacketCore
end QG.Scalar.Laboratory
