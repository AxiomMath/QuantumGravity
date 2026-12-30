import QG.Scalar.Measurements.NullFaces.Flux.StationProbeChart

/-! Compact coordinate bounds for the image of a closed conformal cone. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The marked conformal cone maps into a compact box in the low chart domain. -/
theorem StationProbeChart.lowProjection {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {z : Label} {τ b d t : ℝ}
    {P : SeedDiamondRawInputs e z τ b}
    {Q : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}
    (h : StationProbeChart P d t Q u v) (ht : t ≤ 0) (hd : 0 < d)
    (he : Q (0,d) = (0,P.rim))
    {σ δ : ℝ}
    (hsmall : ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 ≤ p.2 →
      |(Q p).1 + σ| < δ ∧ (Q p).2 < δ) :
    ∃ K : Set ℝ, IsCompact K ∧ 0 ∈ K ∧ (∀ u ∈ K, u ∈ P.U ∧ |u+σ| < δ) ∧
    ∃ R ≥ P.rim, R < δ ∧ Icc 0 R ⊆ P.S ∧
      ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 ≤ p.2 → Q p ∈ K ×ˢ Icc 0 R := by
  let D : Set QuotientPoint := {p | t ≤ p.1 ∧ p.1+p.2 ≤ d ∧ 0 ≤ p.2}
  have hD : IsCompact D := by
    have hClosed : IsClosed D := (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le (continuous_fst.add continuous_snd) continuous_const).inter
        (isClosed_le continuous_const continuous_snd))
    refine (isCompact_Icc (a := t) (b := d) |>.prod
      (isCompact_Icc (a := 0) (b := d-t))).of_isClosed_subset hClosed ?_
    intro p hp
    obtain ⟨htp, hdp, hr⟩ : t ≤ p.1 ∧ p.1+p.2 ≤ d ∧ 0 ≤ p.2 := hp
    exact ⟨⟨htp, by linarith⟩, ⟨hr, by linarith⟩⟩
  have hZero : 0 ∈ P.S := P.arc ⟨le_rfl, P.rim_pos.le⟩
  have hChart (p : QuotientPoint) (hp : p ∈ D) :
      ContinuousAt Q p ∧ Q p ∈ P.U ×ˢ (P.S ∩ Ici 0) := by
    obtain ⟨htp, hdp, hr⟩ : t ≤ p.1 ∧ p.1+p.2 ≤ d ∧ 0 ≤ p.2 := hp
    by_cases hpZero : p.2 = 0
    · have hs : p.1 ∈ Icc t d := ⟨htp, by linarith⟩
      rw [show p = (p.1,0) from Prod.ext rfl hpZero]
      obtain ⟨hQ, hU, hRadial⟩ := h.axis p.1 hs
      refine ⟨hQ.continuousAt, hU, ?_⟩
      rw [hRadial]
      exact ⟨hZero, mem_Ici.mpr le_rfl⟩
    · obtain ⟨hQ, hMem, hPos, _⟩ := h.interior p htp hdp (lt_of_le_of_ne hr (Ne.symm hpZero))
      exact ⟨hQ.continuousAt, hMem.1, hMem.2, hPos.le⟩
  have hQ : ContinuousOn Q D := fun p hp => (hChart p hp).1.continuousWithinAt
  have hMarked : ((0,d) : QuotientPoint) ∈ D := ⟨ht, by simp, hd.le⟩
  let K : Set ℝ := (fun p => (Q p).1) '' D
  have hK : IsCompact K := hD.image_of_continuousOn (continuous_fst.comp_continuousOn hQ)
  have hZeroK : 0 ∈ K := ⟨(0,d), hMarked, congrArg Prod.fst he⟩
  have hSmall (p : QuotientPoint) (hp : p ∈ D) :
      |(Q p).1 + σ| < δ ∧ (Q p).2 < δ := hsmall p hp.1 hp.2.1 hp.2.2
  obtain ⟨q, hq, hMax⟩ := hD.exists_isMaxOn ⟨(0,d), hMarked⟩
    (continuous_snd.comp_continuousOn hQ)
  have hMarkedLe : (Q (0,d)).2 ≤ (Q q).2 := hMax hMarked
  rw [he] at hMarkedLe
  refine ⟨K, hK, hZeroK, ?_, (Q q).2, hMarkedLe, (hSmall q hq).2,
    P.convex_s.ordConnected.out hZero (hChart q hq).2.2.1, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hChart p hp).2.1, (hSmall p hp).1⟩
  · intro p htp hdp hr
    have hp : p ∈ D := ⟨htp, hdp, hr⟩
    exact ⟨⟨p, hp, rfl⟩, (hChart p hp).2.2.2, hMax hp⟩

end QG.Scalar.Measurements.Stations
