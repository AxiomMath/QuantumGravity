import QG.Scalar.Fields.Flight.Instruments.FlightWorkColumn

/-! Uniform matching of data evolutions, inserted cuts and pulse drift. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson Witness Recognition

set_option autoImplicit false
set_option maxHeartbeats 1500000

def FlightDataMatch {Y : Hilbert} {ι : Type} [Fintype ι]
    (h : ℝ → ℝ) (t : ι → ℝ) (enabled : ι → Prop) (a b : ℝ)
    (F U : ℝ → Unitary Y Y) (X Z : ι → ℝ → Op Y) (v : Y.E) (ε : ℝ) : Prop :=
  ∀ d ∈ Icc a b,
    ‖F d v - U d v‖ ≤ ε ∧ ‖(F d).symm v - (U d).symm v‖ ≤ ε ∧
    (∀ i, enabled i → d-t i ∈ tsupport h →
      ‖pullOp (F d) (X i d) v - pullOp (U d) (Z i d) v‖ ≤ ε ∧
      ‖pullOp (F d) ((X i d)^2) v - pullOp (U d) ((Z i d)^2) v‖ ≤ ε) ∧
    ‖flightPulseDrift (Y := Y) h t enabled a d (fun i s => pullOp (F s) (X i s) v) -
      flightPulseDrift (Y := Y) h t enabled a d (fun i s => pullOp (U s) (Z i s) v)‖ ≤ ε

theorem flight_data_match {Y : Hilbert} {ι : Type} [Fintype ι]
    {D : Set (Op Y)} {W : Set Y.E}
    {h : ℝ → ℝ} {t : ι → ℝ} {enabled : ι → Prop} {a b : ℝ}
    (F U : ℝ → Unitary Y Y) (X Z : ι → ℝ → Op Y)
    (v : Y.E) {ε δ M : ℝ} (hδ : 0 ≤ δ) (hε : 3*δ ≤ ε) (hM : M*δ ≤ ε)
    (hCut : ∀ i, enabled i → ∀ s ∈ Icc a b, s-t i ∈ tsupport h →
      Z i s ∈ D ∧ ‖X i s‖ ≤ 1 ∧ ∀ u ∈ W,
        (Z i s u ∈ W → ‖X i s u - Z i s u‖ ≤ δ) ∧
        ((Z i s ^ 2) u ∈ W → ‖(X i s ^ 2) u - (Z i s ^ 2) u‖ ≤ δ))
    (hWork : ∀ d ∈ Icc a b,
      (∀ i, enabled i → ∀ s ∈ Icc a d, s-t i ∈ tsupport h →
        ‖F s v - U s v‖ ≤ δ ∧ ‖X i s (U s v) - Z i s (U s v)‖ ≤ δ ∧
        let y := pullOp (U s) (Z i s) v
        ‖F s y - U s y‖ ≤ δ) →
      ‖flightPulseDrift (Y := Y) h t enabled a d (fun i s => pullOp (F s) (X i s) v) -
        flightPulseDrift (Y := Y) h t enabled a d (fun i s => pullOp (U s) (Z i s) v)‖ ≤ M*δ) :
    let good := fun v => ∀ s ∈ Icc a b, U s v ∈ W ∧
      ∀ A ∈ D, A (U s v) ∈ W ∧ (A^2) (U s v) ∈ W
    (good v ∧ ∀ t ∈ Icc a b, good ((U t).symm v) ∧
      ∀ A ∈ D, good (pullOp (U t) A v) ∧ good (pullOp (U t) (A^2) v)) →
    (∀ u, good u → ∀ s ∈ Icc a b, ‖F s u - U s u‖ ≤ δ) →
    FlightDataMatch h t enabled a b F U X Z v ε := by
  intro good hEnclosure hApprox
  have hSmall : δ ≤ ε := by linarith only [hδ, hε]
  have hCost : 1 * δ + δ + δ ≤ ε := by linarith only [hε]
  have hForward (s : ℝ) (hs : s ∈ Icc a b) : ‖F s v - U s v‖ ≤ δ :=
    hApprox v hEnclosure.1 s hs
  have hColumns (i : ι) (hi : enabled i) (s : ℝ) (hs : s ∈ Icc a b)
      (hActive : s - t i ∈ tsupport h) :
      ‖X i s (U s v) - Z i s (U s v)‖ ≤ δ ∧
        ‖(X i s ^ 2) (U s v) - (Z i s ^ 2) (U s v)‖ ≤ δ := by
    obtain ⟨hZ, _, hCompare⟩ := hCut i hi s hs hActive
    obtain ⟨hMem, hImages⟩ := hEnclosure.1 s hs
    obtain ⟨hFirst, hSecond⟩ := hImages _ hZ
    exact ⟨(hCompare _ hMem).1 hFirst, (hCompare _ hMem).2 hSecond⟩
  intro d hd
  have hdδ := hForward d hd
  refine ⟨hdδ.trans hSmall, ?_, ?_, ?_⟩
  · have hBack := hApprox _ (hEnclosure.2 d hd).1 d hd
    rw [← (F d).norm_map, map_sub, (F d).apply_symm_apply, norm_sub_rev]
    rw [(U d).apply_symm_apply] at hBack
    exact hBack.trans hSmall
  · intro i hi hActive
    obtain ⟨hZ, hX, _⟩ := hCut i hi d hd hActive
    obtain ⟨hFirst, hSecond⟩ := hColumns i hi d hd hActive
    obtain ⟨hReturn₁, hReturn₂⟩ := (hEnclosure.2 d hd).2 _ hZ
    have hSq : ‖X i d ^ 2‖ ≤ 1 := by
      rw [pow_two]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hX).trans hX)
    exact ⟨(flight_work_column (F d) (U d) (X i d) (Z i d) v hX hdδ hFirst
      (hApprox _ hReturn₁ d hd)).trans hCost,
      (flight_work_column (F d) (U d) (X i d ^ 2) (Z i d ^ 2) v hSq hdδ hSecond
        (hApprox _ hReturn₂ d hd)).trans hCost⟩
  · refine (hWork d hd ?_).trans hM
    intro i hi s hs hActive
    have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans hd.2⟩
    have hZ := (hCut i hi s hs' hActive).1
    exact ⟨hForward s hs', (hColumns i hi s hs' hActive).1,
      hApprox _ ((hEnclosure.2 s hs').2 _ hZ).1 s hs'⟩

end QG.Scalar.Fields
