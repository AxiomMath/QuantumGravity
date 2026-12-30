import QG.Scalar.Scattering.LateTime.Waves.LateOpeningRep
import QG.Scalar.Scattering.Transport.FieldCutPair
import QG.Scalar.Scattering.DatedPackets.DatedLegFloor
import QG.Scalar.Scattering.LateTime.Angles.LateDyadicLegs

/-! Energy and leg support of the marked cut of an amplitude with a low
parent momentum and a strictly positive floor. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private single_wave_others from QG.Scalar.Scattering.Products.SingleRange
open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower

private theorem lateCutLow_legs (c : Constants) {δ R : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (hR : R ∈ Set.Ioc (0 : ℝ) 1) (q : Space3 × Space3)
    (hq : ‖q.1+q.2‖ ∈ Set.Icc δ (R^2/32))
    (hw : (lateShear c).cut.weight (planeTriple q) ≠ 0) :
    (‖q.1‖ ≤ R ∧ δ^2/32 < ‖q.1‖) ∧ (‖q.2‖ ≤ R ∧ δ^2/32 < ‖q.2‖) := by
  let k := planeTriple q
  have hParent : ‖k 2‖ = ‖q.1+q.2‖ := by
    change ‖-q.1-q.2‖ = _
    rw [show -q.1-q.2 = -(q.1+q.2) by abel, norm_neg]
  have hfirst : 300 ≤ (lateShear c).cut.first := (lateShear_spec c).2.1
  have hδk : δ ≤ ‖k‖ := hq.1.trans (hParent ▸ norm_le_pi_norm k 2)
  have hFloor (i : Fin 3) : δ^2/32 < ‖k i‖ :=
    (show δ^2/32 < δ^2/16 by nlinarith only [sq_pos_of_pos hδ.1]).trans_le
      (late_dyadic_legs (lateShear c).cut hfirst hδ hδk hw i).1
  have hCap (i : Fin 3) : ‖k i‖ ≤ R := by
    by_contra! hi
    have hRk := hi.le.trans (norm_le_pi_norm k i)
    have h := (late_dyadic_legs (lateShear c).cut hfirst hR hRk hw 2).1
    rw [hParent] at h
    nlinarith only [hq.2, h, sq_pos_of_pos hR.1]
  exact ⟨⟨hCap 0, hFloor 0⟩, ⟨hCap 1, hFloor 1⟩⟩

private theorem lateCutLow_rep (c : Constants) {δ R : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (hR : R ∈ Set.Ioc (0 : ℝ) 1)
    (j : MarkKind) (g : Amp) (hs : ∀ k, g k ≠ 0 → ‖k‖ ∈ Set.Icc δ (R^2/32))
    (i : Spins 2) (q : Space3 × Space3)
    (hne : lateOpeningRep c (lateShear c).cut j g i q ≠ 0) :
    (‖q.1‖ ≤ R ∧ δ^2/32 < ‖q.1‖) ∧ (‖q.2‖ ≤ R ∧ δ^2/32 < ‖q.2‖) := by
  have hParent : g (q.1+q.2) ≠ 0 := by
    intro he
    exact hne (by simp [lateOpeningRep, he])
  have hWeight : (lateShear c).cut.weight (planeTriple q) ≠ 0 ∨
      (lateShear c).cut.weight (planeTriple q.swap) ≠ 0 := by
    by_contra! h
    exact hne (by simp [lateOpeningRep, lateShearEntry, h.1, h.2])
  rcases hWeight with h | h
  · exact lateCutLow_legs c hδ hR q (hs _ hParent) h
  · have hq : ‖q.swap.1+q.swap.2‖ ∈ Set.Icc δ (R^2/32) := by
      simpa only [Prod.swap, add_comm] using hs _ hParent
    exact (lateCutLow_legs c hδ hR q.swap hq h).symm

/-- The single and the opened pair lie in the same energy cutoff and
retain the stated per-leg floor. -/
theorem late_cut_low {c : Constants} {x : Realized c} {S : Sectors x.H} {T : Op x.H}
    (p : Packets x) (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) {δ R : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (hR : R ∈ Set.Ioc (0 : ℝ) 1)
    (j : MarkKind) {g : Amp} (hg : Amplitude g)
    (hs : ∀ k, g k ≠ 0 → ‖k‖ ∈ Set.Icc δ (R^2/32)) :
    let v := cutMark (lateShear c) S B j g
    boundedEnergy x (2*(c.hbar*R)) v ∧ datedLegFloor S (δ^2/32) v = v := by
  classical
  intro v
  let z := T (markComplex j (orderedShift S) g)
  have hv : v = p.single g + Complex.I • orderedCount S 2 z := cutMark_ordered p hT B hF j hg
  have hDecomp (n : ℕ) : S.wave n v =ᵐ[volume]
      S.wave n (p.single g) + Complex.I • S.wave n (orderedCount S 2 z) := by
    rw [hv]
    exact (S.wave_add _ _ _).trans (EventuallyEq.rfl.add (S.wave_smul _ _ _))
  have hSingle : S.wave 1 (p.single g) =ᵐ[volume] oneBody g := by
    have h := single_wave p hg
    rw [hF] at h
    exact h
  have hSingleOther (n : ℕ) (hn : n ≠ 1) : S.wave n (p.single g) =ᵐ[volume] 0 := by
    have h := single_wave_others p hg n hn
    rw [hF] at h
    exact h
  have hWave1 : S.wave 1 v =ᵐ[volume] oneBody g := by
    filter_upwards [hDecomp 1, hSingle, orderedCount_wave_other S (by decide : (1 : ℕ) ≠ 2) z]
      with k hvk h₁ h₂
    simp only [hvk, Pi.add_apply, Pi.smul_apply, h₁, h₂, Pi.zero_apply, smul_zero, add_zero]
  have hWave2 : S.wave 2 v =ᵐ[volume] Complex.I • S.wave 2 z := by
    filter_upwards [hDecomp 2, hSingleOther 2 (by decide), orderedCount_wave_same S 2 z]
      with k hvk h₁ h₂
    simp only [hvk, Pi.add_apply, Pi.smul_apply, h₁, h₂, Pi.zero_apply, zero_add]
  have hRep (i : Spins 2) : (fun k : Shell 2 => S.wave 2 z k i) =ᵐ[volume]
      fun k => lateOpeningRep c (lateShear c).cut j g i (k 0,k 1) := by
    let e : Shell 2 ≃ᵐ Space3 × Space3 := MeasurableEquiv.finTwoArrow
    have he : MeasurePreserving e volume ((volume : Measure Space3).prod volume) :=
      volume_preserving_finTwoArrow Space3
    filter_upwards [he.quasiMeasurePreserving.ae (late_opening_rep p hT hF j hg i)] with k hk
    change S.wave 2 z ![k 0,k 1] i = lateOpeningRep c (lateShear c).cut j g i (k 0,k 1) at hk
    have heq : ![k 0,k 1] = k := by funext l; fin_cases l <;> rfl
    rwa [heq] at hk
  have hSupport (n : ℕ) : ∀ᵐ k ∂volume, S.wave n v k ≠ 0 →
      (freeTotal c.hbar k).1 ≤ 2*(c.hbar*R) ∧ ∀ l, δ^2/32 < ‖k l‖ := by
    by_cases hn₁ : n = 1
    · subst n
      filter_upwards [hWave1] with k hk hne
      have hG : g (k 0) ≠ 0 := by
        intro h
        apply hne
        rw [hk]
        funext i
        exact congrFun h (i 0)
      have hBand := hs (k 0) hG
      have hCap : ‖k 0‖ ≤ R := hBand.2.trans (by
        nlinarith only [hR.1, mul_nonneg hR.1.le (sub_nonneg.mpr hR.2)])
      refine ⟨?_, ?_⟩
      · rw [freeTotal_time, Fin.sum_univ_one]
        exact (mul_le_mul_of_nonneg_left hCap c.quantum.le).trans (by
          linarith only [mul_nonneg c.quantum.le hR.1.le])
      · intro l
        fin_cases l
        exact (show δ^2/32 < δ by
          nlinarith only [hδ.1, mul_nonneg hδ.1.le (sub_nonneg.mpr hδ.2)]).trans_le hBand.1
    by_cases hn₂ : n = 2
    · subst n
      filter_upwards [hWave2, ae_all_iff.mpr hRep] with k hk hRows hne
      have hNZ : ∃ i, lateOpeningRep c (lateShear c).cut j g i (k 0,k 1) ≠ 0 := by
        by_contra! h
        apply hne
        funext i
        simp only [hk, Pi.smul_apply, hRows i, h i, smul_zero, Pi.zero_apply]
      obtain ⟨i, hi⟩ := hNZ
      obtain ⟨⟨h0, hf0⟩, ⟨h1, hf1⟩⟩ := lateCutLow_rep c hδ hR j g hs i (k 0,k 1) hi
      refine ⟨?_, ?_⟩
      · rw [freeTotal_time, Fin.sum_univ_two]
        exact (add_le_add (mul_le_mul_of_nonneg_left h0 c.quantum.le)
          (mul_le_mul_of_nonneg_left h1 c.quantum.le)).trans_eq (by ring)
      · intro l
        fin_cases l
        · exact hf0
        · exact hf1
    · filter_upwards [hDecomp n, hSingleOther n hn₁, orderedCount_wave_other S hn₂ z]
        with k hk h₁ h₂ hne
      exact (hne (by simp only [hk, Pi.add_apply, Pi.smul_apply, h₁, h₂, Pi.zero_apply, smul_zero, add_zero])).elim
  constructor
  · apply (boundedEnergy_iff _ _).mpr
    intro n
    rw [hF]
    change ∀ᵐ k ∂volume, 2*(c.hbar*R) < (freeTotal c.hbar k).1 → S.wave n v k = 0
    filter_upwards [hSupport n] with k hk hLarge
    exact not_ne_iff.mp fun hn => hLarge.not_ge (hk hn).1
  · exact datedLegFloor_iff.mpr fun n => (hSupport n).mono fun _ h hn => (h hn).2

end QG.Scalar.Scattering
