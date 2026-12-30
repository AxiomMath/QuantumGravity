import QG.Scalar.Laboratory.Dials.DialPacketDensity
import QG.Scalar.Laboratory.Dials.DialVacuumExcitation

/-! One annular excitation takes a finite packet to a finite packet. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical BigOperators

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab
open private dial_wave_count_iff from QG.Scalar.Laboratory.Dials.DialPacketDensity
open private dropSlot_quasiMeasurePreserving from QG.Scalar.Laboratory.Dials.DialVacuumExcitation

set_option autoImplicit false

private def exciteRep {n : ℕ} (f : Amp) (g : Sector n) : Sector (n + 1) :=
  fun k a => (Real.sqrt (n+1 : ℝ) : ℂ)⁻¹ *
    ∑ i : Fin (n+1), f (k i) (a i) * g (k ∘ i.succAbove) (a ∘ i.succAbove)

private theorem exciteRep_smooth {n : ℕ} {f : Amp} {g : Sector n} (hf : Annular f)
    (hg : ∀ a (m : ℕ), ContDiff ℝ m (fun k => g k a)) (a : Spins (n+1)) (m : ℕ) :
    ContDiff ℝ m (fun k => exciteRep f g k a) := by
  unfold exciteRep
  apply contDiff_const.mul
  apply ContDiff.sum
  intro i _
  have hd : ContDiff ℝ m (fun k : Shell (n+1) => k ∘ i.succAbove) := by
    apply contDiff_pi.mpr
    intro j
    exact contDiff_apply ℝ Space3 (i.succAbove j)
  have h₁ := (hf.2.1 (a i) m).comp
    (contDiff_apply ℝ Space3 i : ContDiff ℝ m (fun k : Shell (n+1) => k i))
  have h₂ := (hg (a ∘ i.succAbove) m).comp hd
  simpa only [Function.comp_def] using h₁.mul h₂

private theorem exciteRep_support {n : ℕ} {f : Amp} {g : Sector n} (hf : Annular f)
    (hg : HasCompactSupport g) (ha : ∀ k ∈ tsupport g, ∀ j, 0 < ‖k j‖) :
    HasCompactSupport (exciteRep f g) ∧
      ∀ k ∈ tsupport (exciteRep f g), ∀ j, 0 < ‖k j‖ := by
  obtain ⟨lo, hi, hlo, _, hfSupp⟩ := hf.2.2
  obtain ⟨R, hR⟩ := hg.isBounded.subset_closedBall (0 : Shell n)
  let K (i : Fin (n+1)) : Set (Shell (n+1)) :=
    {k | ‖k i‖ ∈ Icc lo hi ∧ k ∘ i.succAbove ∈ tsupport g}
  have hc (i : Fin (n+1)) : IsCompact (K i) := by
    have hclosed : IsClosed (K i) := by
      change IsClosed ((fun k : Shell (n+1) => ‖k i‖) ⁻¹' Icc lo hi ∩
        (fun k : Shell (n+1) => k ∘ i.succAbove) ⁻¹' tsupport g)
      exact (isClosed_Icc.preimage (continuous_apply i).norm).inter
        ((isClosed_tsupport g).preimage
          (continuous_pi fun j => continuous_apply (i.succAbove j)))
    apply (isCompact_closedBall (0 : Shell (n+1)) (max hi R)).of_isClosed_subset hclosed
    intro k hk
    have h₂ := mem_closedBall_zero_iff.mp (hR hk.2)
    have h₁ := hk.1.2
    rw [mem_closedBall_zero_iff]
    apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (h₁.trans (le_max_left _ _)))).mpr
    intro j
    refine Fin.succAboveCases i ?_ (fun l => ?_) j
    · exact h₁.trans (le_max_left _ _)
    · exact (norm_le_pi_norm (k ∘ i.succAbove) l).trans (h₂.trans (le_max_right _ _))
  have hU : IsCompact (⋃ i, K i) := isCompact_iUnion hc
  have hSupp : tsupport (exciteRep f g) ⊆ ⋃ i, K i := by
    refine closure_minimal ?_ hU.isClosed
    intro k hk
    by_contra hmem
    apply hk
    funext a
    have hz : (∑ i : Fin (n+1), f (k i) (a i) * g (k ∘ i.succAbove) (a ∘ i.succAbove)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hki : k ∉ K i := fun h => hmem (mem_iUnion.mpr ⟨i, h⟩)
      by_cases hfi : ‖k i‖ ∈ Icc lo hi
      · have hgz : g (k ∘ i.succAbove) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hki ⟨hfi, h⟩)
        rw [hgz, Pi.zero_apply, mul_zero]
      · rw [hfSupp _ hfi, Pi.zero_apply, zero_mul]
    simp only [exciteRep, hz, mul_zero, Pi.zero_apply]
  refine ⟨hU.of_isClosed_subset (isClosed_tsupport _) hSupp, ?_⟩
  intro k hk j
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hSupp hk)
  refine Fin.succAboveCases i ?_ (fun l => ?_) j
  · exact hlo.trans_le hi.1.1
  · exact ha _ hi.2 l

/-- The physical excited row of a finite packet with an annular mode
again has smooth compact occupation representatives away from zero momentum. -/
theorem finitePacket_excite {c : Constants} {x : Realized c} {f : Amp} {v u : x.H.E}
    (hf : Annular f) (hv : finitePacket x v) (hu : excite x f v u) :
    finitePacket x u := by
  obtain ⟨N, hN, hRows⟩ := hv
  refine ⟨N+1, (dial_wave_count_iff x _ _).mpr ?_, ?_⟩
  · intro m hm
    cases m with
    | zero => omega
    | succ n =>
      have hvz := (dial_wave_count_iff x _ _).mp hN n (by omega)
      have he (i : Fin (n+1)) : ∀ᵐ k : Shell (n+1) ∂volume,
          x.F.wave n v (k ∘ i.succAbove) = 0 :=
        (dropSlot_quasiMeasurePreserving n i).ae hvz
      filter_upwards [hu.2 n, ae_all_iff.mpr he] with k hk hz
      funext a
      simp [hk, hz]
  · intro m
    cases m with
    | zero =>
      exact ⟨0, hu.1, fun _ _ => contDiff_const, HasCompactSupport.zero, by simp⟩
    | succ n =>
      obtain ⟨g, hg, hgs, hgc, hga⟩ := hRows n
      have he (i : Fin (n+1)) : ∀ᵐ k : Shell (n+1) ∂volume,
          x.F.wave n v (k ∘ i.succAbove) = g (k ∘ i.succAbove) :=
        (dropSlot_quasiMeasurePreserving n i).ae hg
      refine ⟨exciteRep f g, ?_, exciteRep_smooth hf hgs, exciteRep_support hf hgc hga⟩
      filter_upwards [hu.2 n, ae_all_iff.mpr he] with k hk hg
      funext a
      simp only [exciteRep, hk, hg]

end QG.Scalar.Measurements.Laboratory
