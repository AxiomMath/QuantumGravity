import QG.Scalar.Scattering.DatedPackets.DatedFlightMask
import QG.Scalar.Scattering.DatedPackets.DatedResidueBall
import QG.Scalar.Scattering.Products.SingleOperator

/-! One-particle operators for the residue and its quadratic correction on a low slot. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private residue_norm_bounds from QG.Scalar.Scattering.Products.ResidueUndo

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x} {w : Field x}

/-- Restrict the input to the low ball and subtract its image under the residue. -/
def datedResidueError (z : Residues p f w) (L : ℝ) (j : MarkKind) (g : Amp) : Amp :=
  let u : Amp := fun k => if ‖k‖ ≤ 1 / L then g k else 0
  u - z.z j u

/-- The residue and masked correction preserve low single-particle slots, sum to
the input there, and have the required global one-particle operator bounds. -/
theorem datedResidue_slot (z : Residues p f w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ j,
      let s := z.z j
      let t := datedResidueError z L j
      (∀ g, Amplitude g → Amplitude (s g) ∧ Amplitude (t g)) ∧
      (∀ g, Amplitude g → inBand 0 (1 / L) g →
        inBand 0 (1 / L) (s g) ∧ inBand 0 (1 / L) (t g) ∧ s g + t g =ᵐ[volume] g) ∧
      (∃ T : Op x.H, ‖T‖ ≤ 2 ∧ ∀ g, Amplitude g → T (p.single g) = p.single (s g)) ∧
      (∃ T : Op x.H, ‖T‖ ≤ L ^ (-2 + ε) ∧
        ∀ g, Amplitude g → T (p.single g) = p.single (t g)) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), datedResidue_ball z hε] with L hL hBall
  intro j s t
  let R := 1 / L
  let u : Amp → Amp := fun g k => if ‖k‖ ≤ R then g k else 0
  let P := x.F.energy.P (Iic (c.hbar * R))
  have hU (g) (hg : Amplitude g) :
      Amplitude (u g) ∧ inBand 0 R (u g) ∧ P (p.single g) = p.single (u g) :=
    datedFlight_single_mask p R hg
  have hS (g) (hg : Amplitude g) : Amplitude (s g) := (z.positive j g hg).1
  have hT (g) (hg : Amplitude g) : Amplitude (t g) :=
    amplitude_sub (hU g hg).1 (hS _ (hU g hg).1)
  refine ⟨fun g hg => ⟨hS g hg, hT g hg⟩, ?_, ?_⟩
  · intro g hg hBand
    have hUg : u g =ᵐ[volume] g := by
      filter_upwards [hBand] with k hk
      by_cases h : ‖k‖ ≤ R
      · exact ite_eq_left h
      · rw [show u g k = 0 from ite_eq_right h, hk (fun hMem => h hMem.2)]
    let A : Set Space3 := {k | ‖k‖ ≤ R}
    have hA : MeasurableSet A := measurableSet_le measurable_norm measurable_const
    have hMask (v : Amp) : (fun k => ind A k • v k) = u v := by
      funext k
      by_cases hk : ‖k‖ ≤ R <;> simp [u, ind, A, hk]
    have hSU : s (u g) =ᵐ[volume] u (s g) := by
      simpa only [hMask] using z.multiplier j g hg (ind A) (indBB hA)
    have hSG : s (u g) =ᵐ[volume] s g := residue_congr z j (hU g hg).1 hg hUg
    have hSBand : inBand 0 R (s g) := by
      filter_upwards [hSG.symm.trans hSU, (hU (s g) (hS g hg)).2.1] with k hEq hZero hOut
      exact hEq.trans (hZero hOut)
    refine ⟨hSBand, ?_, ?_⟩
    · filter_upwards [(hU g hg).2.1, hSG, hSBand] with k hZero hEq hSZ hOut
      change u g k - s (u g) k = 0
      rw [hZero hOut, hEq, hSZ hOut, sub_zero]
    · filter_upwards [hUg, hSG] with k hEq hSEq
      change s g k + (u g k - s (u g) k) = g k
      rw [hEq, hSEq]
      abel
  · have hSLin (g h) (hg : Amplitude g) (hh : Amplitude h) (a : ℂ) :
        p.single (s (a • g + h)) = a • p.single (s g) + p.single (s h) := by
      rw [← single_linear p (hS g hg) (hS h hh)]
      exact (single_eq_iff p (hS _ (amplitude_add (amplitude_smul a hg) hh))
        (amplitude_add (amplitude_smul a (hS g hg)) (hS h hh))).mpr (z.linear j g h hg hh a)
    have hSNorm (g) (hg : Amplitude g) : ‖p.single (s g)‖ ≤ 2 * normAmp g := by
      rw [single_norm p (hS g hg)]
      exact (residue_norm_bounds z j hg).2.trans
        (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
    obtain ⟨S, hSBound, hSAction, _⟩ :=
      exists_singleOperator p (fun g => p.single (s g)) hSLin (by norm_num) hSNorm
    refine ⟨⟨S, hSBound, hSAction⟩, ?_⟩
    have hAction (g) (hg : Amplitude g) :
        p.single (t g) = P (p.single g) - S (P (p.single g)) := by
      change p.single (u g - s (u g)) = _
      rw [single_sub p (hU g hg).1 (hS _ (hU g hg).1), (hU g hg).2.2, hSAction _ (hU g hg).1]
    have hTLin (g h) (hg : Amplitude g) (hh : Amplitude h) (a : ℂ) :
        p.single (t (a • g + h)) = a • p.single (t g) + p.single (t h) := by
      rw [hAction _ (amplitude_add (amplitude_smul a hg) hh), hAction g hg, hAction h hh,
        single_linear p hg hh, map_add, map_smul, map_add, map_smul, smul_sub]
      abel
    have hTNorm (g) (hg : Amplitude g) : ‖p.single (t g)‖ ≤ L ^ (-2 + ε) * normAmp g := by
      have hu := (hU g hg).1
      have hs := hS _ hu
      have hDiff : ‖p.single (t g)‖ = normAmp (s (u g) - u g) := by
        change ‖p.single (u g - s (u g))‖ = _
        rw [← single_norm p (amplitude_sub hs hu), single_sub p hu hs, single_sub p hs hu,
          norm_sub_rev]
      have hClip : normAmp (u g) ≤ normAmp g := by
        rw [← single_norm p hu, ← single_norm p hg, ← (hU g hg).2.2]
        exact (fromSpectral x.F.energy).toEvents.contract measurableSet_Iic (p.single g)
      rw [hDiff]
      exact (hBall j _ hu (hU g hg).2.1).trans
        (mul_le_mul_of_nonneg_left hClip (Real.rpow_nonneg hL.le _))
    obtain ⟨T, hTBound, hTAction, _⟩ :=
      exists_singleOperator p (fun g => p.single (t g)) hTLin (Real.rpow_nonneg hL.le _) hTNorm
    exact ⟨T, hTBound, hTAction⟩

end QG.Scalar.Scattering
