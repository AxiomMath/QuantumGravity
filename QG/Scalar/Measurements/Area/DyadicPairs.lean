import QG.Scalar.Measurements.Area.Infrared
import QG.Scalar.Measurements.Area.LowBlock.BalancedFit
import QG.Scalar.Measurements.Area.Synthesis.RestrictedCounts
import QG.Scalar.Measurements.Area.Synthesis.RestrictedPairs

/-! The simultaneous restricted family on the actual white Hilbert space.
The pole cut, the frame and all prices are common to the real and imaginary
targets and to every slot. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Classical

namespace QG.Scalar.Measurements.Area

open ScalarModel ScalarModel.Null Boson LowBlock Synthesis Exterior

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024

variable {c : Constants}

/-- Use the dyadic cut of the physical shear. The balanced coefficients
may vary with the slot and angular row. The probes are shared. -/
theorem dyadic_infraredPairs (shear : Shear c) {n : ℕ} (hcut : shear.cut = dyadicCut n)
    (b : WhiteBasis) : HasInfraredPairs shear b := by
  obtain ⟨H,hH,hLeg⟩ := shellLeg_norm_le
  obtain ⟨C,K,hCross⟩ := packet_cross (c := c) b
  obtain ⟨A,hFit⟩ := exists_balanced_fit shear
  obtain ⟨q,hq,hCount⟩ := eventually_restrictedCounts c shear.cut C K H hH
  refine ⟨q,hq,?_⟩
  filter_upwards [eventually_ge_atTop A,hCount] with a ha hc
  intro L hL₁ hL hLa k hk y₀ y₁ hy₀ hy₁ _ _ hHigh
  let m := ⌈a^8⌉₊
  let M := ⌈a^16⌉₊
  let d := jointDegree m
  let J := ⌈a^1024⌉₊
  let R := a^4096
  let N := ⌈R^3⌉₊
  let X := Real.exp (R/128)
  let B := Real.exp (((m : ℝ)+2+1/64)*R)
  let Y := X*B
  obtain ⟨ha₂,hR,hR₄,hSqrt,hRq,hK,hd,hMix,hFirst,hDim,hBands,hNorm,hSmall,
    hSize,hPairs,hPrice⟩ := hc k hk
  have hR₀ : 0 ≤ R := (by norm_num : (0:ℝ) ≤ 100000).trans hR
  have ha₁ : 1 ≤ a := by linarith only [ha₂]
  have hR' : a^100 ≤ R := (pow_le_pow_right₀ ha₁ (by decide : 100 ≤ 400)).trans hR₄
  have hX : 1 ≤ X := Real.one_le_exp (by positivity)
  have hB : 1 ≤ B := Real.one_le_exp (by positivity)
  have hY : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hX hB
  obtain ⟨t,ht,hsep⟩ := exists_bands (ι := Fin k × Fin J) shear.cut hR hFirst hL₁
    (by linarith only [hLa,hSqrt]) hBands
  let band (i : Fin k) (p : Fin J) : BandScale shear.cut L R (t (i,p)) := ht (i,p)
  have apart (i : Fin k) (p r : Fin J) (h : p ≠ r) :
      ∀ x, bandBox R (t (i,p)) x → ¬bandCore (t (i,r)) x :=
    hsep (i,p) (i,r) (fun he => h (congrArg Prod.snd he))
  have between (i j : Fin k) (h : i ≠ j) (p r : Fin J) :
      ∀ x, bandBox R (t (i,p)) x → ¬bandCore (t (j,r)) x :=
    hsep (i,p) (j,r) (fun he => h (congrArg Prod.fst he))
  have hcard : Fintype.card (RestrictionIndex d M) < Fintype.card (Fin J) := by
    rw [Fintype.card_fin]
    exact hDim
  let y (f : Bool) := if f then y₁ else y₀
  have hy (f : Bool) : ‖y f‖ ≤ 1 := by
    cases f
    · exact hy₀
    · exact hy₁
  have hz (f : Bool) (j : ModeIndex) (hj : a < (j.degree : ℝ)) : whiteRadialEquiv (y f) j = 0 := by
    cases f
    · exact (hHigh j hj).1
    · exact (hHigh j hj).2
  choose v u hv hu hfix hpp hmom using fun (i : Fin k) (f : Bool) =>
    hFit a ha hR₄ hL (band i) (apart i) (y f) (hy f) (hz f) hcard
  let r (i : Fin k) (f : Bool) (e : FitIndex a) :=
    packetSum (band i) (v i f e) none e.2.2.1
  let s (i : Fin k) (f : Bool) (e : FitIndex a) :=
    packetSum (band i) (u i f e) (some e.2.1) e.2.2.2
  let probes (z : Fin k × Fin J × ProbeIndex (probeDegree d N C)) :=
    probeLabel R (t (z.1,z.2.1)) (probeDegree d N C) z.2.2
  refine infraredPairs_of_raw shear b q hL ha₂ hR' hRq hX hY probes r s y₀ y₁
    hSize hPairs hPrice ?_ hfix ?_ ?_ ?_ ?_
  · intro i f e
    have h₁ := packetSum_norm (band i) (v i f e) none e.2.2.1 (hv i f e)
      (fun p => hLeg (band i p).pos _ _)
    have h₂ := packetSum_norm (band i) (u i f e) (some e.2.1) e.2.2.2 (hu i f e)
      (fun p => hLeg (band i p).pos _ _)
    rw [Fintype.card_fin,mul_one] at h₁
    rw [Fintype.card_fin] at h₂
    exact ⟨h₁.trans hNorm,h₂.trans (mul_le_mul_of_nonneg_right hNorm (Real.exp_nonneg _))⟩
  · intro i f e
    refine ⟨packetSum_mask shear hL (band i) (v i f e) e.2.2.1, hpp i f e,?_⟩
    intro Q hQ horth
    have htest (p : Fin J) := hCross N hK shear hcut (band i p) (Nat.le_ceil (R^3))
      hd hMix e.2.2.1 (shellLeg (band i p).pos none e.2.2.1)
      (shellLeg_markedBand (band i p).pos e.2.2.1).1 (shellLeg_scalarPacket (band i p).pos _)
      (whiteMomentProjection (lowRadius R) M) Q (slot_moment_norm_le _ _) hQ
      (fun z l => horth z (i,p,l))
    have bound := packetSum_cross shear hL (band i) (v i f e) (hv i f e) e.2.2.1
      b (whiteMomentProjection (lowRadius R) M) Q htest
    rw [Fintype.card_fin] at bound
    exact bound.mono hSmall
  · intro i j hij f g e l
    exact ⟨packetSum_disjoint shear hL (band i) (band j) (between i j hij)
      (v i f e) (v j g l) e.2.2.1 none l.2.2.1,
      packetSum_disjoint shear hL (band i) (band j) (between i j hij)
        (v i f e) (u j g l) e.2.2.1 (some l.2.1) l.2.2.2⟩
  · intro i f j hj l _
    exact (hmom i f j l (.inl hj)).trans (by rw [hz f j hj,inner_zero_right])
  · exact fun i f j l hl => hmom i f j l (.inr hl)

theorem lateShear_infraredPairs (c : Constants) (b : WhiteBasis) :
    HasInfraredPairs (lateShear c) b :=
  dyadic_infraredPairs (lateShear c) (lateShear_spec c).1 b

end QG.Scalar.Measurements.Area
