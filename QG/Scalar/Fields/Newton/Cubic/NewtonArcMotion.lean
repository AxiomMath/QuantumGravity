import QG.Scalar.Fields.Newton.Cubic.NewtonArcFlow
import QG.Scalar.Fields.Newton.Cubic.NewtonArcEnergy
import QG.Scalar.Fields.Newton.Cubic.NewtonArcSpeedSub
import QG.Scalar.Fields.Newton.Cubic.NewtonArcVelocity

/-! The signed integral curve of the masked shell velocity. Its
initial representative is fixed and it moves little in the same
label norm used to price the translated column. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open QG.Scalar.Laboratory (newton_lower_label NewtonArcVelocity)
open private weightAmp_real_smul ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private theorem arc_motion_continuous {f : ℝ → Amp} {u L : ℝ} {g : Amp}
    (hL : 0 < L) (hw : ∀ s, Amplitude (weightAmp (labelWeight 70) (f s)))
    (hd : HasDerivAt (fun s => ampLp (weightAmp (labelWeight 70) (L • f s)))
      (ampLp (weightAmp (labelWeight 70) g)) u) :
    ContinuousAt (fun s => normAmp (weightAmp (labelWeight 70) (f s))) u := by
  have he : (fun s => normAmp (weightAmp (labelWeight 70) (f s))) =
      fun s => L⁻¹ * ‖ampLp (weightAmp (labelWeight 70) (L • f s))‖ := by
    funext s
    rw [weightAmp_real_smul,ampLp_real_smul (hw s),norm_smul,Real.norm_of_nonneg hL.le,
      ampLp_norm (hw s),inv_mul_cancel_left₀ hL.ne']
  rw [he]
  exact hd.continuousAt.norm.const_mul _

/-- The rate, the displacement tolerance and the bound on the input
are fixed before the scale, the choice of shells, and the meeting.
The interval includes both endpoints in either orientation. -/
theorem newton_arc_motion {N j₀ : ℕ} {c : Constants} {W : Windows}
    (C : WickVertexCubeFamily N) {w : SplittingWindows N c} (hw : Scheduled W j₀ w)
    {δ D b ε τ : ℝ} (hδ : 0 < δ) (hD : 0 < D) (hb : 0 < b) (hε : 0 < ε) (hτ : 0 < τ)
    {n : ℕ} (hn : 3 ≤ n) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (z : Bool) (s : Finset ℕ),
      (∀ i ∈ s, newtonProfileRegion w z L i) →
      ∀ (j : ℕ) {x : Amp}, Amplitude x → (∀ m, Amplitude (weightAmp (labelWeight m) x)) →
        normAmp (weightAmp (labelWeight n) x) + 1 ≤ D →
        ∃ (f : ℝ → Amp) (hf : ∀ u, Amplitude (f u)), f 0 = x ∧
          (∀ u m, Amplitude (weightAmp (labelWeight m) (f u))) ∧
          ∀ u ∈ Icc (-1:ℝ) 1,
            normAmp (weightAmp (labelWeight n) (f u)) ≤ normAmp (weightAmp (labelWeight n) x) + 1 ∧
            xNorm 2 (toEnergy c (f u) - toEnergy c x) ≤ τ ∧
            |normAmp (toEnergy c (f u))^2 - normAmp (toEnergy c x)^2| ≤ τ ∧
            ContinuousAt (fun t => normAmp (weightAmp (labelWeight 70) (f t))) u ∧
            let g := newtonCubicSpeed C w δ j s hL (hf u)
            Amplitude g ∧ (b ≤ normAmp (toEnergy c (f u))^2 → NewtonArcVelocity c L ε (f u) g) ∧
            HasDerivAt (fun t => ampLp (weightAmp (labelWeight 1) (L • f t)))
              (ampLp (weightAmp (labelWeight 1) g)) u := by
  obtain ⟨κ,hκ,energy⟩ := newton_arc_energy c hn hD hτ
  let η := min κ 1
  have hη : 0 < η := lt_min hκ one_pos
  have hRate := div_pos (half_pos hη) hD
  filter_upwards [newton_arc_speed C hw hδ hD hRate n, newton_arc_velocity C hw hδ hD hb hε]
    with L speed velocity hL z s hs j x hx hxW hX
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨B,hB,support⟩ := newton_arc_support C w δ j s hL hs
  obtain ⟨K,hK,lip⟩ := newton_arc_speed_sub C w hδ hD n j s hL hs
  let F : ∀ {f : Amp}, Amplitude f → Amp := fun {_} hf => newtonCubicSpeed C w δ j s hL hf
  have small {f : Amp} (hf : Amplitude f) (hfW : ∀ m, Amplitude (weightAmp (labelWeight m) f))
      (hN : normAmp (weightAmp (labelWeight n) f) ≤ D) :
      normAmp (weightAmp (labelWeight n) (F hf)) ≤ L * (η/2) := by
    have h₀ := (newton_lower_label (Nat.zero_le _) hf (hfW n)).2.trans hN
    exact (speed hL z s hs j hf hfW h₀).trans
      ((mul_le_mul_of_nonneg_left hN (mul_nonneg hL₀.le hRate.le)).trans_eq
        (by rw [mul_assoc, div_mul_cancel₀ _ hD.ne']))
  obtain ⟨f,hf,hStart,hW,path⟩ := newton_arc_flow n hη hK hB hL F
    (fun {_} h => support h) (fun {_} h hw' hN => small h hw' (hN.trans hX))
    (fun {_ _} ha hb' hwa hwb a b' => lip ha hb' hwa hwb (a.trans hX) (b'.trans hX))
    hx hxW (add_le_add le_rfl (min_le_right _ _))
  refine ⟨f,hf,hStart,hW,?_⟩
  intro u hu
  obtain ⟨dist,size,deriv⟩ := path u hu
  have hN := size.trans hX
  have h₃ := (newton_lower_label hn (hf u) (hW u n)).2.trans hN
  obtain ⟨_,_,_,step,drift⟩ := energy hx (hf u) (hxW n) (hW u n)
    ((le_add_of_nonneg_right zero_le_one).trans hX) hN (dist.trans (min_le_left _ _))
  exact ⟨size,step,drift,arc_motion_continuous hL₀ (fun t => hW t 70) (deriv 70),
    (support (hf u) (hW u)).1,velocity hL z s hs j (hf u) (hW u) h₃,deriv 1⟩

end QG.Scalar.Fields
