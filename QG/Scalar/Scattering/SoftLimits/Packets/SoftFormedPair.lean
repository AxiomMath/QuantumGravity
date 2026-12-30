import QG.Scalar.Scattering.SoftLimits.Packets.SoftFormed

/-! The two signed shifts under the exact on-shell test in SoftColumns. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

/-- The predicted pairing against the undilated ordered three-body test. -/
def softRead (v g : Sector 3) : ℂ :=
  ∫ k, (onShell k : ℂ) * ∑ j, conj (v k j) * g k j

variable {c : Constants} {U V : Set (Shell 2)} {F : Set (Sector 2)}
  {r R : ℝ} {u : Sector 2} {v : Sector 3}

set_option maxHeartbeats 1000000 in
/-- Absolute integrability and both signed identities hold before any
clock limit. All three angular contractions use the same incoming packet. -/
theorem soft_formed_pair (hUV : Hard U V) (hF : SmoothPackets c F U)
    (hu : u ∈ F) (hr : 0 < r)
    (hv : supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v) (a : ℝ) :
    let w := softHardOutput c V u
    (∀ t, Integrable (fun k => (onShell k : ℂ) *
      ∑ j, conj (v k j) * formed c a t u k j) volume) ∧
    softRead v (formed c a none u) = softRead v (softShiftProfile c a 0 w) -
      softRead v (softIncidentShift c a 0 u) ∧
    ∀ t : Dates, softRead v (formed c a (some t) u) =
      softRead v (formed c a none u) + softRead v (softIncidentShift c a t.incoming u) -
      softRead v (softShiftProfile c a t.outgoing w) := by
  intro w
  let P := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
  let J (z : Sector 3) (k : Shell 3) := (onShell k : ℂ) * ∑ j, conj (v k j) * z k j
  let i (s : ℝ) := softIncidentShift c a s u
  let o (s : ℝ) := softShiftProfile c a s w
  let G (t) := formed c a t u
  obtain ⟨hP,⟨δ,hδ,hleg⟩,hcone,_⟩ := softBand_data (R := R) hUV hr
  obtain ⟨C,hC,hbound⟩ := softIncidentShift_bound hUV hF hr R
  obtain ⟨_,_,hprof⟩ := hardShift_soft_profile c hUV hr R
  have hi (s) : Integrable (J (i s)) := by
    have hm (j) : Measurable (fun k => i s k j) :=
      softIncidentShift_measurable c a s (u := u)
        (fun j => ((hF.1 u hu).2.2 j 0).continuous.measurable) j
    obtain ⟨_,hL⟩ := (softBand_norm c hP hδ hleg (w := fun _ => i s)
      (Eventually.of_forall fun _ => hm) hC
      (Eventually.of_forall fun _ k hk => hbound a s u hu k hk.1 hk.2)).1.exists
    exact softBand_pairing_integrable c hv hδ hleg hL
  have ho (s) : Integrable (J (o s)) :=
    softBand_pairing_integrable c hv hδ hleg (hprof a s (softHardOutput_ordered hUV hF hu).2).1
  have h₀ : J (G none) =ᵐ[volume] J (o 0) - J (i 0) := by
    filter_upwards [hv.2] with k hk
    by_cases h : k ∈ P
    · have hsplit (j) : G none k j = o 0 k j - i 0 k j :=
        (soft_formed_split hUV hF hu a k h.1 (hcone k h).2 j).1
      simp only [J, Pi.sub_apply, hsplit, mul_sub, Finset.sum_sub_distrib]
    · simp [J, hk h]
  have h₁ (t : Dates) : J (G (some t)) =ᵐ[volume]
      J (G none) + J (i t.incoming) - J (o t.outgoing) := by
    filter_upwards [hv.2] with k hk
    by_cases h : k ∈ P
    · have hsplit (j) :
          G (some t) k j = G none k j + i t.incoming k j - o t.outgoing k j :=
        (soft_formed_split hUV hF hu a k h.1 (hcone k h).2 j).2 t
      simp only [J, Pi.sub_apply, Pi.add_apply, hsplit, mul_sub, mul_add,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
    · simp [J, hk h]
  have hstat := ((ho 0).sub (hi 0)).congr h₀.symm
  refine ⟨?_, (integral_congr_ae h₀).trans (integral_sub (ho 0) (hi 0)), ?_⟩
  · rintro (_ | t)
    · exact hstat
    exact ((hstat.add (hi t.incoming)).sub (ho t.outgoing)).congr (h₁ t).symm
  intro t
  refine (integral_congr_ae (h₁ t)).trans ?_
  exact (integral_sub (hstat.add (hi t.incoming)) (ho t.outgoing)).trans
    (congrArg (· - ∫ k, J (o t.outgoing) k) (integral_add hstat (hi t.incoming)))

end QG.Scalar.Scattering
