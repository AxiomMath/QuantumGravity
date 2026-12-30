import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleJet
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleLetters

noncomputable section
open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Dynamics.Einstein (cutEntry)

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem scalePair_kick_deriv (w : Field x) {A : Shear c}
    {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (z : Label) {s : ResponseScale} {p : ℕ → ℝ} {u v : ℕ → x.H.E}
    (h : ScalePair x.F.energy s p u v) :
    ∃ d e : ℕ → x.H.E,
      ScalePair x.F.energy s (s.kick * p)
        (fun n => Complex.I • d n) (fun n => Complex.I • e n) ∧
      ∀ᶠ n in atTop, let V := cutEntry x (s.L n)
        let g := s.L n • dilate (s.L n) (amplitude c.hbar z)
        Graph (w.Φ g).operator (V (u n)) (V (d n)) ∧
        Graph (w.Φ g).operator (V (v n)) (V (e n)) := by
  obtain ⟨d, hd, hdu⟩ := ScaleColumn.kick w hx hF z h.actual
  obtain ⟨e, he, hev⟩ := ScaleColumn.kick w hx hF z h.ideal
  obtain ⟨b, hb, hbg⟩ := ScaleColumn.kick w hx hF z h.gap
  have hGapEq : b =ᶠ[atTop] fun n => d n - e n := by
    filter_upwards [hdu, hev, hbg] with n hdu hev hbg
    have hSub := graphSub hdu hev
    rw [← map_sub, ← map_sub] at hSub
    exact (cutEntry x (s.L n)).injective (graphUnique hbg hSub)
  have hPrice : s.kick * (s.clock * p) = s.clock * (s.kick * p) :=
    mul_left_comm _ _ _
  have hPair : ScalePair x.F.energy s (s.kick * p) d e :=
    ⟨hd, he, hPrice ▸ hb.congr hGapEq⟩
  refine ⟨d, e, hPair.smul (a := fun _ => Complex.I) zero_le_one ?_, hdu.and hev⟩
  exact .of_forall fun _ => Complex.norm_I.le

/-- The uncentred kick line carries both columns at the original value
price, and pays one kick factor for each variation. -/
theorem response_scale_kick (w : Field x) {A : Shear c}
    {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (z : Label) (s : ResponseScale) :
    let U := fun n => responseFrameLine w (cutEntry x (s.L n))
      (s.L n • dilate (s.L n) (amplitude c.hbar z)) 0
    ScaleJet x.F.energy s s.kick 1 1 U U := by
  intro U
  let g := fun n => s.L n • dilate (s.L n) (amplitude c.hbar z)
  have hg : ∀ᶠ n in atTop, Amplitude (g n) :=
    (s.large.eventually_gt_atTop 0).mono fun n hL =>
      line_valid (dilate_valid hL (amplitude_valid c.quantum z)) (s.L n)
  have hZero : ∀ᶠ n in atTop, U n 0 = 1 :=
    hg.mono fun n hn => (response_frame_line w (cutEntry x (s.L n)) hn 0).1
  refine ⟨s.kick_nonneg, ?_, ?_⟩
  · filter_upwards [hg] with n hn
    obtain ⟨_, _, hIso, hCont⟩ := response_frame_line w (cutEntry x (s.L n)) hn 0
    exact ⟨ResponseStrong.of_isometry hIso hCont, ResponseStrong.of_isometry hIso hCont⟩
  · intro p u v h
    obtain ⟨d, e, hFirst, hGraph⟩ := scalePair_kick_deriv w hx hF z h
    obtain ⟨y, q, hSecond, hGraph'⟩ := scalePair_kick_deriv w hx hF z hFirst
    have hValue : ScalePair x.F.energy s p (fun n => U n 0 (u n)) (fun n => U n 0 (v n)) :=
      h.congr (hZero.mono fun n hn => by simp only [hn, one_apply_eq_self])
        (hZero.mono fun n hn => by simp only [hn, one_apply_eq_self])
    simp only [one_mul]
    refine ⟨_, _, _, _, hValue, hFirst, hSecond, ?_⟩
    filter_upwards [hg, hZero, hGraph, hGraph'] with n hn h₀ h₁ h₂
    let V := cutEntry x (s.L n)
    have hDeriv {a b : x.H.E} (hG : Graph (w.Φ (g n)).operator (V a) (V b))
        (t : ℝ) : HasDerivAt (fun r => U n r a) (U n t (Complex.I • b)) t := by
      simpa only [Complex.ofReal_zero, zero_smul, sub_zero, V.symm_apply_apply] using
        response_frame_line_deriv w V hn 0 hG t
    have hExpand {a b k : x.H.E}
        (hG : Graph (w.Φ (g n)).operator (V a) (V b))
        (hG' : Graph (w.Φ (g n)).operator (V (Complex.I • b)) (V k)) :
        ResponseExpansion (fun t => U n t a) (Complex.I • b) (Complex.I • k) := by
      have hEq (j : x.H.E) : U n 0 j = j := by rw [h₀, one_apply_eq_self]
      simpa only [ResponseExpansion, hEq] using
        response_peano (hDeriv hG) (by simpa only [hEq] using hDeriv hG' 0)
    exact ⟨hExpand h₁.1 h₂.1, hExpand h₁.2 h₂.2⟩

end QG.Scalar.Fields
