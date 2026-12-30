import QG.Scalar.Dynamics.Einstein.Fluctuations.OrdinaryInsert
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleLabel
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleLines
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleFlat
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleProduct

/-! Variations of the relative displacement on either side of a
placement. The unit phase of the Weyl product cancels in the conjugation.
The extra L for each of the first two variations is retained here. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1150000

variable {c : Constants} {x : Realized c} {s : ResponseScale}
    (w : Field x) {S : Sectors x.H} (hF : x.F = S.fock c.hbar)

include w hF in
private theorem ordinary_scaled_lines {d : ℕ → Amp} (hd : ScaleLabel s.L d) (a : ℝ) :
    let k := s.L * s.R
    let A := fun n (t : ℝ) => unitaryOp (S.displacement ((a*t) • (s.L n • d n)))
    let B := fun n (t : ℝ) => unitaryOp (S.displacement ((a*t^2) • (s.L n • d n)))
    ScaleJet x.F.energy s k 1 1 A A ∧ ScaleJet x.F.energy s k 1 1 B B := by
  intro k A B
  let g := fun n => s.L n • d n
  have hk : ∀ᶠ n in atTop, 1 ≤ k n := s.range.mono fun _ h =>
    one_le_mul_of_one_le_of_one_le (h.1.trans h.2) h.1
  have hStone : ∀ᶠ n in atTop, Stone (w.freeΦ (g n)) (fun t => S.displacement (t • g n)) := by
    filter_upwards [hd.valid] with n hn
    have hs := w.ordinary _ (line_valid hn.1 (s.L n))
    rw [hF] at hs
    exact hs
  have h (τ : ℝ) := scale_stone_lines hk hStone
    (fun {_ _} hu => ScaleColumn.ordinary_insert hu w S hF hd.valid hd.size) τ
  refine ⟨(h a).1,?_⟩
  simpa only [B,g,show ∀ t : ℝ, 2*a*(t^2/2) = a*t^2 by intro t; ring] using (h (2*a)).2

private theorem displacement_flat {r : ℕ → ℝ → Amp}
    (hr : ∀ᶠ n in atTop, ∃ M ≥ (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ), Amplitude (r n t) ∧
      Amplitude (weightAmp (labelWeight 1) (r n t)) ∧
      normAmp (weightAmp (labelWeight 1) (r n t)) ≤ M)
    (S : Sectors x.H) (hE : x.F = S.fock c.hbar) :
    let V := fun n (t : ℝ) => S.displacement (t^3 • (s.L n • r n t))
    let A := fun n t => unitaryOp (V n t)
    let B := fun n t => unitaryOp (V n t).symm
    ScaleJet x.F.energy s (s.L*s.R) 1 1 A A ∧ ScaleJet x.F.energy s (s.L*s.R) 1 1 B B := by
  intro V A B
  have hk : ∀ᶠ n in atTop, 0 ≤ (s.L*s.R) n := s.range.mono fun _ h =>
    mul_nonneg ((zero_le_one.trans h.1).trans h.2) (zero_le_one.trans h.1)
  obtain ⟨C,hC,hPrice⟩ := marked_ordinary_displacement_price S c.quantum
  have hZero (n : ℕ) (v : x.H.E) : V n 0 v = v := by
    simp only [V,zero_pow (by decide : 3 ≠ 0),zero_smul,S.displacement_zero]
  have hBound : ∀ᶠ n in atTop, ∀ {u v}, Graph (x.F.energy.power 1) u v →
      ∃ D : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), ‖V n t u - u‖ ≤ D * |t|^3 := by
    filter_upwards [hr] with n hn
    obtain ⟨M,_,hM⟩ := hn
    intro u v hv
    rw [hE] at hv
    refine ⟨C * (|s.L n| * M) * ‖v‖,?_⟩
    filter_upwards [hM] with t ht
    have hw : Amplitude (weightAmp (labelWeight 1) (s.L n • r n t)) := by
      rw [weightAmp_real_smul]
      exact line_valid ht.2.1 _
    refine (hPrice (line_valid (line_valid ht.1 (s.L n)) (t^3)) ?_ hv).trans ?_
    · rw [weightAmp_real_smul]
      exact line_valid hw _
    rw [weightAmp_real_smul,normAmp_real_smul _ hw,weightAmp_real_smul,
      normAmp_real_smul _ ht.2.1,abs_pow]
    calc
      _ ≤ C * (|t|^3 * (|s.L n| * M)) * ‖v‖ := by gcongr; exact ht.2.2
      _ = _ := by ring
  refine ⟨scale_flat hk (hBound.mono fun n hn => ⟨hZero n,hn⟩),?_⟩
  apply scale_flat hk
  filter_upwards [hBound] with n hn
  refine ⟨fun v => (V n 0).symm_apply_eq.mpr (hZero n v).symm,?_⟩
  intro u v hv
  obtain ⟨D,hD⟩ := hn hv
  refine ⟨D,?_⟩
  filter_upwards [hD] with t ht
  rwa [← (V n t).norm_map, map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]

include w hF in
theorem scale_displaced_lines {d e : ℕ → Amp} {r : ℕ → ℝ → Amp}
    (hd : ScaleLabel s.L d) (he : ScaleLabel s.L e)
    (hr : ∀ᶠ n in atTop, ∃ M ≥ (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ), Amplitude (r n t) ∧
      Amplitude (weightAmp (labelWeight 1) (r n t)) ∧
      normAmp (weightAmp (labelWeight 1) (r n t)) ≤ M) :
    let V := fun n (t : ℝ) => ((S.displacement (t^3 • (s.L n • r n t))).trans
      (S.displacement (t^2 • (s.L n • e n)))).trans (S.displacement (t • (s.L n • d n)))
    let A := fun n t => unitaryOp (V n t)
    let B := fun n t => unitaryOp (V n t).symm
    ScaleJet x.F.energy s (s.L*s.R) 1 1 A A ∧ ScaleJet x.F.energy s (s.L*s.R) 1 1 B B := by
  intro V A B
  obtain ⟨h₃,g₃⟩ := displacement_flat (s := s) hr S hF
  have h₁ := (ordinary_scaled_lines w hF hd 1).1
  have h₂ := (ordinary_scaled_lines w hF he 1).2
  have g₁ := (ordinary_scaled_lines w hF hd (-1)).1
  have g₂ := (ordinary_scaled_lines w hF he (-1)).2
  constructor
  · have h := h₁.product (h₂.product h₃)
    simp only [one_mul] at h
    exact h
  · have h := (g₃.product g₂).product g₁
    simp only [one_mul] at h
    apply h.congr
    all_goals
      filter_upwards [hd.valid,he.valid] with n hdn hen
      funext t
      simp only [B,V,LinearIsometryEquiv.symm_trans,
        S.displacement_symm (line_valid (line_valid hdn.1 _) _),
        S.displacement_symm (line_valid (line_valid hen.1 _) _),neg_mul,one_mul,neg_smul]
      rfl

end QG.Scalar.Fields
