import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkChannelTest
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkColumn
import QG.Scalar.Scattering.Trees.Vertices.FastFiveLimit
import QG.Scalar.Scattering.SoftLimits.Packets.HardCartesian
import QG.Scalar.Scattering.SoftLimits.Packets.BracketScale

/-! The raising applied before the two outgoing cubic vertices.
Test the physical wave, including its occupation coefficient, in the
ordered output norm at every fast date. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields Recognition
open private symmetrize_rescalePacket from QG.Scalar.Scattering.SoftLimits.Packets.BracketScale

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {D : RareGapCut}
    {P Q : Set (Shell 2)} {F : Set (Sector 2)} {r R B : ℝ}
    {a s : ℕ → ℝ} {t : ℕ → Dates} {v : ℕ → Sector 3}

/-- Test the raised wave by the transpose of the outgoing walk.
The input to that transpose keeps the signed date of the raising. -/
theorem softMark_column_test {n m : ℕ} (hF : x.F = S.fock c.hbar)
    (V : ℕ → Sector 3) (hv : ∀ j, FastTreeL2 (V j))
    (X Y : ℕ → x.H.E) (d : ℕ → ℝ)
    (hY : FastTreeWalk c D (fun j (_ : Unit) => labTimedSector (s j) (V j)) m
      (fun j _ => S.wave (3+n) (x.F.free (s j) (Y j))))
    (U : ℕ → Sector (3+n)) (hu : ∀ j, FastTreeL2 (U j))
    (he : ∀ j, softMarkRaised x B (d j) n (X j) (Y j) =
      (RadialForms.coefficient 2 3 n : ℂ) *
        ((Real.sqrt 3 : ℂ) * sectorInner (x.F.wave (3+n) (Y j)) (U j)))
    (ht : ∀ (l : Spins 3) (w : ℕ → Shell 3 → ℂ), SoftMarkWord c D s U m w →
      (∀ j, MemLp (w j) 2 volume) →
      Tendsto (fun j => (∫ k, conj (V j k l) * w j k) / (a j : ℂ)^3) atTop (𝓝 0)) :
    Tendsto (fun j => softMarkRaised x B (d j) n (X j) (Y j) / (a j : ℂ)^3)
      atTop (𝓝 0) := by
  have h := softMark_word_test hY hu hv ht
  have h' := (h.const_mul (Real.sqrt 3 : ℂ)).const_mul (RadialForms.coefficient 2 3 n : ℂ)
  rw [mul_zero,mul_zero] at h'
  refine h'.congr fun j => ?_
  have hsame := fastTreeClock_dual (-(s j)) (-(s j)) (U j) (S.wave (3+n) (Y j))
  rw [neg_neg,sub_self,show labTimedSector 0 (U j) = U j by
    funext k i; simp [labTimedSector,cis]] at hsame
  rw [he j,← mul_div_assoc,← mul_div_assoc,
    Boson.sectorInner_congr (fastTreeClock_wave hF (s j) (3+n) (Y j)) EventuallyEq.rfl,hsame,
    show x.F.wave = S.wave by rw [hF]; rfl]

theorem softMark_before (p : Packets x) (hF : x.F = S.fock c.hbar)
    (hstage : ∀ n : ℕ, (3 : ℝ) ≤ D.stage ((2 : ℝ) ^ (D.first + n)) ∧
      (D.stage ((2 : ℝ) ^ (D.first + n)) : ℝ) ≤ 1 + Real.log (1 + (2 : ℝ) ^ (D.first + n)))
    (hB : 0 < B) (hb : B ≤ c.mass/2) (hard : Hard P Q) (hf : SmoothPackets c F P)
    (hr : 0 < r) (ht : fastDates a t) (ha : ∀ j, 0 < a j)
    {u : ℕ → Sector 2} (hu : ∀ j, u j ∈ F)
    (hv : ∀ j, supported {k : Shell 3 | firstTwo k ∈ Q ∧ ‖k 2‖ ∈ Icc r R} (v j))
    (hn : ∀ j, normSector (cartesian c (v j)) ≤ 1) (Y : ℕ → x.H.E)
    (hY : FastTreeWalk c D (fun j (_ : Unit) =>
      labTimedSector (t j).outgoing (cartesian c (softPacket (a j) (v j)))) 2
      (fun j _ => S.wave 3 (x.F.free (t j).outgoing (Y j))))
    (d : ℕ → ℝ) :
    Tendsto (fun j => softMarkRaised x B (d j) 0 (p.inject 2 (rescalePacket (a j) (u j))) (Y j) /
      (a j : ℂ)^3) atTop (𝓝 0) := by
  obtain ⟨hK,⟨δ,hδ,hfloor⟩,_⟩ := softBand_data (R := R) hard hr
  have ho (j) := ordered_cartesian_supported c hK
    (fun k hk i => norm_ne_zero_iff.mp (hδ.trans_le (hfloor k hk i)).ne') (hv j)
  let U j := softMarkFeed c B (a j) (d j) (u j)
  have hc (j) : FastTreeL2 (U j) ∧ ∀ y, softMarkRaised x B (d j) 0
      (p.inject 2 (rescalePacket (a j) (u j))) y =
      (RadialForms.coefficient 2 3 0 : ℂ) * ((Real.sqrt 3 : ℂ) * sectorInner (x.F.wave 3 y) (U j)) := by
    have he : symmetrize (rescalePacket (a j) (u j)) = rescalePacket (a j) (symmetrize (u j)) :=
      funext fun k => funext (symmetrize_rescalePacket _ _ k)
    have h := softMark_column_pair p hB hb (d j)
      (ordered_rescale c _ (ha j) _ (hf.1 _ (hu j)).2.1)
    rw [he] at h
    exact h
  refine softMark_column_test hF (fun j => cartesian c (softPacket (a j) (v j)))
    (fun j => (ordered_softPacket c (ha j) _ (ho j)).1) _ Y d hY U (fun j => (hc j).1)
    (fun j => (hc j).2 (Y j)) ?_
  intro l w hw hm
  exact softMark_channel_test hB hb hard hf hu hstage ht.1 ha (fastDates_both ht).2 hr hv ho hn l hw hm

end QG.Scalar.Scattering
