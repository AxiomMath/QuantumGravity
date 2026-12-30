import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkExchangeDecay
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkExchangeJoin
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkExchangeMeasurable
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkOutputMiss
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkOpposite

/-! A raising between opposite ends. The output permutation determines
one cutoff for all incoming split and spin terms. The remaining
permutations either return the daughter or transfer it to the other leg. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition

variable {c : Constants} {D : RareGapCut} {B r R : ℝ} {a t s d : ℕ → ℝ}
    {P Q : Set (Shell 2)} {F : Set (Sector 2)} {u : ℕ → Sector 2}

set_option maxHeartbeats 1200000 in
private theorem between_terms
    (hstage : ∀ n : ℕ, (3 : ℝ) ≤ D.stage ((2 : ℝ) ^ (D.first + n)) ∧
      (D.stage ((2 : ℝ) ^ (D.first + n)) : ℝ) ≤ 1 + Real.log (1 + (2 : ℝ) ^ (D.first + n)))
    (hB : 0 < B) (hb : B ≤ c.mass/2) (hard : Hard P Q) (hf : SmoothPackets c F P)
    (hu : ∀ j, u j ∈ F) (G : SoftMarkCutoff c P Q r R)
    (ha : Tendsto a atTop (𝓝[>] 0))
    (hT : Tendsto (fun j => max |a j * t j| |a j * s j|) atTop atTop)
    (hd : ∀ j, |a j * d j| ≤ max |a j * t j| |a j * s j|)
    (Y : SoftMarkArrow) (ρ : Equiv.Perm (Fin 3)) (η : Equiv.Perm (Fin 4)) :
    ∃ χ : Shell 1 × Shell 2 → ℝ,
      (∀ k : Shell 1, ∀ q, ‖c.hbar • k 0‖ ∈ Icc r R → q ∈ softMarkPairCut c Q → χ (k,q) = 1) ∧
      ∀ i l h (X : SoftMarkArrow) (π : Equiv.Perm (Fin 3)) (m : Spins 2)
        (σ : Equiv.Perm (Fin 2)), SoftMarkJoined c D B a s d Y ρ η χ i l h
          (fun j => softMarkSplitValue c D X π σ m j (a j) (t j) (u j)) := by
  rcases softMark_output_cases ρ η with hm | ⟨τ,κ,hr⟩
  · exact ⟨G.weight,fun _ _ => G.on_band,
      softMark_output_miss hB hb hard hf G hstage ha t s d hu Y ρ η hm⟩
  refine ⟨fun x => G.weight (x.1,x.2 ∘ τ),fun k q hk hq =>
    G.on_band hk ((softMarkPairCut_perm c Q q τ).mpr hq),?_⟩
  intro i l h X π m σ
  rcases softMark_internal_cases κ π with he | ⟨b,κ',hc,he⟩
  · let A : SoftMarkExchange := ⟨X,Y,κ,π,σ,false,m,i,l,h⟩
    exact A.joined (ρ := ρ) (η := η) ha τ hr
      (SoftMarkExchange.same (A := A) hB hb hard hf hu G hstage ha t s d he)
  let A : SoftMarkExchange := ⟨X,Y,κ',π,σ,b,m,i,l,h⟩
  obtain ⟨C,hC⟩ := A.bounds c D hB hb hard hf G hstage hc
  have hbox : ∀ᶠ j in atTop, SoftMarkRowBox (A.row c (a j))
      (A.sample c D B j (a j) (t j) (s j) (d j) (u j) G.weight) C G.M := by
    filter_upwards [ha.eventually hC] with j hj
    obtain ⟨hm,hn⟩ := A.measurable c D B j (a j) (t j) (s j) (d j) hf (hu j) G.continuous
    exact ⟨hm,hn,hj j (t j) (s j) (d j) (u j) (hu j)⟩
  refine A.joined (ρ := ρ) (η := η) ha τ ?_
    (SoftMarkExchange.crossed (A := A) hc hB hb hard hf hu G ha hT hd hbox)
  intro q k p x
  refine ⟨(hr q k p).1,?_⟩
  dsimp only [x,A,SoftMarkExchange.post]
  rw [(hr q k p).2,← he]
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte,sub_sub_cancel]

variable {x : Realized c} {S : Sectors x.H} {v : ℕ → Sector 3} {dates : ℕ → Dates}

/-- The normalized one-spectator pairing vanishes for either signed date,
uniformly in the ordered output and the smooth incident family. -/
theorem softMark_between (hF : x.F = S.fock c.hbar)
    (hstage : ∀ n : ℕ, (3 : ℝ) ≤ D.stage ((2 : ℝ) ^ (D.first + n)) ∧
      (D.stage ((2 : ℝ) ^ (D.first + n)) : ℝ) ≤ 1 + Real.log (1 + (2 : ℝ) ^ (D.first + n)))
    (hB : 0 < B) (hb : B ≤ c.mass/2) (hard : Hard P Q) (hf : SmoothPackets c F P)
    (hr : 0 < r) (hR : r ≤ R) (ht : fastDates a dates) (ha : ∀ j, 0 < a j)
    (hu : ∀ j, u j ∈ F)
    (hv : ∀ j, supported {k : Shell 3 | firstTwo k ∈ Q ∧ ‖k 2‖ ∈ Icc r R} (v j))
    (hn : ∀ j, normSector (cartesian c (v j)) ≤ 1) (X Y : ℕ → x.H.E)
    (hX : FastTreeWalk c D (fun j (_ : Unit) =>
      labTimedSector (dates j).incoming (cartesian c (rescalePacket (a j) (u j)))) 1
      (fun j _ => S.wave 3 (x.F.free (dates j).incoming (X j))))
    (hY : FastTreeWalk c D (fun j (_ : Unit) =>
      labTimedSector (dates j).outgoing (cartesian c (softPacket (a j) (v j)))) 1
      (fun j _ => S.wave 4 (x.F.free (dates j).outgoing (Y j))))
    (hd : ∀ j, |a j * d j| ≤ max |a j * (dates j).incoming| |a j * (dates j).outgoing|) :
    Tendsto (fun j => softMarkRaised x B (d j) 1 (X j) (Y j) / (a j : ℂ)^3) atTop (𝓝 0) := by
  obtain ⟨G⟩ := softMark_cutoff c hard hr hR
  obtain ⟨hK,⟨δ,hδ,hfloor⟩,_⟩ := softBand_data (R := R) hard hr
  have ho (j) := ordered_cartesian_supported c hK
    (fun k hk i => norm_ne_zero_iff.mp (hδ.trans_le (hfloor k hk i)).ne') (hv j)
  have hT : Tendsto (fun j => max |a j * (dates j).incoming| |a j * (dates j).outgoing|)
      atTop atTop :=
    tendsto_atTop_mono (fun _ => (le_abs_self _).trans (le_max_right _ _)) (fastDates_both ht).2
  exact softMark_assemble (t := fun j => (dates j).incoming) (s := fun j => (dates j).outgoing)
    hF hB hb ha hard.2.1 hv ho hn (fun j => cartesian c (rescalePacket (a j) (u j)))
    (fun j => (ordered_rescale c _ (ha j) _ (hf.1 _ (hu j)).2.1).1) X Y hX hY
    (between_terms (t := fun j => (dates j).incoming) (s := fun j => (dates j).outgoing)
      hstage hB hb hard hf hu G ht.1 hT hd)

end QG.Scalar.Scattering
