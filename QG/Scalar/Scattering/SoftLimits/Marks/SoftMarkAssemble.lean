import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkProbe

/-! Reassemble the two spin sums and apply the normalized estimate
to the measured output. No choice of a representative of the test
packet is needed at the intermediate shifted momentum. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.HardShift Fields Recognition

variable {c : Constants} {D : RareGapCut} {B r R : ℝ} {a t s d : ℕ → ℝ}
    {Q : Set (Shell 2)} {v : ℕ → Sector 3} {x : Realized c} {S : Sectors x.H}

set_option maxHeartbeats 900000 in
private theorem joined_test (ha : ∀ j, 0 < a j)
    (hQ : IsCompact Q) (hv : ∀ j, supported {k : Shell 3 | firstTwo k ∈ Q ∧ ‖k 2‖ ∈ Icc r R} (v j))
    (ho : ∀ j, Ordered (cartesian c (v j))) (hn : ∀ j, normSector (cartesian c (v j)) ≤ 1)
    (V : ℕ → Sector 3) (W : ℕ → Sector 4) (l : Spins 4)
    (hrow : ∀ j, ∀ᵐ y : Shell 4 ∂volume, ∀ w : ℂ,
      let k := softMarkSlot c y
      let F (i : Fin 2) (h : Spins 2) :=
        softMarkProbe c B (d j) i l h (fun u => V j u ![h 0,h 1,l 3]) w y
      (∀ i h, Integrable (F i h) (hardShiftRowMeasure k)) →
      w * W j y l = ∑ i : Fin 2, ∑ h : Spins 2, ∫ z, F i h z ∂hardShiftRowMeasure k)
    (Y : SoftMarkArrow) (ρ : Equiv.Perm (Fin 3)) (η : Equiv.Perm (Fin 4))
    (χ : Shell 1 × Shell 2 → ℝ)
    (hχ : ∀ k : Shell 1, ∀ q, ‖c.hbar • k 0‖ ∈ Icc r R → q ∈ softMarkPairCut c Q → χ (k,q) = 1)
    (hterm : ∀ i h, SoftMarkJoined c D B a s d Y ρ η χ i l h
      (fun j u => V j u ![h 0,h 1,l 3])) (m : Spins 3) :
    let f := softMarkPerm ρ (softMarkJoin c D Y s (softMarkPerm η (fun j y => W j y l)))
    (∀ j, MemLp (f j) 2 volume) →
    Tendsto (fun j => (∫ k, conj (cartesian c (softPacket (a j) (v j)) k m) * f j k) /
      (a j : ℂ)^3) atTop (𝓝 0) := by
  intro f hf
  let y j := softMarkPoint (a j) ρ η
  let K j x p := softMarkSlot c (y j x p)
  let w (j : ℕ) (x : Shell 1 × Shell 2) p :=
    softMarkOuter c D Y j (a j) (s j) (χ x) (softMarkExit (a j) ρ x 0) (a j • p)
  let F i (h : Spins 2) j x p :=
    softMarkProbe c B (d j) i l h (fun u => V j u ![h 0,h 1,l 3]) (w j x p) (y j x p)
  have hsum (i h) : SoftMarkSum K (F i h) := hterm i h
  let M i h j := softMarkMean (K j) (F i h j)
  let A i h j x := ∫ p, M i h j x p
  have hsmall : SoftMarkSmall (fun j x => ∑ i : Fin 2, ∑ h : Spins 2, A i h j x) :=
    SoftMarkSmall.sum (f := fun i j x => ∑ h : Spins 2, A i h j x) _ fun i _ =>
      SoftMarkSmall.sum (f := A i) _ fun h _ => (hsum i h).2.2
  refine hsmall.test hQ ha hv ho hn m hf ?_
  have hI := eventually_all.mpr fun i => eventually_all.mpr fun h =>
    (hsum i h).1.and (hsum i h).2.1
  filter_upwards [hI] with j hj
  have hrow' := Measure.ae_ae_of_ae_prod ((softMarkPoint_quasi (ha j) ρ η).ae (hrow j))
  filter_upwards [hrow'] with x hx hk hq
  have hw : χ x = 1 := hχ x.1 x.2 hk hq
  have hM (i h) : Integrable (M i h j x) volume := (hj i h).2 x
  have hM' (i) : Integrable (fun p => ∑ h : Spins 2, M i h j x p) volume :=
    integrable_finsetSum _ fun h _ => hM i h
  calc
    _ = ∫ p, ∑ i : Fin 2, ∑ h : Spins 2, M i h j x p := by
      rw [integral_finsetSum _ fun i _ => hM' i]
      exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun h _ => hM i h).symm
    _ = ∫ p, w j x p * W j (y j x p) l := by
      apply integral_congr_ae
      filter_upwards [hx] with p hp
      exact (hp (w j x p) (fun i h => (hj i h).1 x p)).symm
    _ = _ := by
      simp only [w,hw]
      exact softMark_outer_integral c D Y ρ η j (s := s) (ha j) (fun j k => W j k l) x

/-- It suffices to prove decay for a fixed spin and an actual incoming
split, before making either of the finite sums in the raising. -/
theorem softMark_assemble (hF : x.F = S.fock c.hbar)
    (hB : 0 < B) (hb : B ≤ c.mass/2) (ha : ∀ j, 0 < a j) (hQ : IsCompact Q)
    (hv : ∀ j, supported {k : Shell 3 | firstTwo k ∈ Q ∧ ‖k 2‖ ∈ Icc r R} (v j))
    (ho : ∀ j, Ordered (cartesian c (v j))) (hn : ∀ j, normSector (cartesian c (v j)) ≤ 1)
    (U : ℕ → Sector 2) (hu : ∀ j, FastTreeL2 (U j)) (X Y : ℕ → x.H.E)
    (hX : FastTreeWalk c D (fun j (_ : Unit) => labTimedSector (t j) (U j)) 1
      (fun j _ => S.wave 3 (x.F.free (t j) (X j))))
    (hY : FastTreeWalk c D (fun j (_ : Unit) =>
      labTimedSector (s j) (cartesian c (softPacket (a j) (v j)))) 1
      (fun j _ => S.wave 4 (x.F.free (s j) (Y j))))
    (hterm : ∀ (J : SoftMarkArrow) (ρ : Equiv.Perm (Fin 3)) (η : Equiv.Perm (Fin 4)),
      ∃ χ : Shell 1 × Shell 2 → ℝ,
        (∀ k : Shell 1, ∀ q, ‖c.hbar • k 0‖ ∈ Icc r R → q ∈ softMarkPairCut c Q → χ (k,q) = 1) ∧
        ∀ i l h (A : SoftMarkArrow) (π : Equiv.Perm (Fin 3)) (m : Spins 2)
          (σ : Equiv.Perm (Fin 2)), SoftMarkJoined c D B a s d J ρ η χ i l h
            (softMarkPerm π (softMarkSplit c D A t (softMarkStart U m σ)))) :
    Tendsto (fun j => softMarkRaised x B (d j) 1 (X j) (Y j) / (a j : ℂ)^3) atTop (𝓝 0) := by
  obtain ⟨V,hV,hspan⟩ := softMark_single_input hF hu X hX
  choose W hW he hrow using fun j => softMark_column_one hB hb (d j) (X j) (V j) (hV j)
  refine softMark_column_test hF (fun j => cartesian c (softPacket (a j) (v j)))
    (fun j => (ordered_softPacket c (ha j) _ (ho j)).1) X Y d hY W hW (fun j => he j (Y j)) ?_
  intro m w hw hm
  obtain ⟨J,ρ,l,η,rfl⟩ := softMark_single_join hw
  obtain ⟨χ,hχ,hterm'⟩ := hterm J ρ η
  exact joined_test (s := s) (d := d) (B := B) ha hQ hv ho hn V W l (fun j => hrow j l)
    J ρ η χ hχ (fun i h => SoftMarkJoined.span (hterm' i l h) (hspan _)) m hm

end QG.Scalar.Scattering
