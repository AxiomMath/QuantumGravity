import QG.Scalar.Scattering.Trees.Expansion.FastTreeDecay
import QG.Scalar.Scattering.Trees.Expansion.FastTreeTranspose
import QG.Scalar.Scattering.Trees.Expansion.DatedBareThree

/-! Read the degree-three decay of the ordered words in the physical pairing. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private sectorInner_swap from QG.Scalar.Scattering.DatedPackets.FieldOpeningTest

/-- A walk of degree `d` can increase occupation by at most `d`. -/
theorem FastTreeWalk.ae_zero_above {ι : Type} {c : Constants} {D : RareGapCut} {n m d : ℕ}
    {u : ℕ → ι → Sector n} {v : ℕ → ι → Sector m} (h : FastTreeWalk c D u d v)
    (hm : n+d < m) : ∀ j a, v j a =ᵐ[volume] 0 := by
  induction h with
  | start => omega
  | zero => exact fun _ _ => EventuallyEq.rfl
  | add _ _ ih ih' =>
    intro j a
    filter_upwards [ih hm j a, ih' hm j a] with k hk hk'
    simp only [Pi.add_apply, hk, hk', Pi.zero_apply, add_zero]
  | spin _ b ih =>
    intro j a
    filter_upwards [ih hm j a] with k hk
    funext i
    simp only [fastTreeSpin, hk, Pi.zero_apply, mul_zero]
  | perm _ σ ih =>
    intro j a
    filter_upwards [(shell_perm_preserving σ).quasiMeasurePreserving.ae (ih hm j a)] with k hk
    funext i
    simp only [fastTreePerm, hk, Pi.zero_apply]
  | @split m d v _ V ih =>
    intro j a
    filter_upwards [(fastTreeIncident_quasi m).ae (ih (by omega) j a)] with k hk
    funext i
    simp only [fastTreeSplit, hk, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  | @join m d v _ V ih =>
    intro j a
    have hchart := (fastTreeChart_preserving m).symm (fastTreeChart m)
    have hp : ∀ᵐ q : Shell (m+1) × Space3 ∂((volume : Measure (Shell (m+1))).prod volume),
        v j a (fastTreeDaughters q.1 q.2) = 0 := by
      rw [← Measure.volume_eq_prod]
      simpa only [fastTreeChart_symm, Pi.zero_apply] using hchart.quasiMeasurePreserving.ae (ih (by omega) j a)
    have hrow := Measure.ae_ae_of_ae_prod hp
    filter_upwards [hrow] with k hk
    funext i
    have hz (x y : Component) :
        (∫ p : Space3, conj (V.kernel c (lateShear c).cut D j x y (i 0) (p,k 0 - p)) *
          v j a (fastTreeDaughters k p) (Fin.cons x (Fin.cons y (Fin.tail i)))) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hk] with p hp
      simp only [hp, Pi.zero_apply, mul_zero]
    simp only [fastTreeJoin, hz, Finset.sum_const_zero, Pi.zero_apply]
  | congr _ he ih => exact fun j a => (he j a).symm.trans (ih hm j a)

private theorem fastTreeReadout_recover
    {c : Constants} {x : Realized c} {S : Sectors x.H} (hF : x.F = S.fock c.hbar)
    (t : ℝ) (m : ℕ) (v : x.H.E) :
    S.wave m v =ᵐ[volume] labTimedSector (-t) (S.wave m (x.F.free t v)) := by
  have hw := fastTreeClock_wave hF (-t) m (x.F.free (-(-t)) v)
  rw [delay_free_cancel] at hw
  simpa only [neg_neg] using hw

private theorem fastTreeReadout_timed_zero {m : ℕ} (t : ℝ) {u : Sector m}
    (h : u =ᵐ[volume] 0) : labTimedSector t u =ᵐ[volume] 0 := by
  filter_upwards [h] with k hk
  funext i
  simp only [labTimedSector, hk, Pi.zero_apply, mul_zero]

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {D : RareGapCut}
    {a r s : ℕ → ℝ} {U : ℕ → Sector 2} {V : ℕ → Sector 3}

/-- Read a fixed total degree on two physical columns by transferring the
outgoing word past the intermediate free evolution. -/
theorem FastTreeWalk.pair_readout {d e n N : ℕ} {target : ℕ → Sector N}
    (h : ∀ {m : ℕ} {v : ℕ → Unit → Sector m} {w : ℕ → Unit → Sector N},
      FastTreeWalk c D (fun j _ => labTimedSector (r j) (U j)) d v →
      FastTreeWalk c D (fun j b => labTimedSector (s j-r j) (v j b)) e w →
      Tendsto (fun j => sectorInner (labTimedSector (s j) (target j)) (w j ()) /
        (a j : ℂ)^n) atTop (𝓝 0))
    (hF : x.F = S.fock c.hbar) (hu : ∀ j, FastTreeL2 (U j)) (hv : ∀ j, FastTreeL2 (target j))
    (X Y : ℕ → x.H.E)
    (hx : ∀ m, FastTreeWalk c D (fun j (_ : Unit) => labTimedSector (r j) (U j)) d
      (fun j _ => S.wave m (x.F.free (r j) (X j))))
    (hy : ∀ m, FastTreeWalk c D (fun j (_ : Unit) => labTimedSector (s j) (target j)) e
      (fun j _ => S.wave m (x.F.free (s j) (Y j)))) :
    Tendsto (fun j => ⟪Y j,X j⟫_ℂ / (a j : ℂ)^n) atTop (𝓝 0) := by
  have hsector (m : ℕ) : Tendsto (fun j =>
      sectorInner (S.wave m (Y j)) (S.wave m (X j)) / (a j : ℂ)^n) atTop (𝓝 0) := by
    let A := fun j (_ : Unit) => S.wave m (x.F.free (r j) (X j))
    let B := fun j (_ : Unit) => S.wave m (x.F.free (s j) (Y j))
    let W := fun j b => labTimedSector (s j-r j) (A j b)
    have hA : FastTreeWalk c D (fun j (_ : Unit) => labTimedSector (r j) (U j)) d A := hx m
    have hB : FastTreeWalk c D (fun j (_ : Unit) => labTimedSector (s j) (target j)) e B := hy m
    have hAl2 := hA.l2 (fun j _ => fastTreeClock_l2 (r j) (hu j))
    have hWl2 (j b) : FastTreeL2 (W j b) := fastTreeClock_l2 (s j-r j) (hAl2 j b)
    obtain ⟨w, hw, he⟩ := hB.transpose (fun j _ => fastTreeClock_l2 (s j) (hv j)) hWl2
      (FastTreeWalk.start (c := c) (D := D) (u := W))
    simp only [Nat.zero_add] at hw
    refine (h hA hw).congr fun j => ?_
    congr 1
    calc
      sectorInner (labTimedSector (s j) (target j)) (w j ()) = sectorInner (B j ()) (W j ()) := by
        simpa only [sectorInner_swap] using (congrArg (starRingEnd ℂ) (he j () ())).symm
      _ = sectorInner (labTimedSector (-s j) (B j ())) (labTimedSector (-r j) (A j ())) :=
        (fastTreeClock_dual (r j) (s j) (A j ()) (B j ())).symm
      _ = sectorInner (S.wave m (Y j)) (S.wave m (X j)) :=
        sectorInner_congr (fastTreeReadout_recover hF (s j) m (Y j)).symm
          (fastTreeReadout_recover hF (r j) m (X j)).symm
  have hsum := tendsto_finsetSum (Finset.range (2+d+1)) fun m _ => hsector m
  simp only [Finset.sum_const_zero] at hsum
  refine hsum.congr fun j => ?_
  rw [← Finset.sum_div, ← (S.inner (Y j) (X j)).tsum_eq, tsum_eq_sum (s := Finset.range (2+d+1))]
  intro m hm
  have hm' : 2+d < m := by
    simp only [Finset.mem_range, not_lt] at hm
    omega
  have hzero := fastTreeReadout_timed_zero (-r j) ((hx m).ae_zero_above hm' j ())
  rw [sectorInner_congr EventuallyEq.rfl
    ((fastTreeReadout_recover hF (r j) m (X j)).trans hzero)]
  simp [sectorInner]

/-- Degree-three ordered Cartesian decay implies decay of the physical cubic coefficient. -/
theorem FastTreeDecay.third (h : FastTreeDecay c D a r s U V)
    (hF : x.F = S.fock c.hbar) (hu : ∀ j, FastTreeL2 (U j)) (hv : ∀ j, FastTreeL2 (V j))
    (X Y : ℕ → ℕ → x.H.E)
    (hx : ∀ k m, FastTreeWalk c D (fun j (_ : Unit) => labTimedSector (r j) (U j)) k
      (fun j _ => S.wave m (x.F.free (r j) (X j k))))
    (hy : ∀ k m, FastTreeWalk c D (fun j (_ : Unit) => labTimedSector (s j) (V j)) k
      (fun j _ => S.wave m (x.F.free (s j) (Y j k)))) :
    Tendsto (fun j => datedThird (X j) (Y j) / (a j : ℂ)^3) atTop (𝓝 0) := by
  have hpair (d e : ℕ) (hde : d+e = 3) :=
    FastTreeWalk.pair_readout (d := d) (e := e) (n := 3) (a := a) (r := r) (s := s)
      (D := D) (fun h₁ h₂ => h hde h₁ h₂) hF hu hv
      (fun j => X j d) (fun j => Y j e) (hx d) (hy e)
  have hsum := (((hpair 3 0 rfl).add (hpair 2 1 rfl)).add (hpair 1 2 rfl)).add (hpair 0 3 rfl)
  simpa only [add_zero, ← add_div, datedThird] using hsum

end QG.Scalar.Scattering
