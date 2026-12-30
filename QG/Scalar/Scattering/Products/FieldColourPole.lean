import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
import QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
import QG.Scalar.Scattering.Transport.FieldCutProduct
import QG.Scalar.Scattering.Products.FieldHigh
import QG.Scalar.Scattering.Products.MarkTransport
import QG.Scalar.Scattering.Products.PoleLowTransport

/-! The marked cut retains its measured single on the inner regular factor. -/

noncomputable section
open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.RadialGroup

open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x} {w : Field x}
  {S : Sectors x.H} {T : Op x.H} {A : CollisionData} {full : Bool}

private theorem residue_vacuum_cut (z : Residues p f w) (B : WhiteBasis)
    (hx : x.θ.boundary = (lateShear c).boundary S B)
    (hJ : x.J S.vac = S.vac) (j : MarkKind) {g : Amp} (hg : Amplitude g) :
    z.vacuum j g = x.J (cutMark (lateShear c) S B j g) := by
  have hAnnular (a : Amp) (ha : Annular a) :
      z.vacuum j a = x.J (cutMark (lateShear c) S B j a) := by
    have hMark := cutMark_graph (lateShear c) S B hx hJ w j ha.1
    have hCut := (z.operator j a ha.1 _ _).mpr ((graph_markOperator w j a _ _).mp hMark)
    obtain ⟨_, h₁⟩ := z.derivative j a ha
    obtain ⟨_, h₂⟩ := hCut
    exact h₁.symm.trans h₂
  let δ (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  choose a ha hNear using fun n => Fields.annular_approx_amp hg (hδ n)
  have hLim : L2Limit atTop a g := by
    refine ⟨hg, Eventually.of_forall fun n => (ha n).1, ?_⟩
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← ampLp_norm (amplitude_sub (ha n).1 hg), ampLp_sub (ha n).1 hg, norm_sub_rev,
      ← ampLp_sub hg (ha n).1, ampLp_norm (amplitude_sub hg (ha n).1)]
    exact (hNear n).le
  have hF : x.F = S.fock c.hbar := congrArg BoundaryData.fock hx
  exact tendsto_nhds_unique (z.extend j a g hLim)
    ((cutMark_extend p S B hF j a g hLim).congr fun n => (hAnnular (a n) (ha n)).symm)

private theorem orderedCount_unitary_of_fixed_low (hF : x.F = S.fock c.hbar)
    {U : Unitary x.H x.H} (hU : ∀ v, finiteCount x 1 v → U v = v)
    {k : ℕ} (hk : k ≤ 1) (v : x.H.E) :
    orderedCount S k (U v) = orderedCount S k v := by
  apply ext_inner_left ℂ
  intro u
  have hProj : orderedCount S k u ∈ orderedLow S 1 := by
    apply orderedLow_of_count S hk
    rw [orderedCount_count, ite_eq_left rfl]
  have he := hU _ ((field_count_iff S hF).mp hProj)
  simp only [← ContinuousLinearMap.adjoint_inner_left (orderedCount S k), orderedCount_adjoint]
  calc
    _ = ⟪U (orderedCount S k u), U v⟫_ℂ := by rw [he]
    _ = _ := U.inner_map_map _ _

/-- On a marked input, the inner regular factor has zero vacuum projection
and the exact residue-normalized one-particle column. -/
theorem fieldColour_counts (z : Residues p f w) (hT : OrderedVertex S (lateShear c) T)
    (B : WhiteBasis) (hx : x.θ.boundary = (lateShear c).boundary S B)
    (ha : Assigned x f) (hs : Canonical.NewSupports f)
    (hpl : ∀ v, finiteCount x 2 v → f.placement v = v)
    (hgen : GeneratorLaw p A full) (hR : RadialEnds f) {Z Q : Unitary x.H x.H}
    (hZ : f.regular = Z.trans Q) (hQ : ∀ v, finiteCount x 1 v → Q v = v)
    {n : ℕ} (j : Fin n → MarkKind) {g : Fin n → Amp} (hg : ∀ i, Amplitude (g i)) (i : Fin n) :
    orderedCount S 0 (Z (fieldInput z S B j g i)) = 0 ∧
    orderedCount S 1 (Z (fieldInput z S B j g i)) = p.single (g i) := by
  let u := fieldInput z S B j g i
  have hF : x.F = S.fock c.hbar := congrArg BoundaryData.fock hx
  have ho : x.o = S.vac := by
    change x.C.D.S.vacuum = _
    rw [x.Q.vacuum, hx]
    rfl
  have hJ : x.J S.vac = S.vac := by
    rw [← ho]
    exact fieldMap_preserves_vacuum ha
  have hInput := fieldInput_counts z hT B hF j hg i
  have hSpectral := spectralProduct_low ha hs hpl u ((field_count_iff S hF).mp hInput.1)
  have hProj (k : ℕ) (hk : k ≤ 1) :
      orderedCount S k (x.energyMap (x.J u)) = orderedCount S k (Z u) := by
    rw [hSpectral, hZ, LinearIsometryEquiv.trans_apply,
      orderedCount_unitary_of_fixed_low hF (fun _ hv => radial_low hgen hR hv) hk,
      orderedCount_unitary_of_fixed_low hF hQ hk]
  constructor
  · have hVac : x.energyMap (x.J S.vac) = S.vac := by
      calc
        _ = x.energyMap x.o := congrArg x.energyMap (hJ.trans ho.symm)
        _ = x.F.o := field_spectral_vacuum ha
        _ = _ := congrArg (fun F => F.o) hF
    rw [← hProj 0 (by decide), field_vacuum_zero]
    calc
      _ = ⟪x.energyMap (x.J S.vac), x.energyMap (x.J u)⟫_ℂ := by rw [hVac]
      _ = ⟪S.vac, u⟫_ℂ := by rw [x.energyMap.inner_map_map, x.J.inner_map_map]
      _ = 0 := (field_vacuum_zero S).mp hInput.2.1
  · have hPole := field_single_pole z (j i) (hg i)
    rw [residue_vacuum_cut z B hx hJ (j i) (z.positive (j i) _ (hg i)).2.1] at hPole
    change x.F.number.P {1} (x.energyMap (x.J u)) = p.single (g i) at hPole
    rw [← hProj 1 (by decide)]
    rw [hF] at hPole
    simpa only [orderedCount, Nat.cast_one, Sectors.fock] using hPole

/-- Projecting a count truncation gives the original count component
inside the cutoff and zero outside it. -/
theorem orderedCount_sum_range {H : Hilbert} (S : Sectors H) (r k : ℕ) (v : H.E) :
    orderedCount S k (∑ j ∈ Finset.range (r+1), orderedCount S j v) =
      if k ≤ r then orderedCount S k v else 0 := by
  rw [map_sum]
  simp only [orderedCount_count, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

/-- Count clipping keeps the two measured projections and gives a
bounded-count input for the grouped phase theorem. -/
theorem fieldColour_clip_counts (z : Residues p f w) (hT : OrderedVertex S (lateShear c) T)
    (B : WhiteBasis) (hx : x.θ.boundary = (lateShear c).boundary S B)
    (ha : Assigned x f) (hs : Canonical.NewSupports f)
    (hpl : ∀ v, finiteCount x 2 v → f.placement v = v)
    (hgen : GeneratorLaw p A full) (hR : RadialEnds f) {Z Q : Unitary x.H x.H}
    (hZ : f.regular = Z.trans Q) (hQ : ∀ v, finiteCount x 1 v → Q v = v)
    {n : ℕ} (j : Fin n → MarkKind) {g : Fin n → Amp} (hg : ∀ i, Amplitude (g i))
    (i : Fin n) {r : ℕ} (hr : 1 ≤ r) :
    let v := ∑ k ∈ Finset.range (r+1), orderedCount S k (Z (fieldInput z S B j g i))
    v ∈ orderedLow S r ∧ orderedCount S 0 v = 0 ∧ orderedCount S 1 v = p.single (g i) := by
  have hCounts := fieldColour_counts z hT B hx ha hs hpl hgen hR hZ hQ j hg i
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [orderedCount_sum_range, ite_eq_right (not_le_of_gt hk)]
  · rw [orderedCount_sum_range, ite_eq_left (Nat.zero_le r), hCounts.1]
  · rw [orderedCount_sum_range, ite_eq_left hr, hCounts.2]

end QG.Scalar.Scattering
