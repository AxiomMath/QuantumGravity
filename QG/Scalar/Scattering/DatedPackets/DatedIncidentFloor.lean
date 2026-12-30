import QG.Scalar.Scattering.DatedPackets.DatedOpeningFloor
import QG.Scalar.Scattering.DatedPackets.DatedFlightSupport
import QG.Scalar.Scattering.DatedPackets.DatedResidueMaps
import QG.Scalar.Scattering.Transport.FieldCutPair

/-! A common hard incident floor for both slot choices and all coefficients
of the marked shear polynomial. The threshold is independent of the date. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {A : Shear c}
    {n : ℕ} {j : Fin n → MarkKind}

open private amplitude_bounded_smul from QG.Scalar.Scattering.Products.PoleSingleTest
open private single_zero from QG.Scalar.Scattering.Products.SingleOperator

private theorem floor_residue (z : Residues p f w) (l : MarkKind)
    {r R : ℝ} {g : Amp} (hg : Amplitude g) (hb : inBand r R g) :
    inBand r R (z.z l g) := by
  let s := {k : Space3 | ‖k‖ ∈ Icc r R}
  have hχ : IsBoundedBorel (ind s) := indBB (measurableSet_Icc.preimage measurable_norm)
  have hmask : (fun k => ind s k • g k) =ᵐ[volume] g := by
    filter_upwards [hb] with k hk
    by_cases hs : k ∈ s
    · simp [ind, hs]
    · simp [ind, hs, hk hs]
  have he := (residue_congr z l (amplitude_bounded_smul hχ hg) hg hmask).symm.trans
    (z.multiplier l g hg _ hχ)
  filter_upwards [he] with k hk hout
  have hs : k ∉ s := hout
  simpa only [ind, indicator_of_notMem hs, zero_smul] using hk

theorem datedResidue_band (z : Residues p f w) (l : MarkKind)
    (L : ℝ) {r R : ℝ} {g : Amp} (hg : Amplitude g) (hb : inBand r R g) (P : Prop) [Decidable P] :
    let v := (if P then datedResidueError z L l else z.z l) g
    Amplitude v ∧ inBand r R v := by
  dsimp only
  split
  · let d : Amp := fun k => if ‖k‖ ≤ 1/L then g k else 0
    have hd : Amplitude d := (datedFlight_single_mask p (1/L) hg).1
    have hv : inBand r R d := by
      filter_upwards [hb] with k hk h
      simp only [d,hk h,ite_self]
    refine ⟨amplitude_sub hd (z.positive _ _ hd).1,?_⟩
    filter_upwards [hv,floor_residue z l hd hv] with k hk he hn
    exact (congrArg₂ (· - ·) (hk hn) (he hn)).trans (sub_self _)
  · exact ⟨(z.positive _ _ hg).1, floor_residue z l hg hb⟩

private theorem floor_single (p : Packets x) {s r R : ℝ} (hr : s < r)
    {g : Amp} (hg : Amplitude g) (hb : inBand r R g) :
    x.F.energy.P (Iic (c.hbar * s)) (p.single g) = 0 := by
  obtain ⟨hd,_,he⟩ := datedFlight_single_mask p s hg
  refine he.trans (((single_eq_iff p hd zero_amplitude).mpr ?_).trans (single_zero p))
  filter_upwards [hb] with k hk
  split
  · rename_i hs
    exact hk (fun h => (hs.trans_lt hr).not_ge h.1)
  · rfl

theorem datedFlightProduct_floor (z : Residues p f w) (hT : OrderedVertex S A T)
    (hF : x.F = S.fock c.hbar) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {r R : ℝ}, L^(-1+ε) < r →
    ∀ (j : Fin n → MarkKind) t (g : Fin n → Amp),
    (∀ i, Amplitude (g i)) → (∀ i, inBand r R (g i)) → ∀ k,
      datedLegFloor S (1/L) (datedFlightProduct z S T j t g k) =
        datedFlightProduct z S T j t g k := by
  filter_upwards [datedOpening_floor p hT hF hε,eventually_ge_atTop (1:ℝ)]
    with L hop hL r R hr j t g hg hb k
  let P := datedLegFloor S (1/L)
  let q := fun i => freeFlight t (z.undo (j i) (g i))
  let y := fun i => markComplex (j i) (orderedShift S) (q i)
  have hq (i) : Amplitude (q i) := incident_valid z _ _ (hg i)
  have hband (i) : inBand r R (q i) := incident_inBand z _ _ (hg i) (hb i)
  have hgap : 1/L < r := by
    apply lt_of_le_of_lt _ hr
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (le_add_of_nonneg_right hε.le)
  obtain ⟨hp,hid,hvac,hsp,hpc⟩ := datedLegFloor_projection p S hF (1/L)
  have hin (i) : P (p.single (q i)) = p.single (q i) := by
    have h := hpc (p.single (q i))
    rw [orderedCount_one_single p hF (hq i),floor_single p hgap (hq i) (hband i),sub_zero] at h
    exact h
  have hmark (i) : x.F.energy.P (Iic (c.hbar * L ^ (-1+ε))) (y i) = 0 := by
    obtain ⟨hv,he⟩ := datedFlight_mark p S hF (j i) (hq i)
    rw [show y i = _ from he]
    apply floor_single p hr hv (R := R)
    filter_upwards [hband i] with k hk hout
    funext s
    simp only [hk hout, Pi.zero_apply, mul_zero]
  have h := datedFlightWeight_fixed S T P (2*n+6) (fun i => p.single (q i)) y
    hp hid hvac hsp hin (fun i => (hop _ (hmark i)).1) (fun i => (hop _ (hmark i)).2)
    Finset.univ k
  simp only [datedFlightProduct,RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul]
  exact congrArg (fun v => ((↑(Real.sqrt (n.factorial : ℝ))⁻¹ : ℂ) • v)) h

end QG.Scalar.Scattering
