import QG.Scalar.Scattering.Clustering.FastConversionCubic
import QG.Scalar.Scattering.Trees.Vertices.FastFiveLimit
import QG.Scalar.Scattering.DatedPackets.DatedFlightCut

/-! The two weight-three conversion tests against the actual dated
unmarked columns. Either of the two field marks may be on the
outgoing side. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Boson Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}
    {w : Field x} {z : Residues p f w}

/-- The split and joined corrections at their own physical dates. U
and V denote the comoving coefficients after division by one power of a.
The scalar packet is on the right of the inner product in either reading. -/
theorem Calibrated.conversion (h : Calibrated p A f W start)
    (ha : Assigned x f) (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (gain : LowerGainOrdinaryRows p A) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (M : Ends z)
    {P : Set (Shell 2)} {Q : Set (Shell 3)} {F : Set (Sector 2)} {G : Set (Sector 3)}
    (hard : Hard P Q) (hF' : SmoothPackets c F P) (hG : SmoothPackets c G Q)
    (hsc : ∀ u ∈ F, ScalarPair u) (hten : ∀ v ∈ G, TensorTriple v)
    {a : ℕ → ℝ} {t : ℕ → Dates} (ht : fastDates a t) (out : Bool)
    (u : ℕ → Sector 2) (v : ℕ → Sector 3) (hu : ∀ j, u j ∈ F) (hv : ∀ j, v j ∈ G)
    (U V : ℕ → x.H.E) {D : ℝ}
    (he : ∀ j, boundedEnergy x D (U j) ∧ boundedEnergy x D (V j))
    (hn : ∀ j, x.F.number.P {3} (U j) = U j ∧ x.F.number.P {2} (V j) = V j)
    (hU : ∀ j, fastTwoScalars x (U j) = U j)
    (hV : ∀ j, ∀ᵐ l ∂volume, ∀ i, x.F.wave 2 (V j) l i ≠ 0 → ∀ b, i b ≠ sc)
    (hw : ∀ r, Tendsto (fun j => ⟪r,U j⟫_ℂ) atTop (𝓝 0))
    (hz : Tendsto V atTop (𝓝 0)) :
    let r := fun j => if out then (t j).outgoing else (t j).incoming
    let s := fun j => if out then (t j).incoming else (t j).outgoing
    Tendsto (fun j => ⟪datedEnergyColumn M none (s j) (rescalePacket (a j) (v j)),
      datedLower R.low (r j) ((a j : ℂ) • x.F.scaling (a j)⁻¹ (U j))⟫_ℂ /
      (a j : ℂ)^3) atTop (𝓝 0) ∧
    Tendsto (fun j => ⟪datedLower R.low (s j) ((a j : ℂ) • x.F.scaling (a j)⁻¹ (V j)),
      datedEnergyColumn M none (r j) (rescalePacket (a j) (u j))⟫_ℂ /
      (a j : ℂ)^3) atTop (𝓝 0) := by
  intro r s
  obtain ⟨hi,ho⟩ := fastDates_both ht
  have hr : Tendsto (fun j => a j * r j) atTop (times out) := by
    cases out
    · exact hi
    · exact ho
  have hs : Tendsto (fun j => a j * s j) atTop (times (!out)) := by
    cases out
    · exact ho
    · exact hi
  obtain ⟨hsplit,hjoin⟩ := fastConversion_one_cubic S hF R.low hp h.core h.generator gain
    hard hF' hG hsc hten ht.1 out hr hs u v hu hv U V he hn hU hV hw hz
  obtain ⟨E,_,_,_,hbound⟩ := fastTrial_window p hard hF' hG
  have he₀ : Tendsto (fun j => a j * E) atTop (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp ht.1).1.mul_const E
  have hdates : ∀ᶠ j in atTop, 0 < a j ∧ a j * E ≤ 1 ∧ a j * E < c.mass * R.M.B :=
    (ht.1.eventually self_mem_nhdsWithin).and
      ((he₀.eventually (ge_mem_nhds one_pos)).and
        (he₀.eventually (gt_mem_nhds R.low.shifts.small.1)))
  constructor
  · refine hsplit.congr' ?_
    filter_upwards [hdates] with j hj
    have hV' := (hbound (a j) hj.1 _ (hu j) _ (hv j)).2.1
    rw [datedFlight_free M R h ha.1 (s j) _ hj.2.1 hj.2.2 hV']
    rfl
  · refine hjoin.congr' ?_
    filter_upwards [hdates] with j hj
    have hU' := (hbound (a j) hj.1 _ (hu j) _ (hv j)).1
    rw [datedFlight_free M R h ha.1 (r j) _ hj.2.1 hj.2.2 hU']
    rfl

end QG.Scalar.Scattering.RadialRegistration
