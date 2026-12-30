import QG.Scalar.Scattering.DatedPackets.DatedFlightHard
import QG.Scalar.Scattering.Collision.Generators.FastTrialWindow

/-! One common error and one physical date for every choice of marks.
The empty mark uses the free packet itself. -/

noncomputable section

open Filter MeasureTheory Set Finset
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {M : Ends z}
    {n : ℕ} {j : Fin n → MarkKind}
variable {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H} {σ : Shear c} {A : CollisionData}

open RadialRegistration
open private fastTrial_total_upper from QG.Scalar.Scattering.Collision.Generators.FastTrialWindow

namespace DatedFlightColumns

def atEnd (D : ∀ j : Fin n → MarkKind, DatedFlightColumns z S T j)
    (Γ : Fin 2 → Spectrum x.H) (d : ℕ) (i : EndKind n) (t : ℝ) (u : Sector n) : x.H.E :=
  match i with
  | none => p.inject n u
  | some r => (D r).comoving Γ d t u

/-- The six applied floors are taken at count n+d, with the last
one on the outer part of the regular factor. -/
theorem all_marks (D : ∀ j : Fin n → MarkKind, DatedFlightColumns z S T j)
    (hm : OrderedColumns S T M) (hT : OrderedVertex S σ T)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (h : DatedRotation x S Z Γ)
    (R : RadialProduct.Data p A f) (ha : Assigned x f)
    {W : RadialDelay.Windows} {start : ℝ} (hcal : Calibrated p A f W start)
    {Q : Unitary x.H x.H} (hreg : f.regular = Z.trans Q)
    {d : ℕ} (hd : n ≤ d) {E : ℝ} (hE : 0 < E)
    (hfix : ∀ U ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x E v → finiteCount x (n+d) v → U v = v)
    {P : Set (Shell n)} {F : Set (Sector n)}
    (hP : IsCompact P) (hF' : SmoothPackets c F P) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hp : ∀ p ∈ P, ∀ i, ‖p i‖ ∈ Icc (c.hbar * δ) (c.hbar * r))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ t, ∀ u ∈ F, ∀ i : EndKind n,
      ‖datedEnergyColumn M i t (rescalePacket a u) -
        datedLower R.low t (atEnd D Γ d i t (rescalePacket a u))‖ < ε * a^d := by
  have hB := R.low.shifts.small.1
  let E' := min E (c.mass * R.M.B / 2)
  have hpos : 0 < E' := lt_min hE (half_pos hB)
  have hedge : E' < c.mass * R.M.B := (min_le_right _ _).trans_lt (half_lt_self hB)
  let _ : Fintype MarkKind :=
    Fintype.ofList [.real,.imaginary,.both] (by intro i; cases i <;> simp)
  have hall := eventually_all.mpr fun i =>
    (D i).hard hm hT B hF h R ha hreg hd hpos hedge
      (fun U hU v hv => hfix U hU v (boundedEnergy_mono (min_le_left _ _) hv)) hP hF' hδ hr hp hε
  obtain ⟨b,hb⟩ := fastTrial_total_upper hP
  have hsmall : Tendsto (fun a : ℝ => a * b) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [zero_mul] using h₀.mul_const b
  filter_upwards [hall, eventually_mem_nhdsWithin, hsmall.eventually (ge_mem_nhds one_pos),
    hsmall.eventually (gt_mem_nhds hB)] with a happ ha' h₁ h₂ t u hu i
  change 0 < a at ha'
  cases i with
  | some j => exact happ j t u hu
  | none =>
    have he := inject_boundedEnergy p (supported_rescale (hF'.1 u hu).1 ha')
      (ordered_rescale c a ha' u (hF'.1 u hu).2.1) (a*b) (by
        rintro _ ⟨k,hk,rfl⟩
        rw [total_smul a ha'.le]
        exact mul_le_mul_of_nonneg_left (hb k hk) ha'.le)
    rw [datedFlight_free M R hcal ha.1 t _ h₁ h₂ he]
    change ‖datedLower R.low t (p.inject n (rescalePacket a u)) -
      datedLower R.low t (p.inject n (rescalePacket a u))‖ < _
    rw [sub_self, norm_zero]
    positivity

end DatedFlightColumns
end QG.Scalar.Scattering
