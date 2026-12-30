import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkLow
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkBands
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkLower
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkBudget

/-! The observed soft leg is present in all bare layers through weight
three. This includes a restored residue followed by one cubic. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields Recognition QG.Scalar.Integration.RegisteredSplitting

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}
    {N : ℕ} {windows : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}
    {W : RadialDelay.Windows} {j₀ : ℕ} {clock : Fin 2 → ℕ → Op x.H}
    {ρ : ℝ} {a price : ℕ → ℝ} {K : ℕ → Set (Shell 3)}

namespace DatedFlightColumns

theorem bare_mixed (D : ∀ j : Fin 3 → MarkKind, DatedFlightColumns z S T j) (i : EndKind 3)
    (hT : OrderedVertex S (lateShear c) T) (white : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (hs : Scheduled W j₀ windows) (hd : 25 ≤ windows.d) (hΓ : DatedRotation x S Z Γ)
    (hU : ∀ b, windows.DatedWindow C (ramp c) (profile c) S (clock b))
    (hl : ∀ b, windows.DatedLimit x S b (clock b) (Γ b))
    (hρ : 0 < ρ) (ha : Tendsto a atTop (𝓝[>] 0))
    (Y : ∀ l, DatedResidueFamily z 3 (a l*ρ)⁻¹ (price l))
    (t : ℕ → ℝ) (U : ℕ → Sector 3)
    (hK : ∀ l, IsCompact (K l))
    (hband : ∀ l, ∀ q : Shell 3, c.hbar • q ∈ K l →
      (∀ b, ‖q b‖ ∈ Icc ((a l)^7) (a l*ρ)) ∧ ‖q 2‖ ≤ (a l)^5)
    (hu : ∀ l, supported (K l) (U l))
    (hcart : ∀ l, supported {q | c.hbar • q ∈ K l} (cartesian c (U l)))
    (hn : ∀ l, normSector (cartesian c (U l)) ≤ 2) :
    ∃ H ≥ (0 : ℝ), ∀ᶠ l in atTop, ∀ k ≤ 3,
      DatedSoftLayer x S 3 k (a l) H (bareCoefficient D Γ (Y l) i (t l) (U l) k) := by
  classical
  have hlow (v : ℕ → Sector 3)
      (hv : ∀ l, supported {q | c.hbar • q ∈ K l} (cartesian c (v l))) :
      ∀ᶠ l in atTop, ∀ k ≤ 3,
        datedLegFloor S ((a l)^4) (cubicEnd D Γ (Y l) i (t l) (v l) k) = 0 := by
    refine cubicEnd_low D i hT white hF hs hd hΓ hU hl 3 hρ ha Y t v
      (fun l => (hv l).1) ?_ ?_
    · filter_upwards [ha.eventually self_mem_nhdsWithin] with l hl'
      refine ⟨_,pow_pos (show 0 < a l from hl') 7,?_⟩
      filter_upwards [(hv l).2] with q hq hne
      exact (hband l q (not_imp_comm.mp hq hne)).1
    · exact .of_forall fun l => (hv l).2.mono fun q hq hne =>
        ⟨2,(hband l q (not_imp_comm.mp hq hne)).2⟩
  choose I v hv he hz using fun l => restored_closed_end (Γ := Γ) D (Y l) i (t l)
    (hK l) (hu l) (hcart l).1
  have hrest := eventually_all.mpr fun J => hlow (fun l => v l J) (fun l => hv l J)
  obtain ⟨H,hH,hbudget⟩ := bare_test_budget D i hT white hF hΓ le_rfl hρ
    (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨H,hH,?_⟩
  filter_upwards [hlow U hcart,hrest,ha.eventually hbudget] with l hx hy hb k hk
  have ht : DatedTest c (a l*ρ) 2 (U l) := ⟨(hcart l).1,hn l,
    (hcart l).2.mono fun q hq hne j => ((hband l q (not_imp_comm.mp hq hne)).1 j).2⟩
  obtain ⟨h₁,h₂,h₃⟩ := hb (Y l) (t l) (U l) ht k hk
  refine ⟨h₁,h₂,h₃,?_⟩
  by_cases hk' : k ≤ 1
  · rw [← he l k hk']
    exact hx k hk
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k-2,by omega⟩
  have hm : m ≤ 1 := by omega
  rw [hz l m hm,map_add,map_sum,hx (m+2) hk,zero_add]
  refine Finset.sum_eq_zero fun J _ => ?_
  have hlow' : cubicEnd D Γ (Y l) i (t l) (v l J) m =
      bareCoefficient D Γ (Y l) i (t l) (v l J) m := by
    cases i with
    | none => rfl
    | some j => exact (D j).cubic_low Γ (Y l j) (t l) (v l J) hm
  rw [← hlow']
  exact hy J m (by omega)

/-- Removing the singleton correction leaves the same count and
energy bounds for the two outgoing cubics. -/
theorem cubicEnd_mixed_cut (D : ∀ j : Fin 3 → MarkKind, DatedFlightColumns z S T j) (i : EndKind 3)
    (hF : x.F = S.fock c.hbar) {P Q : Set (Shell 2)} (hard : Hard P Q)
    {r R : ℝ} (hr : 0 < r) (ha : Tendsto a atTop (𝓝[>] 0))
    (Y : ∀ l, DatedResidueFamily z 3 (a l*ρ)⁻¹ (price l))
    (s : ℕ → ℝ) (V : ℕ → Sector 3)
    (hv : ∀ l, supported (softMarkBand Q r R (a l)) (V l))
    (ho : ∀ l, Ordered (cartesian c (V l))) {H : ℝ}
    (hl : ∀ᶠ l in atTop, DatedSoftLayer x S 3 2 (a l) H
      (bareCoefficient D Γ (Y l) i (s l) (V l) 2)) :
    ∀ᶠ l in atTop, let v := cubicEnd D Γ (Y l) i (s l) (V l) 2
      boundedEnergy x (datedBudget (a l)^5) v ∧ finiteCount x 5 v := by
  obtain ⟨C,hC,hband⟩ := softMark_bands c hard hr R
  obtain ⟨_,_,hcompact⟩ := softMark_mixed_band (R := R) c hard hr
  filter_upwards [hl,ha.eventually (hband 1 zero_lt_one),ha.eventually hcompact,
    ha.eventually (datedBudget_dominates C zero_lt_one)] with l hL hB hK hE v
  obtain ⟨I,u,hu,_,he⟩ := restored_closed_end (Γ := Γ) D (Y l) i (s l) hK.1 (hv l) (ho l)
  let z' j := bareCoefficient D Γ (Y l) i (s l) (u j) 0
  have hZ (j) : boundedEnergy x (datedBudget (a l)^5) (z' j) ∧ finiteCount x 5 (z' j) := by
    dsimp only [z']
    rw [bare_zero D Γ (Y l) i (s l) hF (hu j).1]
    have hs := softMark_inject p (hu j) hB.2
    refine ⟨boundedEnergy_mono ((mul_comm _ _).trans_le hE.1) (softShiftRegion_energy
      (U := Q) (δ := 1) ?_), finiteCount_mono (by decide) (inject_finiteCount p (hu j).1)⟩
    exact fun n => (hs n).mono fun _ hk hn => softMarkRegion_subset _ (hk hn)
  have hEq : v = bareCoefficient D Γ (Y l) i (s l) (V l) 2 - ∑ j ∈ I, z' j :=
    eq_sub_of_add_eq (he 0 (by decide)).symm
  have hc : finiteCount x 5 (bareCoefficient D Γ (Y l) i (s l) (V l) 2) :=
    (field_count_iff S hF).mp hL.degree.low
  rw [hEq]
  constructor
  · unfold boundedEnergy
    rw [map_sub,map_sum,hL.energy,Finset.sum_congr rfl (fun j _ => (hZ j).1)]
  · unfold finiteCount at hc ⊢
    rw [map_sub,map_sum,hc,Finset.sum_congr rfl (fun j _ => (hZ j).2)]

end DatedFlightColumns
end QG.Scalar.Scattering
