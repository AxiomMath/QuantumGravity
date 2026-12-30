import QG.Scalar.Scattering.DatedPackets.DatedTestExpansion
import QG.Scalar.Scattering.Trees.Expansion.DatedPathFive
import QG.Scalar.Scattering.SoftLimits.Packets.SoftPacketBounds

/-! The marked finite-date corrections in the two experiments of
SoftColumns. Only the incident family has a smoothness requirement. -/

noncomputable section
open Filter MeasureTheory Finset
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical RadialRegistration

theorem DatedExpansion.correction_two {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (u v : ℕ → E) :
    correction 2 u v =
      (⟪v 0,u 1⟫_ℂ + ⟪v 1,u 0⟫_ℂ) +
      (⟪v 0,u 2⟫_ℂ + ⟪v 1,u 1⟫_ℂ + ⟪v 2,u 0⟫_ℂ) := by
  norm_num [correction, sum_range_succ]
  abel

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {M : Ends z}
    {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H} {σ : Shear c} {A : CollisionData}
    {W : RadialDelay.Windows} {start : ℝ} {Q : Unitary x.H x.H} {E : ℝ}
    {U V : Set (Shell 2)} {F : Set (Sector 2)} {r R : ℝ}

private theorem softDated_tests (hUV : Hard U V) (hF : SmoothPackets c F U) (hr : 0 < r) (R : ℝ) :
    ∃ ρ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ a ∈ Set.Ioc (0 : ℝ) 1,
      (∀ u ∈ F, DatedTest c (a * ρ) C (rescalePacket a u)) ∧
      (∀ y, supported V y → normSector (cartesian c y) ≤ 1 →
        DatedTest c (a * ρ) 2 (rescalePacket a y)) ∧
      (∀ v, supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Set.Icc r R} v →
        normSector (cartesian c v) ≤ 1 → DatedTest c (a * ρ) 2 (softPacket a v)) := by
  obtain ⟨δ,hδ,b,hb,hP,_⟩ := fastCubic_annulus c hUV
  obtain ⟨C,hC,hin⟩ := datedFlight_trial hUV.1 hF hδ hP
  obtain ⟨d,_,hout⟩ := softPacket_bounds (c := c) (R := R) hUV hr
  refine ⟨max b d,hb.trans_le (le_max_left _ _),C,hC,?_⟩
  intro a ha
  have lift {m : ℕ} {v : Sector m} (h : DatedTest c (a*d) 2 v) :
      DatedTest c (a * max b d) 2 v :=
    ⟨h.1,h.2.1,h.2.2.mono fun k hk hne i =>
      (hk hne i).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) ha.1.le)⟩
  refine ⟨?_,fun y hy h => lift ((hout a ha).1 y hy h),fun v hv h => lift ((hout a ha).2 v hv h)⟩
  intro u hu
  obtain ⟨ho,hC',hlegs⟩ := hin a ha.1 u hu
  exact ⟨ho,hC',ae_of_all _ fun k hk i =>
    (hlegs k hk i).2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.1.le)⟩

namespace DatedFlightColumns

/-- The positive-weight part, including the transition's division by i
and both physical lower factors. -/
def softCorrection {m : ℕ} (D : ∀ i : Fin 2 → MarkKind, DatedFlightColumns z S T i)
    (B : ∀ j : Fin m → MarkKind, DatedFlightColumns z S T j) (Γ : Fin 2 → Spectrum x.H)
    (P : RadialProduct.Data p A f) (M : Ends z) {L b : ℝ}
    (Y : DatedResidueFamily z 2 L b) (Y' : DatedResidueFamily z m L b)
    (t : Dates) (u : Sector 2) (v : Sector m) (i : EndKind 2) (j : EndKind m) : ℂ :=
  DatedExpansion.correction m (endCoefficient D Γ P M Y i t.incoming u)
    (endCoefficient B Γ P M Y' j t.outgoing v) / Complex.I

private theorem softCorrection_error {m : ℕ}
    (i : EndKind 2) (j : EndKind m) (u : Sector 2) (v : Sector m) (t : Dates)
    (b : ℂ) :
    ‖transition M i j u v (some t) - transition M none none u v (some t) - b / Complex.I‖ =
      ‖tested M i j u v (some t) - tested M none none u v (some t) - b‖ := by
  rw [transition, transition, ← sub_div, sub_sub_sub_cancel_right, ← sub_div,
    norm_div, Complex.norm_I, div_one]

set_option maxHeartbeats 1400000 in
/-- At a single frequency ceiling, simultaneously on both whole Cartesian
unit balls. The five and nine terms have separate residue exponents and
arbitrary representatives. The order of all dates and marks is uniform. -/
theorem soft_marked (D : ∀ i : Fin 2 → MarkKind, DatedFlightColumns z S T i)
    (B : ∀ j : Fin 3 → MarkKind, DatedFlightColumns z S T j)
    (hm : OrderedColumns S T M) (hT : OrderedVertex S σ T)
    (white : WhiteBasis) (hFock : x.F = S.fock c.hbar) (h : DatedRotation x S Z Γ)
    (P : RadialProduct.Data p A f) (ha : Assigned x f) (hcal : Calibrated p A f W start)
    (hreg : f.regular = Z.trans Q) (hE : 0 < E)
    (hfix : ∀ Y ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x E v → finiteCount x 6 v → Y v = v)
    (hUV : Hard U V) (hF : SmoothPackets c F U) (hr : 0 < r) (R : ℝ) :
    ∃ ρ > (0 : ℝ), ∃ η ∈ Set.Ioo (0:ℝ) 1, ∃ ξ ∈ Set.Ioo (0:ℝ) 1, ∀ ε > (0:ℝ),
    ∀ᶠ a in 𝓝[>] (0 : ℝ),
      let L := (a * ρ)⁻¹
      let b := L ^ (-1+η)
      let d := L ^ (-1+ξ)
      Nonempty (DatedResidueFamily z 2 L b) ∧ Nonempty (DatedResidueFamily z 2 L d) ∧
      Nonempty (DatedResidueFamily z 3 L d) ∧ ∀ t : Dates, ∀ u ∈ F,
      let x := rescalePacket a u
      (∀ (Y : DatedResidueFamily z 2 L b) y, supported V y → normSector (cartesian c y) ≤ 1 →
        ∀ i j, let v := rescalePacket a y
        ‖transition M i j x v (some t) - transition M none none x v (some t) -
          softCorrection D D Γ P M Y Y t x v i j‖ < ε * a^2) ∧
      (∀ (Y : DatedResidueFamily z 2 L d) (Y' : DatedResidueFamily z 3 L d) v,
        supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Set.Icc r R} v →
        normSector (cartesian c v) ≤ 1 → ∀ i j, let w := softPacket a v
        ‖transition M i j x w (some t) - transition M none none x w (some t) -
          softCorrection D B Γ P M Y Y' t x w i j‖ < ε * a^3) := by
  obtain ⟨ρ,hρ,C,hC,htrial⟩ := softDated_tests hUV hF hr R
  obtain ⟨η,hη,hpair⟩ := test_pair D D hm hT white hFock h P ha hcal hreg
    le_rfl le_rfl hE (fun Y hY v hv hN => hfix Y hY v hv (finiteCount_mono (by decide) hN))
  obtain ⟨ξ,hξ,htriple⟩ := test_pair D B hm hT white hFock h P ha hcal hreg
    (by decide : 2 ≤ 3) le_rfl hE hfix
  refine ⟨ρ,hρ,η,hη,ξ,hξ,?_⟩
  intro ε hε
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1),
    hpair hρ hC (by norm_num : (0:ℝ) ≤ 2) hε, htriple hρ hC (by norm_num : (0:ℝ) ≤ 2) hε]
    with a ha' h₂ h₃
  refine ⟨h₂.1,h₃.1,h₃.2.1,?_⟩
  intro t u hu x
  obtain ⟨hin,hy,hv⟩ := htrial a ha'
  constructor
  · intro Y y hs hn i j v
    rw [softCorrection, softCorrection_error]
    exact h₂.2.2 Y Y t x v (hin u hu) (hy y hs hn) i j
  · intro Y Y' v hs hn i j w
    rw [softCorrection, softCorrection_error]
    exact h₃.2.2 Y Y' t x w (hin u hu) (hv v hs hn) i j

end DatedFlightColumns

end QG.Scalar.Scattering
