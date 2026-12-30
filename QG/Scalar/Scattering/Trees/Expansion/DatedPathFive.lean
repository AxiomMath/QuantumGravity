import QG.Scalar.Scattering.Trees.Expansion.DatedPathPair
import QG.Scalar.Scattering.Collision.Occupation.MarkedDatedFive

/-! The hard marked reading reduces to nine inner products of explicit
coefficients at the two physical dates. The degrees are counted jointly.
Each packet sequence stays in its own smooth family. -/

noncomputable section

open Filter MeasureTheory Finset
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {M : Ends z}
    {n : ℕ} {j : Fin n → MarkKind}
variable {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H} {σ : Shear c} {A : CollisionData}

variable {L r : ℝ}

open RadialRegistration

open DatedFlightColumns

/-- The finite positive-weight part. No subtraction of approximate
zeroth-order columns occurs in these tests. -/
theorem DatedExpansion.correction_three {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (u v : ℕ → E) :
    correction 3 u v =
      (⟪v 0,u 1⟫_ℂ + ⟪v 1,u 0⟫_ℂ) +
      (⟪v 0,u 2⟫_ℂ + ⟪v 1,u 1⟫_ℂ + ⟪v 2,u 0⟫_ℂ) +
      (⟪v 0,u 3⟫_ℂ + ⟪v 1,u 2⟫_ℂ + ⟪v 2,u 1⟫_ℂ + ⟪v 3,u 0⟫_ℂ) := by
  norm_num [correction, sum_range_succ]
  abel

/-- A sequential test with fixed marks. The small-parameter threshold
in the resulting physical assertion is uniform in both marks and packets. -/
def DatedFiveLimit (D : ∀ i : Fin 2 → MarkKind, DatedFlightColumns z S T i)
    (B : ∀ j : Fin 3 → MarkKind, DatedFlightColumns z S T j) (Γ : Fin 2 → Spectrum x.H)
    (R : RadialProduct.Data p A f) (M : Ends z) : Prop :=
  ∀ P : Set (Shell 2), ∀ V : Set (Shell 3), Hard P V →
  ∀ F G, SmoothPackets c F P → SmoothPackets c G V →
  (∀ u ∈ F, ScalarPair u) → (∀ v ∈ G, TensorTriple v) →
  ∀ δ ρ η : ℝ, 0 < δ → 0 < ρ → η ∈ Set.Ioo (0 : ℝ) 1 →
  (∀ p ∈ P, ∀ i, ‖p i‖ ∈ Set.Icc (c.hbar * δ) (c.hbar * ρ)) →
  (∀ v ∈ V, ∀ i, ‖v i‖ ∈ Set.Icc (c.hbar * δ) (c.hbar * ρ)) →
  ∀ a t, fastDates a t → (∀ l, 0 < a l) → ∀ out : Bool,
  ∀ (u : ℕ → Sector 2) (v : ℕ → Sector 3), (∀ l : ℕ, u l ∈ F) → (∀ l : ℕ, v l ∈ G) →
  ∀ (i : EndKind 2) (j : EndKind 3),
    let L := fun l => (a l*ρ)⁻¹
    let r := fun l => L l ^ (-1+η)
    ∀ (Y : ∀ l, DatedResidueFamily z 2 (L l) (r l))
      (Z' : ∀ l, DatedResidueFamily z 3 (L l) (r l)),
    let s := fun l => if out then (t l).outgoing else (t l).incoming
    let b := fun l => if out then (t l).incoming else (t l).outgoing
    let U := fun l => endCoefficient D Γ R M (Y l) i (s l) (rescalePacket (a l) (u l))
    let X := fun l => endCoefficient B Γ R M (Z' l) j (b l) (rescalePacket (a l) (v l))
    Tendsto (fun l => DatedExpansion.correction 3 (U l) (X l) / (a l : ℂ)^3) atTop (𝓝 0)

theorem MarkedDatedFive.of_expansion (D : ∀ i : Fin 2 → MarkKind, DatedFlightColumns z S T i)
    (B : ∀ j : Fin 3 → MarkKind, DatedFlightColumns z S T j)
    (hm : OrderedColumns S T M) (hT : OrderedVertex S σ T)
    (white : WhiteBasis) (hF : x.F = S.fock c.hbar) (h : DatedRotation x S Z Γ)
    (R : RadialProduct.Data p A f) (ha : Assigned x f)
    {W : RadialDelay.Windows} {start : ℝ} (hcal : Calibrated p A f W start)
    {Q : Unitary x.H x.H} (hreg : f.regular = Z.trans Q)
    {E : ℝ} (hE : 0 < E)
    (hfix : ∀ U ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x E v → finiteCount x (6) v → U v = v)
    (hlim : DatedFiveLimit D B Γ R M) : MarkedDatedFive M := by
  apply MarkedDatedFive.of_columns
  intro P V hard F G hF' hG hsc hten a t ht out ε hε
  obtain ⟨δ,hδ,ρ,hρ,hp,hv⟩ := fastCubic_annulus c hard
  obtain ⟨η,hη,hpair⟩ := hard_pair D B hm hT white hF h R ha hcal hreg
    (by decide : 2 ≤ 3) le_rfl hE hfix hard hF' hG hδ hρ hp hv
  let _ : Fintype MarkKind :=
    Fintype.ofList [.real,.imaginary,.both] (by intro i; cases i <;> simp)
  let s (l : ℕ) := if out then (t l).outgoing else (t l).incoming
  let b (l : ℕ) := if out then (t l).incoming else (t l).outgoing
  let E (l : ℕ) (i : EndKind 2) (j : EndKind 3) (u : Sector 2) (v : Sector 3) :=
    let U := rescalePacket (a l) u
    let X := rescalePacket (a l) v
    ⟪datedEnergyColumn M j (b l) X, datedEnergyColumn M i (s l) U⟫_ℂ -
      ⟪datedEnergyColumn M none (b l) X, datedEnergyColumn M none (s l) U⟫_ℂ
  suffices hfixed : ∀ i j, ∀ᶠ l in atTop, ∀ u ∈ F, ∀ v ∈ G,
      ‖E l i j u v‖ < ε * a l ^ 3 by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hfixed i)]
      with l hl u hu v hv' i j
    exact hl i j u hu v hv'
  intro i j
  by_contra hbad
  have hpos : ∀ᶠ l in atTop, 0 < a l := ht.1.eventually self_mem_nhdsWithin
  obtain ⟨q,hq,hfail⟩ := extraction_of_frequently_atTop
    ((not_eventually.mp hbad).and_eventually
      (hpos.and (ht.1.eventually (hpair _ (half_pos hε)))))
  have hw (l : ℕ) : ∃ u ∈ F, ∃ v ∈ G, ¬ ‖E (q l) i j u v‖ < ε * a (q l) ^ 3 := by
    by_contra! hno
    exact (hfail l).1 hno
  choose u hu v hv' hno using hw
  let Y := fun l => Classical.choice (hfail l).2.2.1
  let Z' := fun l => Classical.choice (hfail l).2.2.2.1
  have haq (l) := (hfail l).2.1
  have hq' : fastDates (a ∘ q) (t ∘ q) :=
    ⟨ht.1.comp hq.tendsto_atTop,ht.2.comp hq.tendsto_atTop⟩
  have hzero := hlim P V hard F G hF' hG hsc hten δ ρ η hδ hρ hη hp hv
    (a ∘ q) (t ∘ q) hq' haq out u v hu hv' i j Y Z'
  let y (l) := endCoefficient D Γ R M (Y l) i (s (q l)) (rescalePacket (a (q l)) (u l))
  let z' (l) := endCoefficient B Γ R M (Z' l) j (b (q l)) (rescalePacket (a (q l)) (v l))
  let C (l) := DatedExpansion.correction 3 (y l) (z' l)
  obtain ⟨l,hl⟩ := (hzero.eventually (Metric.ball_mem_nhds _ (half_pos hε))).exists
  change dist (C l / (a (q l) : ℂ)^3) 0 < ε/2 at hl
  rw [dist_zero_right, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (haq l).le,
    div_lt_iff₀ (pow_pos (haq l) 3)] at hl
  have he : ‖E (q l) i j (u l) (v l) - C l‖ < ε/2 * a (q l)^3 :=
    (hfail l).2.2.2.2 (Y l) (Z' l) (s (q l)) (b (q l)) _ (hu l) _ (hv' l) i j
  exact hno l ((norm_le_norm_sub_add _ _).trans_lt
    ((add_lt_add he hl).trans_eq (by ring)))

end QG.Scalar.Scattering
