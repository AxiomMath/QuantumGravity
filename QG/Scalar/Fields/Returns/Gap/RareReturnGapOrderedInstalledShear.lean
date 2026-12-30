import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledOccupation
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledReturn

/-! The shear-pair shell rows, using the untouched momentum as a Lebesgue
spectator for the upward row. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private SplitPlane incidentMeasure splitMeasure splitIncident_quasiPreserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private spectator from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private tripleSplit_preserving tripleSplit_apply from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation
open private tripleSplit from QG.Scalar.Fields.Occupation.TripleFibre
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapWidth_pos from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
open private ordered_lp_sum_support from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledReturn
open private orderedShell_up_support from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedRowBounds

private theorem ordered_spectator_support {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [SigmaFinite ν] {K : SplitPlane → ℂ}
    {f : Lp ℂ 2 (incidentMeasure ν)} {g : Lp ℂ 2 (splitMeasure ν)} {P : Y → Prop}
    (hg : g =ᵐ[splitMeasure ν] fun z => K z.1 * f (z.1.1+z.1.2,z.2))
    (hf : ∀ᵐ x ∂incidentMeasure ν, f x ≠ 0 → P x.2) :
    ∀ᵐ z ∂splitMeasure ν, g z ≠ 0 → P z.2 := by
  filter_upwards [hg, (splitIncident_quasiPreserving ν).ae hf] with z h h' hne
  rw [h] at hne
  exact h' (mul_ne_zero_iff.mp hne).2

/-- A single shear-pair contraction, with the adjoint norm estimate and
its parent momentum support. Exact spin coordinates can be summed
before applying the energy graph bound. -/
theorem rareReturn_ordered_shearDown_price (c : Constants) (cut : ShearCut) (D : RareGapCut) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Hilbert} (S : Sectors H) (n : ℕ) (i j : Axis) {L R p : ℝ},
      0 < L → 0 ≤ R → 0 ≤ p →
      ∀ g : Lp ℂ 2 (splitMeasure spectator),
      (∀ᵐ z ∂splitMeasure spectator, g z ≠ 0 → ‖z.1.1‖ ≤ R/L) →
      let B := rareReturn_gapMixedBlock spectator c cut D n i j
      ∀ {v : H.E},
      (S.wave 1 v =ᵐ[volume] fun k s => if s = (fun _ => sc) then B.adjoint g (k 0, ()) else 0) →
      (∀ m, m ≠ 1 → S.wave m v =ᵐ[volume] 0) →
      let w := gapStageWidth D (cutDyad D.first n)
      (S.fock (L*c.hbar)).energy.graphBound p v
        (((1+c.hbar*(4*w*R))^p * Real.sqrt (C*w^5) * (4*w*R) * ‖g‖)/L) := by
  obtain ⟨C, hC, hbound⟩ := rareReturn_ordered_mixed_on_radius spectator cut D c
  refine ⟨C, hC, ?_⟩
  intro H S n i j L R p hL hR hp g hg B v hv hv₀ w
  have hw : 0 < w := gapWidth_pos _ _
  obtain ⟨hN, hSupp⟩ := (hbound n i j (div_nonneg hR hL.le)).2 g hg
  have hs : ∀ᵐ x ∂incidentMeasure spectator, B.adjoint g x ≠ 0 → ‖x.1‖ ≤ (4*w*R)/L := by
    simpa only [mul_div_assoc] using hSupp
  obtain ⟨y, hy, hyN⟩ :=
    rareReturn_ordered_scalarWave_price S c hL (by positivity) hp _ hv hv₀ hs
  refine ⟨y, hy, hyN.trans ((mul_le_mul_of_nonneg_left hN (by positivity [c.quantum])).trans_eq ?_)⟩
  dsimp only [w]
  ring

/-- One upward component on the shear pair. The first input slot is
split by the physical vertex and the second input slot is retained.
The result applies to scalar and screened tensor output coordinates. -/
theorem rareReturn_ordered_shearUp_component (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (V : SplitPlane → ℂ) (hVmeas : Measurable V) (C : ℝ) (hC : 0 ≤ C)
    (hV : ∀ z, rareReturn_gapShell cut D n z ≠ 0 →
      ‖V z‖ ≤ C * rareReturn_splitGreatestLeg z / Real.sqrt (rareReturn_splitLeastLeg z))
    {L R Rspec : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    (f : Lp ℂ 2 (incidentMeasure (volume : Measure Space3)))
    (hf : ∀ᵐ x ∂incidentMeasure (volume : Measure Space3),
      f x ≠ 0 → ‖x.1‖ ≤ R/L ∧ ‖x.2‖ ≤ Rspec/L) :
    let w := gapStageWidth D (cutDyad D.first n)
    let B := rareReturn_gapVertexBlock volume cut D n V hVmeas C hC hV
    let g : SpinWave 3 := Lp.compMeasurePreservingₗᵢ ℂ tripleSplit tripleSplit_preserving (B f)
    (g =ᵐ[volume] fun k =>
      rareReturn_gapVertexCoefficient cut D n V (k 0,k 1) * f (k 0+k 1,k 2)) ∧
    ‖g‖ ≤ (Real.sqrt ((4 * Real.pi / 3) * C^2 * 4^3 * w^3) * (4*w*R) * ‖f‖)/L ∧
    ∀ᵐ k ∂volume, g k ≠ 0 → (∑ j, ‖k j‖) ≤ (8*w*R + Rspec)/L := by
  intro w B g
  let ν : Measure Space3 := volume
  let K := rareReturn_gapVertexCoefficient cut D n V
  have hK (z : SplitPlane) (hz : K z ≠ 0) : rareReturn_gapShell cut D n z ≠ 0 :=
    fun h => hz (by simp [K, rareReturn_gapVertexCoefficient, h])
  have hUp := rareReturn_gapVertexBlock_ae ν cut D n V hVmeas C hC hV
  have hNorm := (rareReturn_ordered_vertex_on_radius ν cut D n V hVmeas C hC hV
    (div_nonneg hR hL.le)).1 f (hf.mono fun _ h hn => (h hn).1)
  have hSupp := orderedShell_up_support ν cut D n hK hUp f (hf.mono fun _ h hn => (h hn).1)
  have hSpec := ordered_spectator_support ν (P := fun k => ‖k‖ ≤ Rspec/L) (hUp f) (hf.mono fun _ h hn => (h hn).2)
  have hLift : g =ᵐ[volume] fun k => B f (tripleSplit k) :=
    Lp.coeFn_compMeasurePreserving (B f) tripleSplit_preserving
  have hPres := tripleSplit_preserving.quasiMeasurePreserving
  refine ⟨hLift.trans ((hPres.ae (hUp f)).mono fun k h => ?_), ?_, ?_⟩
  · change B f (tripleSplit k) = _
    simpa only [tripleSplit_apply] using h
  · rw [show ‖g‖ = ‖B f‖ from LinearIsometry.norm_map _ _]
    exact hNorm.trans_eq (by ring)
  · filter_upwards [hLift, hPres.ae hSupp, hPres.ae hSpec] with k hk ha hs hn
    rw [hk] at hn
    obtain ⟨h₀, h₁⟩ := ha hn
    have h₂ := hs hn
    rw [Fin.sum_univ_three]
    change ‖k 0‖ ≤ 4*w*(R/L) at h₀
    change ‖k 1‖ ≤ 4*w*(R/L) at h₁
    change ‖k 2‖ ≤ Rspec/L at h₂
    linarith only [h₀, h₁, h₂, show (8*w*R+Rspec)/L = 4*w*(R/L)+4*w*(R/L)+Rspec/L by ring]

/-- Downward shear-pair contraction across all shells and matching
spins of one colour. The supplied ordered pair coordinates include the
carrier normalization of the exact contraction. -/
theorem rareReturn_ordered_shearDown_prefix (c : Constants) (cut : ShearCut) (D : RareGapCut) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Hilbert} (S : Sectors H) (A : Finset ℕ) {L R W p M : ℝ},
      0 < L → 0 ≤ R → 0 ≤ W → 0 ≤ p →
      (∀ n ∈ A, gapStageWidth D (cutDyad D.first n) ≤ W) →
      ∀ g : Axis → Axis → Lp ℂ 2 (splitMeasure spectator),
      (∀ i j, ‖g i j‖ ≤ M) →
      (∀ i j, ∀ᵐ z ∂splitMeasure spectator, g i j z ≠ 0 → ‖z.1.1‖ ≤ R/L) →
      let F := ∑ i : Axis, ∑ j : Axis, ∑ a ∈ A,
        (rareReturn_gapMixedBlock spectator c cut D a i j).adjoint (g i j)
      ∀ {v : H.E},
      (S.wave 1 v =ᵐ[volume] fun k s => if s = (fun _ => sc) then F (k 0, ()) else 0) →
      (∀ m, m ≠ 1 → S.wave m v =ᵐ[volume] 0) →
      (S.fock (L*c.hbar)).energy.graphBound p v
        (((1+c.hbar*(4*W*R))^p * ((A.card : ℝ)*9) * Real.sqrt (C*W^5) * (4*W*R) * M)/L) := by
  obtain ⟨C, hC, hbound⟩ := rareReturn_ordered_mixed_on_radius spectator cut D c
  refine ⟨C, hC, ?_⟩
  intro H S A L R W p M hL hR hW hp hwidth g hN hg F v hv hv₀
  let q (i j : Axis) (a : ℕ) :=
    (rareReturn_gapMixedBlock spectator c cut D a i j).adjoint (g i j)
  let P := Real.sqrt (C*W^5) * (4*W*R/L) * M
  have hM : 0 ≤ M := (norm_nonneg _).trans (hN 0 0)
  have hRow (i j : Axis) (a : ℕ) (ha : a ∈ A) :
      ‖q i j a‖ ≤ P ∧ ∀ᵐ x ∂incidentMeasure spectator,
        q i j a x ≠ 0 → ‖x.1‖ ≤ (4*W*R)/L := by
    let w := gapStageWidth D (cutDyad D.first a)
    have hw : 0 < w := gapWidth_pos _ _
    have hwW : w ≤ W := hwidth a ha
    obtain ⟨hQ, hS⟩ := (hbound a i j (div_nonneg hR hL.le)).2 (g i j) (hg i j)
    constructor
    · change ‖q i j a‖ ≤ Real.sqrt (C*w^5) * (4*w*(R/L)) * ‖g i j‖ at hQ
      refine hQ.trans ?_
      dsimp only [P]
      rw [mul_div_assoc (4*W)]
      gcongr; exact hN i j
    · filter_upwards [hS] with x hx hq
      refine (hx hq).trans ?_
      rw [mul_div_assoc]
      gcongr
  have hNF : ‖F‖ ≤ ((A.card : ℝ)*9)*P := by
    calc
      _ ≤ ∑ _i : Axis, ∑ _j : Axis, ∑ _a ∈ A, P :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => (hRow i j a ha).1)))
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin]; ring
  have hSF : ∀ᵐ x ∂incidentMeasure spectator, F x ≠ 0 → ‖x.1‖ ≤ (4*W*R)/L := by
    apply ordered_lp_sum_support
    intro i _
    apply ordered_lp_sum_support
    intro j _
    exact ordered_lp_sum_support A (q i j) (fun a ha => (hRow i j a ha).2)
  obtain ⟨y, hy, hyn⟩ := rareReturn_ordered_scalarWave_price S c hL (by positivity) hp _ hv hv₀ hSF
  refine ⟨y, hy, hyn.trans ((mul_le_mul_of_nonneg_left hNF (by positivity [c.quantum])).trans_eq ?_)⟩
  dsimp only [P]
  ring

/-- The first upward mixed row keeps the original tensor spectator.
The output uses the second slot of the incident product unchanged. -/
theorem rareReturn_ordered_shearUp_mixed (c : Constants) (cut : ShearCut) (D : RareGapCut) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℕ) (i j : Axis) {L R Rspec : ℝ}, 0 < L → 0 ≤ R →
      ∀ f : Lp ℂ 2 (incidentMeasure (volume : Measure Space3)),
      (∀ᵐ x ∂incidentMeasure (volume : Measure Space3),
        f x ≠ 0 → ‖x.1‖ ≤ R/L ∧ ‖x.2‖ ≤ Rspec/L) →
      let w := gapStageWidth D (cutDyad D.first a)
      let B := rareReturn_gapMixedBlock volume c cut D a i j
      let g : SpinWave 3 := Lp.compMeasurePreservingₗᵢ ℂ tripleSplit tripleSplit_preserving (B f)
      (g =ᵐ[volume] fun k =>
        rareReturn_gapMixedCoefficient c cut D a i j (k 0, k 1) * f (k 0+k 1,k 2)) ∧
      ‖g‖ ≤ (Real.sqrt (C*w^5) * (4*w*R) * ‖f‖)/L ∧
      ∀ᵐ k ∂volume, g k ≠ 0 → (∑ j, ‖k j‖) ≤ (8*w*R + Rspec)/L := by
  obtain ⟨C, hC, hbound⟩ :=
    rareReturn_ordered_mixed_on_radius (volume : Measure Space3) cut D c
  refine ⟨C, hC, ?_⟩
  intro a i j L R Rspec hL hR f hf w B g
  have hUp := rareReturn_gapMixedBlock_ae (volume : Measure Space3) c cut D a i j f
  obtain ⟨hN, hS⟩ := (hbound a i j (div_nonneg hR hL.le)).1 f
    (hf.mono fun _ h hn => (h hn).1)
  have hSpec := ordered_spectator_support (volume : Measure Space3) (P := fun x => ‖x‖ ≤ Rspec/L)
    hUp (hf.mono fun _ h hn => (h hn).2)
  have hLift : g =ᵐ[volume] fun k => B f (tripleSplit k) :=
    Lp.coeFn_compMeasurePreserving (B f) tripleSplit_preserving
  have mp := tripleSplit_preserving.quasiMeasurePreserving
  refine ⟨hLift.trans ((mp.ae hUp).mono fun k h => ?_), ?_, ?_⟩
  · change B f (tripleSplit k) = _
    simpa only [tripleSplit_apply] using h
  · rw [show ‖g‖ = ‖B f‖ from LinearIsometry.norm_map _ _]
    exact hN.trans_eq (by ring)
  · filter_upwards [hLift, mp.ae hS, mp.ae hSpec] with k hk ha hs hn
    rw [hk] at hn
    obtain ⟨h₀, h₁⟩ := ha hn
    have h₂ := hs hn
    rw [Fin.sum_univ_three]
    change ‖k 0‖ ≤ 4*w*(R/L) at h₀
    change ‖k 1‖ ≤ 4*w*(R/L) at h₁
    change ‖k 2‖ ≤ Rspec/L at h₂
    linarith only [h₀, h₁, h₂, show (8*w*R+Rspec)/L = 4*w*(R/L)+4*w*(R/L)+Rspec/L by ring]

/-- Sum all upward shear-pair rows with the momentum support supplied
by the vertex or mixed component estimates. The symmetric occupation
and the shifted energy price use the same ordered coordinates. -/
theorem rareReturn_ordered_shearUp_price {H : Hilbert} (S : Sectors H) (c : Constants)
    {ι : Type*} [Countable ι] (I : Finset ι) {L R Rspec W p : ℝ}
    (hL : 0 < L) (hR : 0 ≤ R) (hRspec : 0 ≤ Rspec) (hW : 0 ≤ W) (hp : 0 ≤ p)
    (g : ι → Spins 3 → SpinWave 3) (M : ι → ℝ) {v : H.E}
    (hv : S.wave 3 v =ᵐ[volume] symmetrize (fun k s => (∑ i ∈ I, g i s) k))
    (hv₀ : ∀ m, m ≠ 3 → S.wave m v =ᵐ[volume] 0)
    (hg : ∀ i ∈ I, ∀ s, ‖g i s‖ ≤ M i/L)
    (hs : ∀ i ∈ I, ∀ s, ∀ᵐ k ∂volume, g i s k ≠ 0 →
      (∑ j, ‖k j‖) ≤ (8*W*R+Rspec)/L) :
    (S.fock (L*c.hbar)).energy.graphBound p v
      (((1+c.hbar*(8*W*R+Rspec))^p * (Real.sqrt (Fintype.card (Spins 3)) * ∑ i ∈ I, M i))/L) := by
  obtain ⟨y, hy, hn⟩ := rareReturn_ordered_occupationSum_price S c I hL
    (show 0 ≤ 8*W*R+Rspec by positivity) hp g (fun i => M i/L) hv hv₀ hg hs
  refine ⟨y, hy, hn.trans_eq ?_⟩
  rw [← Finset.sum_div]
  ring

end QG.Scalar.Fields
