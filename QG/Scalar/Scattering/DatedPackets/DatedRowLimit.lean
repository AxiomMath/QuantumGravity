import QG.Scalar.Scattering.DatedPackets.DatedScalarRow

/-! The scalar and tensor rows have different norms at the unobserved
frequencies. Extend the formulas using convergence on each output fibre
and one summable approximation of the incoming label. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

variable {n m : ℕ} {r R : ℝ}

/-- Component bounds and common input annulus in Cartesian coordinates. -/
structure DatedBand (r R : ℝ) (G : Sector n) : Prop where
  finite : ∀ i, MemLp (fun k => G k i) 2 volume
  band : ∀ᵐ k ∂volume, G k ≠ 0 → ∀ i, ‖k i‖ ∈ Set.Icc r R

/-- A componentwise L² majorant and pointwise convergence almost everywhere. -/
def DatedLimitData (G : ℕ → Sector n) (U : Sector n) : Prop :=
  ∀ i, ∃ H : Shell n → ℝ, MemLp H 2 volume ∧ ∀ᵐ k ∂volume,
    (∀ l, ‖G l k i‖ ≤ H k) ∧ Tendsto (fun l => G l k i) atTop (𝓝 (U k i))

/-- Linearity and convergence at one output spin of a fixed-scale row. -/
structure DatedRow (r R : ℝ) (F : Sector n → Shell m → ℂ) : Prop where
  congr : ∀ {G H}, G =ᵐ[volume] H → F G =ᵐ[volume] F H
  linear : ∀ {G H}, DatedBand r R G → DatedBand r R H → ∀ z : ℂ,
    ∀ᵐ q ∂volume, F (z • G + H) q = z * F G q + F H q
  limit : ∀ {G U}, (∀ l, DatedBand r R (G l)) → DatedLimitData G U →
    ∀ᵐ q ∂volume, Tendsto (fun l => F (G l) q) atTop (𝓝 (F U q))

theorem DatedBand.order (σ : Equiv.Perm (Fin n)) {G : Sector n} (h : DatedBand r R G) :
    DatedBand r R (datedOrder σ G) := by
  have hp := shell_perm_preserving σ.symm
  refine ⟨fun i => (h.finite (i ∘ σ.symm)).comp_measurePreserving hp,?_⟩
  filter_upwards [hp.quasiMeasurePreserving.ae h.band] with k hk hne i
  have hG : G (k ∘ σ.symm) ≠ 0 := fun he => hne (by funext s; simp [datedOrder, he])
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hk hG (σ i)

theorem DatedLimitData.order (σ : Equiv.Perm (Fin n)) {G : ℕ → Sector n} {U : Sector n}
    (h : DatedLimitData G U) : DatedLimitData (fun l => datedOrder σ (G l)) (datedOrder σ U) := by
  intro i
  obtain ⟨H,hH,hlim⟩ := h (i ∘ σ.symm)
  have hp := shell_perm_preserving σ.symm
  exact ⟨_, hH.comp_measurePreserving hp, hp.quasiMeasurePreserving.ae hlim⟩

theorem DatedRow.order (σ : Equiv.Perm (Fin n)) {F : Sector n → Shell m → ℂ}
    (h : DatedRow r R F) : DatedRow r R (fun G => F (datedOrder σ G)) := by
  constructor
  · intro G H he
    apply h.congr
    filter_upwards [(shell_perm_preserving σ.symm).quasiMeasurePreserving.ae he] with k hk
    funext s
    exact congrFun hk _
  · intro G H hg hh z
    exact h.linear (hg.order σ) (hh.order σ) z
  · intro G U hg hu
    exact h.limit (fun l => (hg l).order σ) (hu.order σ)

theorem DatedRow.sum {ι : Type} [Fintype ι] {F : ι → Sector n → Shell m → ℂ}
    (h : ∀ i, DatedRow r R (F i)) : DatedRow r R (fun G q => ∑ i, F i G q) := by
  constructor
  · intro G H he
    filter_upwards [ae_all_iff.mpr (fun i => (h i).congr he)] with q hq
    exact Finset.sum_congr rfl fun i _ => hq i
  · intro G H hg hh z
    filter_upwards [ae_all_iff.mpr (fun i => (h i).linear hg hh z)] with q hq
    simp only [hq, Finset.sum_add_distrib, Finset.mul_sum]
  · intro G U hg hu
    filter_upwards [ae_all_iff.mpr (fun i => (h i).limit hg hu)] with q hq
    exact tendsto_finsetSum _ fun i _ => hq i

end QG.Scalar.Scattering
