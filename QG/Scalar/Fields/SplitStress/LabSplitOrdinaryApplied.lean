import QG.Scalar.Fields.SplitStress.LabSplitOrdinaryForm
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentJointGraph

/-! Apply the ordinary normal form to the common fifth domain. Its
energy-only and joint graph estimates refer to the same sequence. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal QG.Spectral
open Canonical.AppliedStress (fifth weight)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- Uniform bounds for the ordinary four terms of each pair of axes.
The fifth-domain bound holds at every positive width. The decay
constant uses the price at width one and is independent of the frame.
The order-three price is independent of the support date. -/
theorem labSplitOrdinary_applied {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (R : Smoothing) (h : Mat3) (i j : Index) {ρ : ℝ} (hρ : 0 < ρ) (r : Space3)
    (hh : h.PosDef) (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3/16)
    (v : fifth x) :
    ∃ (V : ℕ → x.H.E) (z : x.H.E),
      (∀ n u, ⟪u,x.J.symm (V n)⟫_ℂ =
        labSplitOrdinaryForm S c R h i j ρ r n u (x.J.symm v.val)) ∧
      Tendsto V atTop (𝓝 z) ∧
      (∀ n, ‖V n‖ ≤ labSplitOrdinaryJointPrice c R ρ * (32 * weight x v)) ∧
      (1 ≤ ρ → ‖z‖ ≤ labSplitOrdinaryJointPrice c R 1 * ρ^(-3:ℤ) * (32 * weight x v)) ∧
      ∀ y, Graph (x.F.energy.power 3) (x.J.symm v.val) y →
        (∀ n, ‖V n‖ ≤ labSplitOrdinaryEnergyPrice c R ρ * ‖y‖) ∧
        ‖z‖ ≤ labSplitOrdinaryEnergyPrice c R ρ * ‖y‖ := by
  let J := S.jointEnergy c.hbar 1
  let E := (S.fock c.hbar).energy
  let w := x.J.symm v.val
  let e := x.F.energy.power 5 ⟨w,v.property.2⟩
  let b := x.F.number.power 5 ⟨w,v.property.1⟩
  have hJ : J.nonnegative := (S.jointScale c.quantum zero_le_one).nonnegative
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  have he : Graph ((S.fock c.hbar).energy.power (5:ℕ)) w e := by
    rw [← hF, Nat.cast_ofNat]
    exact ⟨v.property.2,rfl⟩
  have hb : Graph ((S.fock c.hbar).number.power (5:ℕ)) w b := by
    rw [← hF, Nat.cast_ofNat]
    exact ⟨v.property.1,rfl⟩
  obtain ⟨u,hu,hu'⟩ := rareReturn_incident_joint_of_marginal_graphs S c.quantum 5 he hb
  obtain ⟨p,hp,hp'⟩ := powerMono hJ (by norm_num : ((2:ℕ):ℝ) ≤ (5:ℕ)) hu
  have hInput : w = graphInverse J 2 p := (graphInverse_iff hJ 2 _ _).mp hp
  have hCost : ‖p‖ ≤ 32 * weight x v := by
    refine hp'.trans (hu'.trans_eq ?_)
    change (2:ℝ)^5 * (‖e‖ + ‖b‖) = 32 * (‖b‖ + ‖e‖)
    ring
  obtain ⟨⟨An,A,hA,hAn,hA',entryA⟩,⟨Bn,B,hB,hBn,_,entryB⟩⟩ :=
    labSplitOrdinary_limit S c R h i j hρ r hh hclose
  have hM : 0 ≤ labSplitOrdinaryJointPrice c R ρ := (norm_nonneg A).trans hA'
  refine ⟨fun n => x.J (An n p), x.J (A p), ?_,
    (x.J.continuous.tendsto _).comp (hA p), ?_, ?_, ?_⟩
  · intro n t
    rw [LinearIsometryEquiv.symm_apply_apply, entryA, ← hInput]
  · intro n
    rw [LinearIsometryEquiv.norm_map]
    exact ((An n).le_of_opNorm_le (hAn n) p).trans (mul_le_mul_of_nonneg_left hCost hM)
  · intro hρ₁
    rw [LinearIsometryEquiv.norm_map]
    exact (A.le_of_opNorm_le hA' p).trans (mul_le_mul
      (labSplitOrdinaryJointPrice_le c R hρ₁) hCost (norm_nonneg _)
      (hM.trans (labSplitOrdinaryJointPrice_le c R hρ₁)))
  · intro y hy
    rw [hF] at hy
    obtain ⟨q,hq,hq'⟩ := powerMono hE (by norm_num : ((2:ℕ):ℝ) ≤ 3) hy
    have hInput' : w = graphInverse E 2 q := (graphInverse_iff hE 2 _ _).mp hq
    have hExact (n : ℕ) : An n p = Bn n q := by
      apply ext_inner_left ℂ
      intro t
      rw [entryA,entryB,← hInput,← hInput']
    have hLim : A p = B q :=
      tendsto_nhds_unique (hA p) ((hB q).congr fun n => (hExact n).symm)
    have hC : 0 ≤ labSplitOrdinaryEnergyPrice c R ρ := (norm_nonneg _).trans (hBn 0)
    have hN (n : ℕ) : ‖Bn n q‖ ≤ labSplitOrdinaryEnergyPrice c R ρ * ‖y‖ :=
      ((Bn n).le_of_opNorm_le (hBn n) q).trans (mul_le_mul_of_nonneg_left hq' hC)
    simp only [LinearIsometryEquiv.norm_map, hExact, hLim]
    exact ⟨hN,le_of_tendsto (hB q).norm (.of_forall hN)⟩

end QG.Scalar.Fields
