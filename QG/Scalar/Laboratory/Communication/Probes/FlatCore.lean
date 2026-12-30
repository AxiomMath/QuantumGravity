import QG.Scalar.Fields.SplitStress.LabSplitCore
import QG.Scalar.Fields.SplitStress.LabSplitOrdinaryForm

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral
open Canonical.AppliedStress (fifth weight)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

theorem flat_core {c : Constants} {x : Realized c} (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (r : Space3) (j : Index)
    (C : ℕ → fifth x →ₗ[ℂ] x.H.E) (W : ℕ → Op x.H)
    (symm : ∀ n (u v : fifth x), ⟪u.val, C n v⟫_ℂ = ⟪C n u, v.val⟫_ℂ)
    (entry : ∀ n (u v : fifth x) (f g : Amp), Amplitude f → Amplitude g →
      x.J.symm u.val = S.expVec f → x.J.symm v.val = S.expVec g →
      ∀ y, Graph (x.F.energy.power 3) (x.J.symm v.val) y →
        ⟪u.val, C n v⟫_ℂ =
          labSplitOrdinaryForm S c R 1 0 j ρ r n (S.expVec f) (S.expVec g) + ⟪S.expVec f, W n y⟫_ℂ) :
    ∀ (v : fifth x) y, Graph (x.F.energy.power 3) (x.J.symm v.val) y →
      ∀ (n : ℕ) (u : x.H.E), ⟪u, x.J.symm (C n v)⟫_ℂ =
        labSplitOrdinaryForm S c R 1 0 j ρ r n u (x.J.symm v.val) + ⟪u, W n y⟫_ℂ := by
  have hclose : ∀ a b, |(1 : Mat3) a b - (1 : Mat3) a b| ≤ 3 / 16 := by
    intro a b
    norm_num
  have hOrdinary := (labSplitOrdinary_limit S c R (1 : Mat3) 0 j hρ r
    Matrix.PosDef.one hclose).2
  rw [← hF] at hOrdinary
  obtain ⟨Tn, _, _, _, _, hEntry⟩ := hOrdinary
  have hE : x.F.energy.nonnegative := by
    rw [hF]
    exact (S.energyScale c.quantum).nonnegative
  let A (n : ℕ) : Op x.H := (Tn n).comp (graphInverse x.F.energy 1) + W n
  have hStage (n : ℕ) (u : x.H.E) (v : fifth x) (y : x.H.E)
      (hy : Graph (x.F.energy.power 3) (x.J.symm v.val) y) :
      ⟪u, A n y⟫_ℂ =
        labSplitOrdinaryForm S c R 1 0 j ρ r n u (x.J.symm v.val) + ⟪u, W n y⟫_ℂ := by
    have hv : x.J.symm v.val = graphInverse x.F.energy 2 (graphInverse x.F.energy 1 y) :=
      ((graphInverse_iff hE 3 _ _).mp hy).trans (graphInverse_add hE 2 1 y)
    simp only [A, add_apply, ContinuousLinearMap.comp_apply, inner_add_right, hEntry, hv]
  have hValue (n : ℕ) (v : fifth x) (y : x.H.E)
      (hy : Graph (x.F.energy.power 3) (x.J.symm v.val) y) :
      x.J.symm (C n v) = A n y := by
    apply labSplitCore_ext x S hF (C n) (symm n) 3 (A n) _ v y hy
    intro u w f g hf hg hu hw z hz
    rw [entry n u w f g hf hg hu hw z hz, hStage n (S.expVec f) w z hz, hw]
  intro v y hy n u
  rw [hValue n v y hy, hStage n u v y hy]

end QG.Scalar.Measurements.Laboratory
