import QG.Scalar.Laboratory.Communication.Probes.WickPrice
import QG.Scalar.Laboratory.Communication.Probes.SplitPair
import QG.Scalar.Fields.SplitStress.LabSplitSymbolAverage

/-! Integrate the coherent physical pair. The difference of the two
integrable expressions is exactly the matrix entry of the Wick terms. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral
open Canonical.AppliedStress (fifth timeBump centerBump)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {F : Factors x}
    (ha : Assigned x F) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b)
    (Y : fifth x → ℝ → Label → x.H.E) (V : Label → x.H.E)
    (T : ℝ → Label → Label → fifth x →ₗ[ℂ] x.H.E)
    (hVc : Continuous V)
    (hY : ∀ v s z, Graph (x.D.field z).operator (offset x s v.val) (Y v s z))
    (hV : ∀ z, Graph (x.D.field z).operator x.o (V z))
    (hTc : ∀ v, Continuous (fun p : ℝ × Label × Label => T p.1 p.2.1 p.2.2 v))
    (hPair : ∀ s z w (v u : fifth x), ⟪v.val, T s z w u⟫_ℂ = ⟪Y v s z, Y u s w⟫_ℂ)

open private labSplitPairAt labSplitPairAt_continuousOn from QG.Scalar.Fields.SplitStress.LabSplitPairCut

include ha hx hY hV hPair

theorem split_entry (R : Smoothing) (ρ : ℝ) (hρ : 0 < ρ) (r : Space3)
    (j : Index) (W : ℕ → Op x.H) (hW : WickEntries a S b R ρ r j W)
    (n : ℕ) (v u : fifth x) (f g : Amp) (hf : Amplitude f) (hg : Amplitude g)
    (hv : x.J.symm v.val = S.expVec f) (hu : x.J.symm u.val = S.expVec g)
    (y : x.H.E) (hy : Graph (x.F.energy.power 3) (x.J.symm u.val) y) :
    ⟪v.val, labSplitPairCut V T hVc hTc R hρ Matrix.PosDef.one n r 0 j u⟫_ℂ =
      labSplitOrdinaryForm S c R 1 0 j ρ r n (S.expVec f) (S.expVec g) + ⟪S.expVec f, W n y⟫_ℂ := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  obtain ⟨q,hq⟩ := graphExists.mp
    (show x.J.symm v.val ∈ (x.F.energy.power 5).domain from v.property.2)
  rw [hF,hv] at hq
  rw [hF,hu] at hy
  obtain ⟨z,hz,_⟩ := powerMono (S.energyScale c.quantum).nonnegative (by norm_num : (3:ℝ) ≤ 5) hq
  obtain ⟨d,hd,hEntry⟩ := hW n f g hf hg z y hz hy
  have one : (1 : Mat3).PosDef := Matrix.PosDef.one
  have hInt := labSplitIntegrable (R := R) (F := fun h s t => labSplitPairAt V T R n 0 j h s t u)
    hρ (labSplitPairAt_continuousOn V T hVc hTc R n 0 j u) one r
  have hPhys := hInt.const_inner (𝕜 := ℂ) v.val
  simp only [inner_smul_right_eq_smul, Complex.real_smul, labSplitPairAt] at hPhys
  obtain ⟨hOrd,hAverage⟩ :=
    labSplitOrdinaryForm_average S c R 1 0 j hρ r n one (fun _ _ => by norm_num) hf hg
  rw [labSplitPairCut_inner, hAverage, hEntry, add_comm, ← sub_eq_iff_eq_add, ← integral_sub hPhys hOrd]
  apply integral_congr_ae
  filter_upwards with p
  obtain ⟨U,V',O,pair⟩ := split_pair ha a S b hx Y V T hY hV hPair p.1 v u hf hg hv hu
  dsimp only
  rw [pair, hd p U V' O, mul_add, add_sub_cancel_left]

end QG.Scalar.Measurements.Laboratory
