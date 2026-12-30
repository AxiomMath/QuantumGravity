import QG.Scalar.Laboratory.Communication.Probes.SymbolPrice
import QG.Boson.Removal.Cost
import QG.Boson.Scale

/-! Normal form estimates on two inverse graphs give the same applied symbol price. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral
open Canonical.AppliedStress (timeBump centerBump)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {H : Hilbert} {S : Sectors H} {R : Smoothing}

def NormalEstimate (c : Constants) (S : Sectors H) (R : Smoothing) (A : SplitSymbol)
    (ρ : ℝ) (r : Space3) (B M : ℝ) : Prop :=
  ∃ (d e p q : ℕ) (K : ℕ → Modes d × Modes e → ℂ) (U V : ℕ → Op H) (T : Op H),
    p ≤ 3 ∧ q ≤ 5 ∧
    (∀ n, MemLp (K n) 2 ((dm d).prod (dm e))) ∧
    (∀ (n : ℕ) (f g : Amp), Amplitude f → Amplitude g →
      Integrable (symbolEntry R ρ r A n f g) ∧
        (∫ z, symbolEntry R ρ r A n f g z) = Removal.symbol (K n) f g) ∧
    (∀ n v w, ⟪v,U n w⟫_ℂ = normal S (K n) v (graphInverse (S.fock c.hbar).energy p w)) ∧
    (∀ n v w, ⟪v,V n w⟫_ℂ = normal S (K n) v (graphInverse (S.jointEnergy c.hbar 1) q w)) ∧
    (∀ n, ‖U n‖ ≤ M) ∧ (∀ v, Tendsto (fun n => V n v) atTop (𝓝 (T v))) ∧
    (2 ≤ ρ → ‖T‖ ≤ B * ρ^(-3:ℤ) * (1 + Real.log ρ)^B)

private theorem inverseGraph_split {E : Spectrum H} (hE : E.nonnegative)
    {p m : ℕ} (hp : p ≤ m) {v y : H.E} (hy : Graph (E.power m) v y) :
    graphInverse E p (graphInverse E (m - p) y) = v := by
  rw [← graphInverse_add hE, Nat.add_sub_of_le hp]
  exact ((graphInverse_iff hE m v y).mp hy).symm

theorem symbolPrice_of_normal {A : SplitSymbol}
    (h : ∃ B ≥ (0 : ℝ), ∀ ρ > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ r,
      NormalEstimate c S R A ρ r B M) : SymbolPrice c S R A := by
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, ?_⟩
  intro ρ hρ
  obtain ⟨M, hM, h⟩ := h ρ hρ
  refine ⟨M, hM, ?_⟩
  intro r
  obtain ⟨d, e, p, q, K, U, V, T, hp, hq, hK, hSymbol, hU, hV, hNorm, hT, hWide⟩ := h r
  let E := (S.fock c.hbar).energy
  let J := S.jointEnergy c.hbar 1
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  have hJ : J.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  let W (n : ℕ) : Op H := (U n).comp (graphInverse E (3 - p))
  have hForm (n : ℕ) {v y : H.E} (hy : Graph (E.power 3) v y) (u : H.E) :
      ⟪u, W n y⟫_ℂ = normal S (K n) u v := by
    change ⟪u, U n (graphInverse E (3 - p) y)⟫_ℂ = _
    rw [hU, inverseGraph_split hE hp (by simpa only [Nat.cast_ofNat] using hy)]
  have hJoint (n : ℕ) {v y z : H.E} (hy : Graph (E.power 3) v y) (hz : Graph (J.power 5) v z) :
      W n y = V n (graphInverse J (5 - q) z) := by
    apply ext_inner_left ℂ
    intro u
    rw [hForm n hy, hV, inverseGraph_split hJ hq (by simpa only [Nat.cast_ofNat] using hz)]
  have hEInv : ‖graphInverse E (3 - p)‖ ≤ 1 := (inversePowerAt hE (Nat.cast_nonneg _)).2
  refine ⟨W, ?_, ?_, ?_⟩
  · intro n f g hf hg y z hy hz
    obtain ⟨hI, hEntry⟩ := hSymbol n f g hf hg
    refine ⟨hI, ?_⟩
    rw [hForm n hz, hEntry, Removal.symbol]
    exact normal_coherent S (hK n) hf hg
  · intro n
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg (U n)) hEInv)).trans (hNorm n)
  · intro v y z hy hz
    let w := graphInverse J (5 - q) z
    refine ⟨T w, (hT w).congr (fun n => (hJoint n hy hz).symm), ?_⟩
    intro hρ₂
    have hJInv : ‖graphInverse J (5 - q)‖ ≤ 1 := (inversePowerAt hJ (Nat.cast_nonneg _)).2
    have hw : ‖w‖ ≤ ‖z‖ := ((graphInverse J (5 - q)).le_of_opNorm_le hJInv z).trans_eq (one_mul _)
    exact (T.le_of_opNorm_le (hWide hρ₂) w).trans
      (mul_le_mul_of_nonneg_left hw ((norm_nonneg T).trans (hWide hρ₂)))

end QG.Scalar.Measurements.Laboratory
