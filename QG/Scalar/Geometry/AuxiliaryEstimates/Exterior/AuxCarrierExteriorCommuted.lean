import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorJet
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorEquation

/-! The principal wave operator on the same carrier after coordinate commutation. -/

noncomputable section
open Filter Set QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge Fields
open private box_eq_principal_sub_contracted from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxReducedDifferenceForce

private theorem exteriorD4Word_sum {ι : Type*} {O : Set Four} (hO : IsOpen O)
    (L : List Index) (s : Finset ι) {f : ι → Function4}
    (hf : ∀ i ∈ s, ContDiffOn ℝ (L.length : ℕ∞ω) (f i) O) {p : Four} (hp : p ∈ O) :
    exteriorD4Word L (fun q => ∑ i ∈ s, f i q) p =
      ∑ i ∈ s, exteriorD4Word L (f i) p := by
  induction L generalizing p with
  | nil => rfl
  | cons k L ih =>
    have hLow (i : ι) (hi : i ∈ s) : ContDiffOn ℝ (L.length : ℕ∞ω) (f i) O :=
      (hf i hi).of_le (by exact_mod_cast (Nat.le_succ L.length))
    have hGerm :
        exteriorD4Word L (fun q => ∑ i ∈ s, f i q) =ᶠ[𝓝 p]
          fun q => ∑ i ∈ s, exteriorD4Word L (f i) q :=
      (show ∀ᶠ q in 𝓝 p, q ∈ O from hO.mem_nhds hp).mono fun q hq => ih hLow hq
    have hD : d4 (exteriorD4Word L (fun q => ∑ i ∈ s, f i q)) k p =
        d4 (fun q => ∑ i ∈ s, exteriorD4Word L (f i) q) k p :=
      (exteriorD4Word_eventuallyEq hGerm [k]).eq_of_nhds
    change d4 (exteriorD4Word L (fun q => ∑ i ∈ s, f i q)) k p = _
    rw [hD]
    have hF (i : ι) (hi : i ∈ s) : ContDiffOn ℝ ((1 + L.length : ℕ) : ℕ∞ω) (f i) O := by
      rw [show 1 + L.length = (k :: L).length by simp only [List.length_cons]; omega]
      exact hf i hi
    exact d4_sum s (fun i hi =>
      ((exteriorD4Word_contDiffOn hO L 1 (hF i hi)).contDiffAt
        (hO.mem_nhds hp)).differentiableAt one_ne_zero) k

private theorem exteriorD4Word_two {O : Set Four} (hO : IsOpen O) {f : Function4}
    (L : List Index) (hf : ContDiffOn ℝ ((L.length + 2 : ℕ) : ℕ∞ω) f O)
    (a b : Index) {p : Four} (hp : p ∈ O) :
    exteriorD4Word L (d4 (d4 f b) a) p = d4 (d4 (exteriorD4Word L f) b) a p := by
  have hb : ContDiffOn ℝ ((L.length + 1 : ℕ) : ℕ∞ω) (d4 f b) O :=
    contDiffOn_d4_of_succ hO (by exact_mod_cast hf) b
  have hL : ContDiffOn ℝ ((L.length + 1 : ℕ) : ℕ∞ω) f O :=
    hf.of_le (by exact_mod_cast (show L.length + 1 ≤ L.length + 2 by omega))
  have hGerm : exteriorD4Word L (d4 f b) =ᶠ[𝓝 p] d4 (exteriorD4Word L f) b :=
    (show ∀ᶠ q in 𝓝 p, q ∈ O from hO.mem_nhds hp).mono fun q hq =>
      exteriorD4Word_d4_comm hO L b hL hq
  exact (exteriorD4Word_d4_comm hO L a hb hp).trans
    (exteriorD4Word_eventuallyEq hGerm [a]).eq_of_nhds

private theorem exteriorDerivativeSplits_empty_left (L : List Index) (F : List Index → ℝ) :
    ((exteriorDerivativeSplits L).map (fun w => if w.1 = [] then F w.2 else 0)).sum = F L := by
  induction L generalizing F with
  | nil => simp [exteriorDerivativeSplits]
  | cons k L ih =>
    simp only [exteriorDerivativeSplits,List.map_append,List.sum_append,List.map_map]
    change ((exteriorDerivativeSplits L).map (fun _ => (0 : ℝ))).sum +
      ((exteriorDerivativeSplits L).map (fun w => if w.1 = [] then F (k :: w.2) else 0)).sum = _
    have hZero (s : List (List Index × List Index)) : (s.map fun _ => (0 : ℝ)).sum = 0 := by
      induction s with
      | nil => rfl
      | cons x s ih => simp [List.map_cons, List.sum_cons]
    rw [hZero,zero_add]
    exact ih (fun w => F (k :: w))

/-- Each commutator term differentiates the inverse metric at least
once, leaving at most one extra derivative on the field. -/
def exteriorWaveCommutator (Z : Development) (u : Function4) (L : List Index)
    (p : Four) (a b : Index) : ℝ :=
  ((exteriorDerivativeSplits L).map fun w => if w.1 = [] then 0 else
    exteriorD4Word w.1 (fun q => (Z.1 q)⁻¹ a b) p *
      exteriorD4Word w.2 (d4 (d4 u b) a) p).sum

private theorem exteriorD4Word_principal_term {O : Set Four} (hO : IsOpen O)
    {Z : Development} {u : Function4} (L : List Index) {p : Four} (hp : p ∈ O)
    (hu : ContDiffOn ℝ ((L.length + 2 : ℕ) : ℕ∞ω) u O) (a b : Index)
    (hB : ContDiffOn ℝ (L.length : ℕ∞ω) (fun q => (Z.1 q)⁻¹ a b) O) :
    exteriorD4Word L (fun q => (Z.1 q)⁻¹ a b * d4 (d4 u b) a q) p =
      (Z.1 p)⁻¹ a b * d4 (d4 (exteriorD4Word L u) b) a p +
        exteriorWaveCommutator Z u L p a b := by
  have huv : ContDiffOn ℝ (L.length : ℕ∞ω) (d4 (d4 u b) a) O := by
    apply contDiffOn_d4_of_succ hO _ a
    apply contDiffOn_d4_of_succ hO _ b
    exact_mod_cast hu
  rw [exteriorD4Word_mul hO L hB huv hp, exteriorWaveCommutator]
  let F (w : List Index × List Index) :=
    exteriorD4Word w.1 (fun q => (Z.1 q)⁻¹ a b) p *
      exteriorD4Word w.2 (d4 (d4 u b) a) p
  let G (w : List Index) := (Z.1 p)⁻¹ a b * exteriorD4Word w (d4 (d4 u b) a) p
  have hDecompose : F = fun w => (if w.1 = [] then G w.2 else 0) +
      (if w.1 = [] then 0 else F w) := by
    funext w
    by_cases hw : w.1 = []
    · simp [hw, F, G, exteriorD4Word]
    · simp [hw]
  change ((exteriorDerivativeSplits L).map F).sum = _ +
    ((exteriorDerivativeSplits L).map fun w => if w.1 = [] then 0 else F w).sum
  nth_rw 1 [hDecompose]
  rw [List.sum_map_add, exteriorDerivativeSplits_empty_left]
  exact congrArg (fun s => (Z.1 p)⁻¹ a b * s + _) (exteriorD4Word_two hO L hu a b hp)

private theorem carrierExteriorField_contDiffOn {Z : Development} {O : Set Four} {m : ℕ∞ω}
    (hM : ∀ i j, ContDiffOn ℝ m (fun p => Z.1 p i j) O)
    (hφ : ContDiffOn ℝ m Z.2 O) (j : ReducedComponent) :
    ContDiffOn ℝ m (carrierField Z j) O := by
  rcases j with ⟨i,j⟩ | ⟨⟩
  · exact (hM i j).sub contDiffOn_const
  · exact hφ

/-- Every ordered coordinate derivative of the same harmonic carrier
obeys the covariant wave equation with the differentiated quadratic
source and the principal commutator. -/
theorem carrierExterior_box_word {c : Constants} {Z : Development} {O : Set Four}
    (hO : IsOpen O) (L : List Index)
    (hM : ∀ i j, ContDiffOn ℝ ((L.length + 2 : ℕ) : ℕ∞ω) (fun p => Z.1 p i j) O)
    (hφ : ContDiffOn ℝ ((L.length + 2 : ℕ) : ℕ∞ω) Z.2 O)
    (hInv : ∀ p ∈ O, (Z.1 p).det ≠ 0) (hB : ∀ p ∈ O, (Z.1 p)⁻¹ 0 0 ≠ 0)
    (hH : ∀ p ∈ O, waveGauge Z.1 p) (hEq : ∀ p ∈ O, ReducedEinsteinScalar c Z.1 Z.2 p)
    {p : Four} (hp : p ∈ O) (j : ReducedComponent) :
    let u := carrierField Z j
    let F (q : Four) :=
      ∑ a, ∑ b, exteriorWaveCoefficient c (fun l => carrierField Z l q) j a b *
        (d4 (carrierField Z a.2) a.1 q * d4 (carrierField Z b.2) b.1 q)
    box Z.1 (exteriorD4Word L u) p =
      exteriorD4Word L F p - ∑ a, ∑ b, exteriorWaveCommutator Z u L p a b := by
  intro u F
  have hu : ContDiffOn ℝ ((L.length + 2 : ℕ) : ℕ∞ω) u O :=
    carrierExteriorField_contDiffOn hM hφ j
  have hGerm : (fun q => wavePrincipalPart (Z.1 q)⁻¹ u q) =ᶠ[𝓝 p] F :=
    (show ∀ᶠ q in 𝓝 p, q ∈ O from hO.mem_nhds hp).mono fun q hq => by
      have hGauge (a : Index) : contractedConnection Z.1 a q = 0 := hH q hq a
      simpa only [box_eq_principal_sub_contracted,hGauge,zero_mul,Finset.sum_const_zero,sub_zero]
        using carrierExterior_box_eq (hB q hq) (hH q hq) (hEq q hq) j
  rw [← (exteriorD4Word_eventuallyEq hGerm L).eq_of_nhds]
  let g (a b : Index) : Function4 := fun q => (Z.1 q)⁻¹ a b * d4 (d4 u b) a q
  have hB' (a b : Index) : ContDiffOn ℝ (L.length : ℕ∞ω) (fun q => (Z.1 q)⁻¹ a b) O :=
    inv_contDiffOn_entries (fun i j => (hM i j).of_le
      (by exact_mod_cast (show L.length ≤ L.length + 2 by omega))) hInv a b
  have hg (a b : Index) : ContDiffOn ℝ (L.length : ℕ∞ω) (g a b) O := by
    apply (hB' a b).mul
    apply contDiffOn_d4_of_succ hO _ a
    apply contDiffOn_d4_of_succ hO _ b
    exact_mod_cast hu
  have hExpand : exteriorD4Word L (fun q => wavePrincipalPart (Z.1 q)⁻¹ u q) p =
      ∑ a, ∑ b, ((Z.1 p)⁻¹ a b * d4 (d4 (exteriorD4Word L u) b) a p +
        exteriorWaveCommutator Z u L p a b) := by
    change exteriorD4Word L (fun q => ∑ a, ∑ b, g a b q) p = _
    rw [exteriorD4Word_sum hO L _ (fun a _ => ContDiffOn.sum fun b _ => hg a b) hp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [exteriorD4Word_sum hO L _ (fun b _ => hg a b) hp]
    exact Finset.sum_congr rfl fun b _ => exteriorD4Word_principal_term hO L hp hu a b (hB' a b)
  have hGauge (a : Index) : contractedConnection Z.1 a p = 0 := hH p hp a
  rw [hExpand,box_eq_principal_sub_contracted]
  simp [hGauge,wavePrincipalPart,contract,secondDerivative,Finset.sum_add_distrib]

end QG.Scalar.Geometry.AuxiliaryPrice
