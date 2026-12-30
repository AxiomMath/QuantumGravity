import QG.Scalar.Scattering.Trees.Vertices.WardCoordinateFlow
import QG.Scalar.Scattering.Trees.Vertices.WardRestriction
import QG.Scalar.Scattering.Trees.Vertices.WardEuler

/-! Square-zero differences and the metric part of the action variation. -/

noncomputable section
open scoped BigOperators Matrix
namespace QG.Scalar.Scattering
open ScalarModel WardFrame

namespace WardFrame

variable {R : Type} [CommRing R]

theorem contract_comm (A B : Tensor R) : contract A B = contract B A := by
  simp only [contract_entries, mul_comm]

theorem contract_sandwich (h A B : Tensor R) (hs : hᵀ = h) :
    contract (h * A * h) B = contract A (h * B * h) := by
  simp only [contract, Matrix.transpose_mul, hs]
  rw [show (h * (Aᵀ * h)) * B = h * (Aᵀ * (h * B)) by noncomm_ring, Matrix.trace_mul_comm]
  rw [show Aᵀ * (h * B) * h = Aᵀ * (h * B * h) by noncomm_ring]

theorem metric_variation (half V : R) (g h T Δ : Tensor R) (hs : hᵀ = h) (hg : h * g = 1) :
    (half * V * (h * Δ).trace) * contract h T + V * contract (-(h * Δ * h)) T =
      contract (-(V • (h * traceAdjust half g h T * h))) Δ := by
  have hpair : contract (h * Δ * h) T = contract (h * T * h) Δ :=
    (contract_sandwich h Δ T hs).trans (contract_comm _ _)
  have htr : contract h Δ = (h * Δ).trace := by rw [contract, hs]
  rw [contract_neg_left, hpair, contract_neg_left, contract_smul_left]
  simp only [traceAdjust, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    hg, one_mul, contract_sub_left, contract_smul_left, htr]
  ring

end WardFrame

namespace WardJet

variable {ι : Type} [DecidableEq ι]

def TensorSupportedAt (l : ι) (G : Tensor (WardJet ι)) : Prop :=
  ∀ i j, SupportedAt l (G i j)

theorem tensorSupportedAt_iff (l : ι) (G H : Tensor (WardJet ι)) :
    G.map (omitLabel l) = H.map (omitLabel l) ↔ TensorSupportedAt l (G - H) := by
  constructor
  · intro he i j
    exact (omitLabel_eq_iff l _ _).mp (congrArg (fun M : Tensor (WardJet ι) => M i j) he)
  · intro hh
    exact Matrix.ext fun i j => (omitLabel_eq_iff l _ _).mpr (hh i j)

theorem product_tensorSupported_zero {l : ι} {G H : Tensor (WardJet ι)}
    (hg : TensorSupportedAt l G) (hh : TensorSupportedAt l H) : G * H = 0 := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun a _ => supportedAt_product_zero (hg i a) (hh a j)

theorem contract_tensorSupported_zero {l : ι} {G H : Tensor (WardJet ι)}
    (hg : TensorSupportedAt l G) (hh : TensorSupportedAt l H) : contract G H = 0 := by
  rw [contract_entries]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => supportedAt_product_zero (hg i j) (hh i j)

theorem contract_tensorSupported_left {l : ι} {G : Tensor (WardJet ι)}
    (hg : TensorSupportedAt l G) (H : Tensor (WardJet ι)) : SupportedAt l (contract G H) := by
  rw [contract_entries]
  exact supportedAt_sum _ _ fun i _ => supportedAt_sum _ _ fun j _ => supportedAt_mul (hg i j)

theorem contract_tensorSupported_right {l : ι} {H : Tensor (WardJet ι)}
    (hh : TensorSupportedAt l H) (G : Tensor (WardJet ι)) : SupportedAt l (contract G H) := by
  rw [contract_comm]
  exact contract_tensorSupported_left hh G

theorem inverse_perturbation {l : ι} {g h g' h' : Tensor (WardJet ι)}
    (hg : h * g = 1) (gh' : g' * h' = 1)
    (hδg : TensorSupportedAt l (g' - g)) (hδh : TensorSupportedAt l (h' - h)) :
    h' - h = -(h * (g' - g) * h) := by
  have hz := product_tensorSupported_zero hδg hδh
  have hi : h * g' * h' = h := by rw [mul_assoc, gh', mul_one]
  calc
    h' - h = -(h * (g' - g) * h') := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hg, one_mul, hi, neg_sub]
    _ = -(h * (g' - g) * h) := by
      have hh : h' = h + (h' - h) := by abel
      conv_lhs => rw [hh]
      rw [mul_add, mul_assoc h (g' - g) (h' - h), hz, mul_zero, add_zero]

theorem det_tensor_perturbation {l : ι} {g h g' : Tensor (WardJet ι)}
    (gh : g * h = 1) (hδg : TensorSupportedAt l (g' - g)) :
    g'.det = g.det + g.det * (h * (g' - g)).trace := by
  let e := labelMonomial l
  let Δ := (g' - g).map (insertSlice l)
  have he : e * e = 0 := supportedAt_product_zero (labelMonomial_supported l) (labelMonomial_supported l)
  have hΔ : e • Δ = g' - g := Matrix.ext fun i j => factor_labelMonomial (hδg i j)
  have hh := det_perturbation e he g h Δ gh
  rw [hΔ] at hh
  rw [← hΔ, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  calc
    _ = (g + (g' - g)).det := by congr 1; abel
    _ = _ := by rw [hh]; ring

theorem volume_perturbation {l : ι} {g h g' : Tensor (WardJet ι)}
    {V V' half : WardJet ι} (hhalf : half + half = 1) (hV : IsUnit V)
    (gh : g * h = 1) (hv : V * V = -g.det) (hv' : V' * V' = -g'.det)
    (hg : TensorSupportedAt l (g' - g)) (hs : SupportedAt l (V' - V)) :
    V' - V = half * V * (h * (g' - g)).trace := by
  have hz := supportedAt_product_zero hs hs
  have he : V * (V' - V) + V * (V' - V) = V * V * (h * (g' - g)).trace := by
    have he : V * (V' - V) + V * (V' - V) = V' * V' - V * V := by
      linear_combination -hz
    rw [he, hv', hv, det_tensor_perturbation gh hg]
    ring
  apply hV.mul_left_cancel
  calc
    _ = (half + half) * (V * (V' - V)) := by rw [hhalf, one_mul]
    _ = half * (V * (V' - V) + V * (V' - V)) := by ring
    _ = _ := by rw [he]; ring

theorem density_expand {l : ι} {h h' T T' : Tensor (WardJet ι)} {V V' : WardJet ι}
    (hh : TensorSupportedAt l (h' - h)) (hT : TensorSupportedAt l (T' - T))
    (hV : SupportedAt l (V' - V)) :
    V' * contract h' T' - V * contract h T =
      (V' - V) * contract h T + V * contract (h' - h) T + V * contract h (T' - T) := by
  have hev : V' = V + (V' - V) := by abel
  have hih : h' = h + (h' - h) := by abel
  have hiT : T' = T + (T' - T) := by abel
  have hz := contract_tensorSupported_zero hh hT
  have hz₁ := supportedAt_product_zero hV (contract_tensorSupported_left hh T)
  have hz₂ := supportedAt_product_zero hV (contract_tensorSupported_right hT h)
  conv_lhs =>
    rw [hev, hih, hiT, contract_add_left, contract_add, contract_add, hz, add_zero]
  linear_combination hz₁ + hz₂

end WardJet
end QG.Scalar.Scattering
