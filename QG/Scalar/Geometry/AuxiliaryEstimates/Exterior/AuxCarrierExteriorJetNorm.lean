import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorJet
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitial
import QG.Scalar.Geometry.Spacetime.GaugeCalculus
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Ordered coordinate jets and the Frechet norms on exterior spacetime balls. -/

noncomputable section
open Filter Set QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge

theorem exteriorD4Word_ofFn_eq_iteratedFDeriv {n : ℕ} {f : Function4}
    {O : Set Four} (hO : IsOpen O) (hf : ContDiffOn ℝ n f O)
    (L : Fin n → Index) {p : Four} (hp : p ∈ O) :
    exteriorD4Word (List.ofFn L) f p = iteratedFDeriv ℝ n f p (unit4 ∘ L) := by
  induction n generalizing p with
  | zero => simp [exteriorD4Word]
  | succ n ih =>
    rw [List.ofFn_succ,exteriorD4Word]
    have hLow : ContDiffOn ℝ n f O := hf.of_le (by exact_mod_cast (Nat.le_succ n))
    have he : exteriorD4Word (List.ofFn (fun i => L i.succ)) f =ᶠ[𝓝 p]
        fun q => iteratedFDeriv ℝ n f q (fun i => unit4 (L i.succ)) :=
      (show ∀ᶠ q in 𝓝 p, q ∈ O from hO.mem_nhds hp).mono fun q hq =>
        ih hLow (fun i => L i.succ) hq
    have hd : d4 (exteriorD4Word (List.ofFn (fun i => L i.succ)) f) (L 0) p =
        d4 (fun q => iteratedFDeriv ℝ n f q (fun i => unit4 (L i.succ))) (L 0) p :=
      (exteriorD4Word_eventuallyEq he [L 0]).eq_of_nhds
    rw [hd]
    have hAt := hf.contDiffAt (hO.mem_nhds hp)
    have hDerivative := hAt.differentiableAt_iteratedFDeriv (m := n) (by
      exact_mod_cast Nat.lt_succ_self n)
    simpa only [d4,Function.comp_apply,Fin.tail_def] using
      (hDerivative.iteratedFDeriv_succ_apply_left' (m := unit4 ∘ L)).symm

private theorem exterior_norm_unit4 (i : Index) : ‖unit4 i‖ = 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · norm_num [unit4,Prod.norm_def]
  · simp [unit4,Prod.norm_def,axis,EuclideanSpace.single,PiLp.norm_single]

theorem exteriorD4Word_norm_le {f : Function4} {O : Set Four} (hO : IsOpen O)
    (L : List Index) (hf : ContDiffOn ℝ (L.length : ℕ∞ω) f O) {p : Four} (hp : p ∈ O) :
    ‖exteriorD4Word L f p‖ ≤ ‖iteratedFDeriv ℝ L.length f p‖ := by
  nth_rw 1 [← List.ofFn_get L]
  rw [exteriorD4Word_ofFn_eq_iteratedFDeriv hO hf _ hp]
  simpa only [Function.comp_apply,exterior_norm_unit4,Finset.prod_const_one,mul_one] using
    (iteratedFDeriv ℝ L.length f p).le_opNorm (unit4 ∘ L.get)

private theorem exterior_norm_coord (p : Four) (i : Index) : ‖at4 p i‖ ≤ ‖p‖ := by
  refine Fin.cases (norm_fst_le p) (fun j => ?_) i
  exact (PiLp.norm_apply_le p.2 j).trans (norm_snd_le p)

theorem exterior_multilinear_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (F : Four [×n]→L[ℝ] V) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ d : Fin n → Index, ‖F (unit4 ∘ d)‖ ≤ B) :
    ‖F‖ ≤ (4 : ℝ)^n * B := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro z
  let a (i : Fin n) (j : Index) := at4 (z i) j
  have he : (fun i => ∑ j, a i j • unit4 j) = z := funext fun i => unit_expansion (z i)
  have hterms (d : Fin n → Index) : ‖F (fun i => a i (d i) • unit4 (d i))‖ ≤
      (∏ i, ‖z i‖) * B := by
    rw [F.map_smul_univ,norm_smul,norm_prod]
    exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => exterior_norm_coord (z i) (d i))) (h d) (norm_nonneg _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  calc
    ‖F z‖ = ‖∑ d : Fin n → Index, F (fun i => a i (d i) • unit4 (d i))‖ := by
      conv_lhs => rw [← he, F.map_sum]
    _ ≤ ∑ d : Fin n → Index, ‖F (fun i => a i (d i) • unit4 (d i))‖ := norm_sum_le _ _
    _ ≤ ∑ _d : Fin n → Index, (∏ i, ‖z i‖) * B :=
      Finset.sum_le_sum fun d _ => hterms d
    _ = (4 : ℝ)^n * B * ∏ i, ‖z i‖ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
        Nat.cast_ofNat,Index]
      ring

/-- The pointwise all-component bounds convert to the exact Fréchet
operator norm used in the analytic coefficient chain rule. -/
theorem exterior_configuration_iteratedFDeriv_le {Z : Development} {O : Set Four}
    {p : Four} (hO : IsOpen O) (hp : p ∈ O) (m : ℕ)
    (hF : ∀ j, ContDiffOn ℝ m (carrierField Z j) O) {B : ℝ} (hB : 0 ≤ B)
    (hJet : ∀ j (L : List Index), L.length = m → ‖exteriorD4Word L (carrierField Z j) p‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (fun q j => carrierField Z j q) p‖ ≤ (4 : ℝ)^m * B := by
  let f (q : Four) (j : ReducedComponent) := carrierField Z j q
  have hf : ContDiffAt ℝ m f p := contDiffAt_pi.mpr fun j => (hF j).contDiffAt (hO.mem_nhds hp)
  apply exterior_multilinear_norm_le _ hB
  intro d
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro j
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ReducedComponent => ℝ) j
  have hProj := P.iteratedFDeriv_comp_left hf (i := m) le_rfl
  have hEval : iteratedFDeriv ℝ m (carrierField Z j) p (unit4 ∘ d) =
      iteratedFDeriv ℝ m f p (unit4 ∘ d) j :=
    congrArg (fun f : Four [×m]→L[ℝ] ℝ => f (unit4 ∘ d)) hProj
  rw [← hEval, ← exteriorD4Word_ofFn_eq_iteratedFDeriv hO (hF j) d hp]
  exact hJet j (List.ofFn d) List.length_ofFn

end QG.Scalar.Geometry.AuxiliaryPrice
