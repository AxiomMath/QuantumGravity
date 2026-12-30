import QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparableJet
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceEulerSlices

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000


open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

open private euler_multilinear_norm_le_coordinates euler_spatialDerivative_ofFn
  from QG.Scalar.Fields.Energy.Traces.PhysicalTraceEulerSlices

private theorem frame_jet_comp_contraction {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 1) {U : Set W} (hU : IsOpen U)
    {f : W → ℂ} (hf : ContDiffOn ℝ ∞ f U) {z : V} (hz : L z ∈ U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (f ∘ L) z‖ ≤ ‖iteratedFDeriv ℝ n f (L z)‖ := by
  have hPre := hU.preimage L.continuous
  have hz' : z ∈ L ⁻¹' U := hz
  rw [← iteratedFDerivWithin_of_isOpen n hPre hz',
    L.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hPre.uniqueDiffOn hz (by simp),
    iteratedFDerivWithin_of_isOpen n hU hz]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) ?_)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow] using
    pow_le_pow_left₀ (norm_nonneg L) hL n


theorem FlightFrameSeparable.bounds {F : E → Space3 → Space3 → ℂ} {G : Space3 → ℂ}
    (h : FlightFrameSeparable I F G) (hI : IsOpen I)
    {K : Set E} (hK : IsCompact K) (hKI : K ⊆ I)
    {A : Set Space3} (hA : IsCompact A) (hA₀ : (0:Space3) ∉ A) :
    ∃ T : ℕ → ℝ, (∀ n, 0 ≤ T n) ∧ ∀ t ∈ K, ∀ n x, ∀ k ∈ A,
      ‖iteratedFDeriv ℝ n (fun z : Space3 × Space3 => F t z.1 z.2) (x,k)‖ ≤ T n := by
  classical
  obtain ⟨ι, hι, p, c, a, hp, ha, hf, hg⟩ := h
  choose C hC hCoord using fun (j : ι) (l : List Axis) => (hp j).bounds hI hK hKI l
  let P (j : ι) (n : ℕ) := ‖Complex.ofRealCLM‖ * ∑ w : Fin n → Axis, C j (List.ofFn w)
  have hP (j : ι) (n : ℕ) : 0 ≤ P j n :=
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun w _ => hC j (List.ofFn w))
  have hSpace (j : ι) (t : E) (ht : t ∈ K) : ContDiff ℝ ∞ (p j t) :=
    contDiffOn_univ.mp ((hp j).smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x hx => show (t, x) ∈ I ×ˢ univ from ⟨hKI ht, hx⟩))
  have hSpaceBound (j : ι) (t : E) (ht : t ∈ K) (n : ℕ) (x : Space3) :
      ‖iteratedFDeriv ℝ n (Complex.ofRealCLM ∘ p j t) x‖ ≤ P j n := by
    refine (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (hSpace j t ht).contDiffAt
      (by simp)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (euler_multilinear_norm_le_coordinates _).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [← euler_spatialDerivative_ofFn (hSpace j t ht)]
    exact hCoord j (List.ofFn w) t ht x
  let U : Set Space3 := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hAU : A ⊆ U := by
    intro k hk
    change k ≠ 0
    rintro rfl
    exact hA₀ hk
  have hAngular (j : ι) (n : ℕ) :
      ∃ B ≥ (0 : ℝ), ∀ k ∈ A, ‖iteratedFDeriv ℝ n (a j) k‖ ≤ B := by
    have hc : ContinuousOn (iteratedFDeriv ℝ n (a j)) U :=
      ContinuousOn.continuousOn_iteratedFDeriv (ha j) hU (by simp)
    obtain ⟨B, hB⟩ := hA.exists_bound_of_continuousOn (hc.mono hAU)
    exact ⟨max 0 B, le_max_left _ _, fun k hk => (hB k hk).trans (le_max_right _ _)⟩
  choose B hB hAngularBound using hAngular
  let cost (j : ι) (n : ℕ) :=
    ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * P j m * B j (n - m)
  have hCost (j : ι) (n : ℕ) : 0 ≤ cost j n :=
    Finset.sum_nonneg fun m _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hP j m)) (hB j (n - m))
  refine ⟨fun n => ∑ j, cost j n, fun n => Finset.sum_nonneg fun j _ => hCost j n, ?_⟩
  intro t ht n x k hk
  let Lx := ContinuousLinearMap.fst ℝ Space3 Space3
  let Lk := ContinuousLinearMap.snd ℝ Space3 Space3
  let V := Lk ⁻¹' U
  have hV : IsOpen V := hU.preimage Lk.continuous
  have hz : (x, k) ∈ V := hAU hk
  let f₁ (j : ι) : Space3 × Space3 → ℂ := (Complex.ofRealCLM ∘ p j t) ∘ Lx
  let f₂ (j : ι) : Space3 × Space3 → ℂ := a j ∘ Lk
  have h₁ (j : ι) : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ p j t) :=
    Complex.ofRealCLM.contDiff.comp (hSpace j t ht)
  have h₁V (j : ι) : ContDiffOn ℝ ∞ (f₁ j) V :=
    ((h₁ j).comp_continuousLinearMap (g := Lx)).contDiffOn
  have h₂V (j : ι) : ContDiffOn ℝ ∞ (f₂ j) V := (ha j).comp_continuousLinearMap Lk
  have h₁B (j : ι) (m : ℕ) : ‖iteratedFDeriv ℝ m (f₁ j) (x, k)‖ ≤ P j m :=
    (frame_jet_comp_contraction Lx (ContinuousLinearMap.norm_fst_le ..) isOpen_univ
      (h₁ j).contDiffOn (mem_univ (Lx (x, k))) m).trans (hSpaceBound j t ht m x)
  have h₂B (j : ι) (m : ℕ) : ‖iteratedFDeriv ℝ m (f₂ j) (x, k)‖ ≤ B j m :=
    (frame_jet_comp_contraction Lk (ContinuousLinearMap.norm_snd_le ..) hU
      (ha j) hz m).trans (hAngularBound j m k hk)
  have hProd (j : ι) : ‖iteratedFDeriv ℝ n (fun z => f₁ j z * f₂ j z) (x, k)‖ ≤ cost j n := by
    have hMul := norm_iteratedFDerivWithin_mul_le (h₁V j) (h₂V j) hV.uniqueDiffOn hz
      (n := n) (by simp)
    simp only [iteratedFDerivWithin_of_isOpen _ hV hz] at hMul
    refine hMul.trans (Finset.sum_le_sum fun m _ => ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h₁B j m) (Nat.cast_nonneg _)) (h₂B j (n - m))
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hP j m))
  have he : (fun z : Space3 × Space3 => F t z.1 z.2) =ᶠ[𝓝 (x, k)]
      (fun z => ∑ j, f₁ j z * f₂ j z) :=
    mem_of_superset (hV.mem_nhds hz) fun z hz' => hf t (hKI ht) z.1 z.2 hz'
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_sum_apply (u := Finset.univ)
    (fun j _ => (((h₁V j).mul (h₂V j)).contDiffAt (hV.mem_nhds hz)).of_le (by simp))]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hProd j)

end QG.Scalar.Fields
