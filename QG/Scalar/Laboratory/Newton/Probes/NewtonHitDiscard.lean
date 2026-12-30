import QG.Scalar.Laboratory.Newton.Probes.NewtonHitOccupation
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitPolynomial
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSquare

/-! The degree bound along coherent scalings identifies the high selected
occupation modulo a closed subspace. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition

open private hit_selected_q hit_cut_commutes from QG.Scalar.Laboratory.Newton.Probes.NewtonHitOccupation

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem hit_polynomial_coefficients (M : Submodule ℂ E) (hM : IsClosed (M : Set E))
    (n : ℕ) (c : ℕ → E) (h : ∀ z : ℂ, (∑ j ∈ Finset.range n, z^j • c j) ∈ M) :
    ∀ j < n, c j ∈ M := by
  induction n generalizing c with
  | zero => omega
  | succ n ih =>
    have hEval (z : ℂ) : (∑ j ∈ Finset.range (n+1), z^j • c j) =
        z • (∑ j ∈ Finset.range n, z^j • c (j+1)) + c 0 := by
      rw [Finset.sum_range_succ', Finset.smul_sum, pow_zero, one_smul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [pow_succ', mul_smul]
    have hc : c 0 ∈ M := by simpa only [hEval,zero_smul,zero_add] using h 0
    let P (z : ℂ) := ∑ j ∈ Finset.range n, z^j • c (j+1)
    have hP : Continuous P := by unfold P; fun_prop
    have hAll (z : ℂ) : P z ∈ M := by
      have hs : ({0}ᶜ : Set ℂ) ⊆ P ⁻¹' (M : Set E) := by
        intro u hu
        have hu' : u ≠ 0 := hu
        have hmul : u • P u ∈ M := by
          have hh := M.sub_mem (h u) hc
          simpa only [hEval,add_sub_cancel_right] using hh
        change P u ∈ M
        simpa only [← mul_smul, inv_mul_cancel₀ hu', one_smul] using M.smul_mem u⁻¹ hmul
      exact closure_minimal hs (hM.preimage hP) (dense_compl_singleton (0 : ℂ) z)
    intro j hj
    cases j with
    | zero => exact hc
    | succ j => exact ih (fun i => c (i+1)) hAll j (Nat.lt_of_succ_lt_succ hj)

/-- If a map factors through a total count cut and has degree at most `k`
modulo a closed subspace on every coherent scaling, its entire selected
occupation tail maps into that subspace. -/
theorem newton_hit_discard_occupation {d : ℕ} (e : Fin d → Amp)
    (he : ∀ i, Amplitude (e i)) (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (A : completedHilbert.E →L[ℂ] E) (M : Submodule ℂ E) (hM : IsClosed (M : Set E))
    (k n : ℕ) (hA : A.comp (newtonHitQ n) = A)
    (hPoly : ∀ (b : Fin d →₀ ℂ) (r : QG.Scalar.Microscopic.RemainderAmplitude e), ∃ f : Fin (k+1) → E,
      ∀ z : ℂ, A (QG.Scalar.Microscopic.physicalCoherent e completedSectors (z • b,r)) -
        ∑ j, z^(j.val) • f j ∈ M) :
    ∀ v, A ((1 - newton_hit_occupation_cut completedSectors e he ho k) v) ∈ M := by
  let S := completedSectors
  let R j := newton_hit_occupation_cut S e he ho j
  let p := max n k
  have hnp : n ≤ p := le_max_left _ _
  have hkp : k ≤ p := le_max_right _ _
  have hQ : newtonHitQ n * R p = newtonHitQ n := by
    calc
      _ = (newtonHitQ n * newtonHitQ p) * R p := by rw [(newtonHitQ_mul hnp).1]
      _ = newtonHitQ n := by
        rw [mul_assoc, ← (hit_cut_commutes e he ho p p).eq, hit_selected_q, (newtonHitQ_mul hnp).1]
  have hAR (v : completedHilbert.E) : A (R p v) = A v := by
    have hAv (w : completedHilbert.E) : A (newtonHitQ n w) = A w := DFunLike.congr_fun hA w
    calc
      _ = A (newtonHitQ n (R p v)) := (hAv _).symm
      _ = A (newtonHitQ n v) := congrArg A (DFunLike.congr_fun hQ v)
      _ = _ := hAv v
  let T := A.comp (1 - R k)
  have hPre : IsClosed ((M.comap T.toLinearMap : Submodule ℂ completedHilbert.E) : Set completedHilbert.E) :=
    hM.preimage T.continuous
  have hSpan : Submodule.span ℂ (range (QG.Scalar.Microscopic.physicalCoherent e S)) ≤ M.comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨b,r⟩,rfl⟩
    obtain ⟨f,hf⟩ := hPoly b r
    let g (j : ℕ) : E := if hj : j < k+1 then f ⟨j,hj⟩ else 0
    let c (j : ℕ) := A (newtonHitOccupationDegree S e he ho j b r)
    have hRange : Finset.range (k+1) ⊆ Finset.range (p+1) := Finset.range_mono (Nat.succ_le_succ hkp)
    have hSmall (z : ℂ) : (∑ j : Fin (k+1), z^(j.val) • f j) =
        ∑ j ∈ Finset.range (p+1), z^j • g j := by
      calc
        _ = ∑ j ∈ Finset.range (k+1), z^j • g j := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun j _ => by rw [show g j.val = f j from dite_eq_left j.isLt]
        _ = _ := Finset.sum_subset hRange fun j _ hj => by
          rw [show g j = 0 from dite_eq_right (fun h => hj (Finset.mem_range.mpr h)),smul_zero]
    have hLarge (z : ℂ) : A (QG.Scalar.Microscopic.physicalCoherent e S (z • b,r)) =
        ∑ j ∈ Finset.range (p+1), z^j • c j := by
      rw [← hAR (QG.Scalar.Microscopic.physicalCoherent e S (z • b,r)),
        newton_hit_occupation_cut_coherent_scale, map_sum]
      exact Finset.sum_congr rfl fun _ _ => A.map_smul _ _
    have hCoeff (j : ℕ) (hj : j < p+1) : c j - g j ∈ M := by
      apply hit_polynomial_coefficients M hM (p+1) (fun j => c j - g j) _ j hj
      intro z
      simp only [smul_sub,Finset.sum_sub_distrib]
      rw [← hLarge z, ← hSmall z]
      exact hf z
    have hCut : A (R k (QG.Scalar.Microscopic.physicalCoherent e S (b,r))) = ∑ j ∈ Finset.range (k+1), c j := by
      have h := congrArg A (newton_hit_occupation_cut_coherent_scale S e he ho k b r 1)
      simpa only [one_smul,one_pow,map_sum,R,c] using h
    have hAtOne : A (QG.Scalar.Microscopic.physicalCoherent e S (b,r)) = ∑ j ∈ Finset.range (p+1), c j := by
      simpa only [one_smul,one_pow] using hLarge 1
    change A (QG.Scalar.Microscopic.physicalCoherent e S (b,r) - R k (QG.Scalar.Microscopic.physicalCoherent e S (b,r))) ∈ M
    rw [map_sub, hAtOne, hCut, ← Finset.sum_sdiff hRange, add_sub_cancel_right]
    apply M.sum_mem
    intro j hj
    obtain ⟨hjP,hjK⟩ := Finset.mem_sdiff.mp hj
    have hgj : g j = 0 := dite_eq_right (fun h => hjK (Finset.mem_range.mpr h))
    simpa only [hgj,sub_zero] using hCoeff j (Finset.mem_range.mp hjP)
  intro v
  exact closure_minimal hSpan hPre ((totalSpan _).mp (QG.Scalar.Microscopic.physicalCoherent_total e he S) v)

end QG.Scalar.Laboratory
