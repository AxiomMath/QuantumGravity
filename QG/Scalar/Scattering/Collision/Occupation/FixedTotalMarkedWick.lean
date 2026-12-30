import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedForm
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedIntegrable
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryWick
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedCore
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalFiniteBlockForm

/-! The common-carrier Wick form of a marked block assembled from its three slots. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private spectatorActiveShell_shellAt from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuarticEntry
open private eventually_norm_sub_sum_bound from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticCoreLimit
open private ordinaryJacobian_cancel ordinaryWickFactor from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryWick

private abbrev MarkedSlots := Fin 3 → Spins 2 → Spins 3 → Shell 2 × Shell 3 → ℂ

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "μ[" n "]" => fixedTotalSpectatorMeasure 0 1 n (1,0)

private def markedWickTerm (K : MarkedSlots) (a : Fin 3) (n : ℕ)
    (u v : RestSum) (i : Spins 2) (j : Spins 3) (k : Spins n)
    (l : Spins (2+(0+n))) (r : Spins (2+(1+n))) (P : Four) (z : SpectatorShells 0 1 n) : ℂ :=
  conj (fixedTotalOccupationSumWave v (1+n) z.2 r) *
    fixedTotalMarkedCoeff (K a i j) n i j k l r P z *
    fixedTotalOccupationSumWave u (0+n) z.1 l

private theorem fixedTotalRestEntry_marked_expansion (M : BlockLaw) (K : MarkedSlots)
    (hsplit : ∀ p q i j, M 2 3 p q i j = ∑ a, K a i j (p,q))
    (n : ℕ) (u v : RestSum) (i : Spins 2) (j : Spins 3)
    (z : SpectatorShells 0 1 n) {P : Four} (hP : P ∈ futureCone) :
    ((invariantMass P ^ (2*(0+1+n)) : ℝ) : ℂ) *
      fixedTotalRestEntry M P hP 0 1 n u v i j z =
      ∑ k : Spins n, ∑ r : Spins (2+(1+n)), ∑ l : Spins (2+(0+n)), ∑ a : Fin 3,
        markedWickTerm K a n u v i j k l r P z := by
  let m := invariantMass P
  let jaco := ((m ^ (2*(0+1+n)) : ℝ) : ℂ)
  let U := (((m ^ (0+n))⁻¹ : ℝ) : ℂ)
  let V := (((m ^ (1+n))⁻¹ : ℝ) : ℂ)
  have hcancel : jaco * V * U = (m : ℂ) := by
    simpa only [jaco, V, U, m, Nat.zero_add, pow_one] using ordinaryJacobian_cancel hP 0 1 n
  change jaco * fixedTotalRestEntry _ _ _ _ _ _ _ _ _ _ _ = _
  simp only [fixedTotalRestEntry, fixedTotalRestWave, Finset.mul_sum, Pi.smul_apply, smul_eq_mul,
    map_mul, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro k _
  let κ (a : Fin 3) := K a i j
    (shellAt (spectatorActiveShell 0 n z.1) m P, shellAt (spectatorActiveShell 1 n z.2) m P)
  let fu (l : Spins (2+(0+n))) := fixedTotalSpinCoeff P z.1 l (appendSpins 0 n i k) *
    fixedTotalOccupationSumWave u (0+n) z.1 l
  let fv (r : Spins (2+(1+n))) := conj (fixedTotalSpinCoeff P z.2 r (appendSpins 1 n j k)) *
    conj (fixedTotalOccupationSumWave v (1+n) z.2 r)
  rw [fixedTotalShellEquiv_apply, fixedTotalShellEquiv_apply,
    spectatorActiveShell_shellAt, spectatorActiveShell_shellAt, hsplit]
  simp only [transport, map_sum, map_mul]
  change jaco * (V * (∑ r, fv r) * (∑ a, κ a) * (U * (∑ l, fu l))) = _
  calc
    _ = (jaco*V*U) * ((∑ r, fv r) * ((∑ l, fu l) * (∑ a, κ a))) := by ring
    _ = _ := by
      rw [hcancel, Finset.sum_mul]
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro a _
      unfold fv fu κ m markedWickTerm fixedTotalMarkedCoeff
      ring

private theorem integrable_markedWickTerm (K : MarkedSlots)
    (a : Fin 3) (n : ℕ) (u v : RestSum) (i : Spins 2) (j : Spins 3)
    (hK : Measurable (K a i j)) (hbound : FixedTotalMarkedSoftBound (K a i j) a)
    (k : Spins n) (l : Spins (2+(0+n))) (r : Spins (2+(1+n))) {P : Four} (hP : P ∈ futureCone) :
    Integrable (markedWickTerm K a n u v i j k l r P) (μ[n]) := by
  have hm := invariantMass_pos_of_future P hP
  obtain ⟨B,hB,h⟩ := hbound (invariantMass P) hm
  have hd := ae_fixedTotalMarkedCoeff_bound (K := K a i j) a n i j k l r hB
    (L := invariantMass P) (U := invariantMass P)
    (fun p q hp he hm hq R hR hL _ => h p q hp he hm hq R hR hL)
  exact integrable_fixedTotalMarkedCoeff (K a i j) hK a n i j k l r
    (u (0+n)) (v (1+n)) hP (mul_nonneg hm.le hB) (hd.mono fun _ hz => hz P hP le_rfl le_rfl)

private theorem fixedTotalLifted_marked_eq_restTerms (M : BlockLaw) (K : MarkedSlots)
    (hsplit : ∀ p q i j, M 2 3 p q i j = ∑ a, K a i j (p,q))
    (hK : ∀ a i j, Measurable (K a i j))
    (hbound : ∀ a i j, FixedTotalMarkedSoftBound (K a i j) a) (n : ℕ) (u v : RestSum) {P : Four} (hP : P ∈ futureCone) :
    fixedTotalLifted M P 0 1 n
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP u))
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v)) =
    ordinaryWickFactor 0 1 n *
      ∑ i : Spins 2, ∑ j : Spins 3, ∑ k : Spins n,
        ∑ r : Spins (2+(1+n)), ∑ l : Spins (2+(0+n)), ∑ a : Fin 3,
          ∫ z, markedWickTerm K a n u v i j k l r P z ∂μ[n] := by
  have hm (i : Spins 2) (j : Spins 3) :
      Measurable (fun z : Shell 2 × Shell 3 => M 2 3 z.1 z.2 i j) := by
    simp only [hsplit]
    exact Finset.measurable_sum _ fun a _ => hK a i j
  rw [fixedTotalLifted_eq_restEntry M P hP 0 1 n u v hm]
  let jaco := ((invariantMass P ^ (2*(0+1+n)) : ℝ) : ℂ)
  let d := ordinaryWickFactor 0 1 n
  let F (i j) := fixedTotalRestEntry M P hP 0 1 n u v i j
  change jaco * d * (∑ i, ∑ j, ∫ z, F i j z ∂μ[n]) = _
  have hf := fun (i : Spins 2) (j : Spins 3) (k : Spins n) (r : Spins (2+(1+n)))
      (l : Spins (2+(0+n))) (a : Fin 3) => integrable_markedWickTerm K a n u v i j (hK a i j) (hbound a i j) k l r hP
  calc
    _ = d * ∑ i, ∑ j, ∫ z, jaco * F i j z ∂μ[n] := by
      simp only [integral_const_mul, ← Finset.mul_sum]
      ring
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have he : (∫ z, jaco * F i j z ∂μ[n]) =
          ∫ z, ∑ k, ∑ r, ∑ l, ∑ a, markedWickTerm K a n u v i j k l r P z ∂μ[n] :=
        integral_congr_ae (Eventually.of_forall fun z =>
          fixedTotalRestEntry_marked_expansion M K hsplit n u v i j z hP)
      rw [he, integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun r _ =>
        integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hf i j k r l a)]
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun l _ =>
        integrable_finsetSum _ fun a _ => hf i j k r l a)]
      apply Finset.sum_congr rfl
      intro r _
      rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ fun a _ => hf i j k r l a)]
      exact Finset.sum_congr rfl fun l _ => integral_finsetSum _ fun a _ => hf i j k r l a

/-- Uniform form convergence in both orientations of a marked block at each
spectator count. -/
private theorem eventually_fixedTotalLifted_marked_formError {I : Type*} {f : Filter I}
    [f.IsCountablyGenerated] (M : BlockLaw) (hS : SymmetricBlocks M) (K : MarkedSlots)
    (hsplit : ∀ p q i j, M 2 3 p q i j = ∑ a, K a i j (p,q))
    (hK : ∀ a i j, Measurable (K a i j))
    (hbound : ∀ a i j, FixedTotalMarkedSoftBound (K a i j) a)
    (n : ℕ) {P : I → Four} {Q : Four} (hP : ∀ x, P x ∈ futureCone) (hQ : Q ∈ futureCone)
    (hPQ : Tendsto P f (𝓝 Q))
    (hcont : ∀ a i j k l r, ∀ᵐ z ∂μ[n],
      ContinuousAt (fun R => fixedTotalMarkedCoeff (K a i j) n i j k l r R z) Q)
    (u : RestSum) {η : ℝ} (hη : 0 < η) :
    let F (R : Four) (hR : R ∈ futureCone) (a b : ℕ) (v : RestSum) :=
      fixedTotalLifted M R a b n
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary R hR u))
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary R hR v))
    ∀ᶠ x in f, ∀ v : RestSum,
      ‖F (P x) (hP x) 0 1 v - F Q hQ 0 1 v‖ ≤ η * ‖v‖ ∧
      ‖F (P x) (hP x) 1 0 v - F Q hQ 1 0 v‖ ≤ η * ‖v‖ := by
  intro F
  let d := ordinaryWickFactor 0 1 n
  let J (rev : Bool) (R : Four) (v : RestSum) (i : Spins 2) (j : Spins 3) (k : Spins n)
      (r : Spins (2+(1+n))) (l : Spins (2+(0+n))) (a : Fin 3) :=
    if rev then conj (∫ z, markedWickTerm K a n v u i j k l r R z ∂μ[n])
    else ∫ z, markedWickTerm K a n u v i j k l r R z ∂μ[n]
  have hi (rev : Bool) (i : Spins 2) (j : Spins 3) (k : Spins n)
      (r : Spins (2+(1+n))) (l : Spins (2+(0+n))) (a : Fin 3) {δ : ℝ} (hδ : 0 < δ) :
      ∀ᶠ x in f, ∀ v : RestSum,
        ‖J rev (P x) v i j k r l a - J rev Q v i j k r l a‖ ≤ δ * ‖v‖ := by
    have hf := exists_fixedTotalMarkedCoeff_formError (K a i j) (hK a i j) a n i j k l r
      (hbound a i j) hP hQ hPQ (hcont a i j k l r)
    cases rev
    · obtain ⟨e,he,hb⟩ := hf.1 (u (0+n))
      filter_upwards [hb,he.eventually (Iio_mem_nhds hδ)] with x hx hex
      intro v
      have hp := integrable_markedWickTerm K a n u v i j (hK a i j) (hbound a i j) k l r (hP x)
      have hq := integrable_markedWickTerm K a n u v i j (hK a i j) (hbound a i j) k l r hQ
      have h := hx.2 (v (1+n))
      simp only [J, Bool.false_eq_true, ite_false]
      rw [← integral_sub hp hq]
      simp only [markedWickTerm, fixedTotalOccupationSumWave]
      simp only [mul_sub, sub_mul] at h
      exact h.trans ((mul_le_mul_of_nonneg_right hex.le (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          v (1+n)) hδ.le))
    · obtain ⟨e,he,hb⟩ := hf.2 (u (1+n))
      filter_upwards [hb,he.eventually (Iio_mem_nhds hδ)] with x hx hex
      intro v
      have hp := integrable_markedWickTerm K a n v u i j (hK a i j) (hbound a i j) k l r (hP x)
      have hq := integrable_markedWickTerm K a n v u i j (hK a i j) (hbound a i j) k l r hQ
      have h := hx.2 (v (0+n))
      have he' : (fun z => conj (markedWickTerm K a n v u i j k l r (P x) z -
          markedWickTerm K a n v u i j k l r Q z)) =
          fun z => conj (fixedTotalOccupationWave (v (0+n)) z.1 l) *
            conj (fixedTotalMarkedCoeff (K a i j) n i j k l r (P x) z -
              fixedTotalMarkedCoeff (K a i j) n i j k l r Q z) *
            fixedTotalOccupationWave (u (1+n)) z.2 r := by
        funext z
        simp only [markedWickTerm, fixedTotalOccupationSumWave, map_sub, map_mul, Complex.conj_conj]
        ring
      simp only [J, ite_true]
      rw [← map_sub (starRingEnd ℂ), ← integral_sub hp hq, ← integral_conj, he']
      exact h.trans ((mul_le_mul_of_nonneg_right hex.le (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          v (0+n)) hδ.le))
  let δ := η / (‖d‖+1)
  have hδ : 0 < δ := div_pos hη (by positivity)
  let S (rev : Bool) (R : Four) (v : RestSum) :=
    ∑ i, ∑ j, ∑ k, ∑ r, ∑ l, ∑ a, J rev R v i j k r l a
  have hs (rev : Bool) : ∀ᶠ x in f, ∀ v : RestSum,
      ‖S rev (P x) v - S rev Q v‖ ≤ δ * ‖v‖ := by
    refine eventually_norm_sub_sum_bound _ norm _ _ (fun i _ h₁ => ?_) norm_nonneg hδ
    refine eventually_norm_sub_sum_bound _ norm _ _ (fun j _ h₂ => ?_) norm_nonneg h₁
    refine eventually_norm_sub_sum_bound _ norm _ _ (fun k _ h₃ => ?_) norm_nonneg h₂
    refine eventually_norm_sub_sum_bound _ norm _ _ (fun r _ h₄ => ?_) norm_nonneg h₃
    refine eventually_norm_sub_sum_bound _ norm _ _ (fun l _ h₅ => ?_) norm_nonneg h₄
    exact eventually_norm_sub_sum_bound _ norm _ _ (fun a _ h₆ => hi rev i j k r l a h₆)
      norm_nonneg h₅
  have hforward (R : Four) (hR : R ∈ futureCone) (v : RestSum) :
      F R hR 0 1 v = d * S false R v := fixedTotalLifted_marked_eq_restTerms M K hsplit hK hbound n u v hR
  have hreverse (R : Four) (hR : R ∈ futureCone) (v : RestSum) :
      F R hR 1 0 v = d * S true R v := by
    unfold F
    rw [fixedTotalLifted_adjoint _ hS R 0 1 n _ _,
      fixedTotalLifted_marked_eq_restTerms M K hsplit hK hbound n v u hR]
    simp only [S, J, ite_true, map_mul, map_sum, ordinaryWickFactor, Complex.conj_ofReal, d]
  have hd : ‖d‖ * δ ≤ η := by
    calc
      _ ≤ (‖d‖+1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = η := by rw [mul_comm]; exact div_mul_cancel₀ η (by positivity)
  have hmul (s t : ℂ) (v : RestSum) (h : ‖s-t‖ ≤ δ * ‖v‖) :
      ‖d*s-d*t‖ ≤ η * ‖v‖ := by
    rw [← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  filter_upwards [hs false, hs true] with x hfalse htrue
  intro v
  rw [hforward _ (hP x), hforward _ hQ, hreverse _ (hP x), hreverse _ hQ]
  exact ⟨hmul _ _ v (hfalse v), hmul _ _ v (htrue v)⟩

open private fixedTotalLifted_marked_zero from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedCore

theorem eventually_fixedTotalMarkedCore_formError {I : Type*} {f : Filter I}
    [f.IsCountablyGenerated] (M : BlockLaw) (hM : FixedTotalMarkedSupport M)
    (hS : SymmetricBlocks M) (K : MarkedSlots)
    (hsplit : ∀ p q i j, M 2 3 p q i j = ∑ a, K a i j (p,q))
    (hK : ∀ a i j, Measurable (K a i j))
    (hbound : ∀ a i j, FixedTotalMarkedSoftBound (K a i j) a)
    {P : I → Four} {Q : Four} (hP : ∀ x, P x ∈ futureCone) (hQ : Q ∈ futureCone)
    (hPQ : Tendsto P f (𝓝 Q))
    (hcont : ∀ n a i j k l r, ∀ᵐ z ∂μ[n],
      ContinuousAt (fun R => fixedTotalMarkedCoeff (K a i j) n i j k l r R z) Q)
    (u : fixedTotalFiniteOccupations (1,0) unitOccupationTotal_future)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in f, ∀ v : fixedTotalFiniteOccupations (1,0) unitOccupationTotal_future,
      ‖fixedTotalOccupationCoreElement M
          (fixedTotalQuarticPhysicalCoreVector (P x) (hP x) u)
          (fixedTotalQuarticPhysicalCoreVector (P x) (hP x) v) -
        fixedTotalOccupationCoreElement M
          (fixedTotalQuarticPhysicalCoreVector Q hQ u)
          (fixedTotalQuarticPhysicalCoreVector Q hQ v)‖ ≤ η * ‖v.val‖ := by
  have hArity (a b : ℕ) (hb : 1 < b) : M (2+a) (2+b) = 0 := by
    exact hM a b (fun h => by have := congrArg Prod.snd h; simp at this; omega)
      (fun h => by have := congrArg Prod.snd h; simp at this; omega)
  refine eventually_fixedTotalFiniteArityCore_formError hP hQ (B := 1)
    (fun _ => hArity) hArity ?_ u hη
  intro a b n w δ hδ
  have hlim := eventually_fixedTotalLifted_marked_formError M hS K hsplit hK hbound n hP hQ hPQ
    (hcont n) w hδ
  by_cases h₁ : (a,b) = (0,1)
  · rcases Prod.mk.inj h₁ with ⟨rfl,rfl⟩
    exact hlim.mono fun _ hx v => (hx v).1
  by_cases h₂ : (a,b) = (1,0)
  · rcases Prod.mk.inj h₂ with ⟨rfl,rfl⟩
    exact hlim.mono fun _ hx v => (hx v).2
  exact Eventually.of_forall fun x v => by
    rw [fixedTotalLifted_marked_zero hM _ _ _ _ _ _ h₁ h₂,
      fixedTotalLifted_marked_zero hM _ _ _ _ _ _ h₁ h₂, sub_self, norm_zero]
    exact mul_nonneg hδ.le (norm_nonneg _)

end QG.Scalar.Scattering
