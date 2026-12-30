import QG.Scalar.Scattering.Products.OrderedDivision

/-! Singleton and ordered-pair removal identities for vacuum-divided coefficients. -/

noncomputable section

open Finset
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel

variable {ι : Type} [LinearOrder ι] {H : Hilbert}

/-- Apply the response operators to the coefficients with the indicated marks removed. -/
def orderedResponse (D : ι → H.E →ₗ[ℂ] H.E) (B : ι → ι → H.E →ₗ[ℂ] H.E)
    (a : Finset ι → H.E) (A : Finset ι) : H.E :=
  ∑ i ∈ A, (D i (a (A.erase i)) +
    ∑ j ∈ A.filter (· < i), B j i (a ((A.erase i).erase j)))

private theorem sum_powerset_sum_erase_filter {E : Type*} [AddCommMonoid E]
    (A : Finset ι) (p : ι → Prop) [DecidablePred p] (f : ι → Finset ι → E) :
    (∑ T ∈ A.powerset, ∑ i ∈ (A \ T).filter p, f i T) =
      ∑ i ∈ A.filter p, ∑ T ∈ (A.erase i).powerset, f i T := by
  calc
    _ = ∑ T ∈ A.powerset, ∑ i ∈ A.filter p, if i ∉ T then f i T else 0 := by
      apply sum_congr rfl
      intro T _
      rw [← sum_filter]
      congr 1
      ext i
      simp only [mem_filter, mem_sdiff]
      tauto
    _ = ∑ i ∈ A.filter p, ∑ T ∈ A.powerset, if i ∉ T then f i T else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      congr 1
      ext T
      simp only [mem_filter, mem_powerset, subset_erase]

private theorem sum_powerset_sum_erase {E : Type*} [AddCommMonoid E]
    (A : Finset ι) (f : ι → Finset ι → E) :
    (∑ T ∈ A.powerset, ∑ i ∈ A \ T, f i T) =
      ∑ i ∈ A, ∑ T ∈ (A.erase i).powerset, f i T := by
  simpa only [filter_true] using sum_powerset_sum_erase_filter A (fun _ => True) f

private theorem filter_lt_erase (A : Finset ι) (i : ι) :
    (A.erase i).filter (· < i) = A.filter (· < i) := by
  rw [filter_erase, erase_eq_of_notMem]
  simp

private theorem sum_powerset_sum_erase_pair {E : Type*} [AddCommMonoid E]
    (A : Finset ι) (f : ι → ι → Finset ι → E) :
    (∑ T ∈ A.powerset, ∑ i ∈ A \ T, ∑ j ∈ (A \ T).filter (· < i), f i j T) =
      ∑ i ∈ A, ∑ j ∈ A.filter (· < i), ∑ T ∈ ((A.erase i).erase j).powerset, f i j T := by
  calc
    _ = ∑ i ∈ A, ∑ T ∈ (A.erase i).powerset, ∑ j ∈ (A \ T).filter (· < i), f i j T :=
      sum_powerset_sum_erase A (fun i T => ∑ j ∈ (A \ T).filter (· < i), f i j T)
    _ = _ := by
      apply sum_congr rfl
      intro i _
      simpa only [erase_sdiff_comm, filter_lt_erase] using
        sum_powerset_sum_erase_filter (A.erase i) (· < i) (f i)

private theorem orderedResponse_convolution
    (D : ι → H.E →ₗ[ℂ] H.E) (B : ι → ι → H.E →ₗ[ℂ] H.E)
    (c : Finset ι → ℂ) (b : Finset ι → H.E) (A : Finset ι) :
    (∑ T ∈ A.powerset, c T • orderedResponse D B b (A \ T)) =
      orderedResponse D B (fun S => ∑ T ∈ S.powerset, c T • b (S \ T)) A := by
  simp only [orderedResponse, Finset.smul_sum, smul_add, Finset.sum_add_distrib,
    map_sum, map_smul, ← erase_sdiff_comm]
  congr 1
  · exact sum_powerset_sum_erase A (fun i T => c T • D i (b (A.erase i \ T)))
  · exact sum_powerset_sum_erase_pair A
      (fun i j T => c T • B j i (b ((A.erase i).erase j \ T)))

/-- The same linear removal identity holds after division by the vacuum scalar series. -/
theorem orderedDivision_response
    (L : H.E →ₗ[ℂ] H.E) (D : ι → H.E →ₗ[ℂ] H.E) (B : ι → ι → H.E →ₗ[ℂ] H.E)
    {o : H.E} (ho : ⟪o, o⟫_ℂ = 1) {a b : Finset ι → H.E} (ha : a ∅ = o)
    (hb : ∀ A, (∑ T ∈ A.powerset, ⟪o, a T⟫_ℂ • b (A \ T)) = a A)
    (hRaw : ∀ A, L (a A) = orderedResponse D B a A) :
    ∀ A, L (b A) = orderedResponse D B b A := by
  let c (T : Finset ι) := ⟪o, a T⟫_ℂ
  have hc : c ∅ = 1 := by
    change ⟪o, a ∅⟫_ℂ = 1
    rw [ha, ho]
  have hConvolution (A : Finset ι) :
      (∑ T ∈ A.powerset, c T • L (b (A \ T))) =
        ∑ T ∈ A.powerset, c T • orderedResponse D B b (A \ T) := by
    calc
      _ = L (∑ T ∈ A.powerset, c T • b (A \ T)) := by simp only [map_sum, map_smul]
      _ = L (a A) := congrArg L (hb A)
      _ = orderedResponse D B a A := hRaw A
      _ = _ := by
        rw [orderedResponse_convolution D B c b A, show
          (fun S => ∑ T ∈ S.powerset, c T • b (S \ T)) = a from funext hb]
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have hEmpty : (∅ : Finset ι) ∈ A.powerset := empty_mem_powerset A
    have hEq := hConvolution A
    rw [← sum_erase_add _ _ hEmpty, ← sum_erase_add _ _ hEmpty] at hEq
    simp only [hc, sdiff_empty, one_smul] at hEq
    have hSum :
        (∑ T ∈ A.powerset.erase ∅, c T • L (b (A \ T))) =
          ∑ T ∈ A.powerset.erase ∅, c T • orderedResponse D B b (A \ T) := by
      apply sum_congr rfl
      intro T hT
      have hNonempty := nonempty_iff_ne_empty.mpr (mem_erase.mp hT).1
      exact congrArg (fun v => c T • v)
        (ih (A \ T) (sdiff_ssubset (mem_powerset.mp (mem_erase.mp hT).2) hNonempty))
    rw [hSum] at hEq
    exact add_left_cancel hEq

end QG.Scalar.Scattering
