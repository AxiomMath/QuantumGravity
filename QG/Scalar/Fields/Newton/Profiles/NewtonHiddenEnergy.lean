import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenCore
import QG.Scalar.Scattering.Collision.Generators.CoreDense

/-! Removing the common energy cutoff in the exact-count spectator test. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open QG.Canonical.BodyPlacement (Supported)
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {V : Set Space3}

private def energyCut (x : Realized c) (D : ℝ) (v : x.H.E) : x.H.E :=
  x.F.energy.P (Iic D) v

private theorem number_fixed_iff {S : Set ℝ} (hS : MeasurableSet S) (v : x.H.E) :
    x.F.number.P S v = v ↔ Supported x v (fun m _ _ => (m : ℝ) ∈ S) := by
  classical
  constructor
  · intro h m
    filter_upwards [x.F.count S hS m v] with p hp σ hnz
    rw [h] at hp
    by_contra hm
    exact hnz (congrFun (hp.trans (ite_eq_right hm)) σ)
  · intro h
    apply wave_extensionality x.F
    intro m
    filter_upwards [x.F.count S hS m v, h m] with p hp hs
    by_cases hm : (m : ℝ) ∈ S
    · exact hp.trans (ite_eq_left hm)
    · rw [hp, ite_eq_right hm]
      funext σ
      exact (not_ne_iff.mp (fun hnz => hm (hs σ hnz))).symm

private theorem energyCut_support {v : x.H.E} (D : ℝ) {A : ∀ m, Shell m → Spins m → Prop}
    (hA : Supported x v A) :
    Supported x (energyCut x D v) (fun m p σ => A m p σ ∧ (freeTotal c.hbar p).1 ≤ D) := by
  classical
  unfold energyCut
  rw [x.F.totalEnergy _ measurableSet_Iic]
  intro m
  filter_upwards [x.F.particles _ (measurable_fst measurableSet_Iic) m v, hA m]
    with p hp hs σ hnz
  by_cases hD : (freeTotal c.hbar p).1 ≤ D
  · have he : freeTotal c.hbar p ∈ Prod.fst ⁻¹' Iic D := hD
    rw [hp, ite_eq_left he] at hnz
    exact ⟨hs σ hnz, hD⟩
  · have he : freeTotal c.hbar p ∉ Prod.fst ⁻¹' Iic D := hD
    rw [hp, ite_eq_right he] at hnz
    exact (hnz rfl).elim

private theorem energyCut_region (D : ℝ) {v : x.H.E} (hv : InRegion x V v) :
    InRegion x V (energyCut x D v) :=
  fun m => (energyCut_support D hv m).mono fun _ hp σ hnz => (hp σ hnz).1

private theorem energyCut_bounded {D E : ℝ} (hDE : D ≤ E) (v : x.H.E) :
    boundedEnergy x E (energyCut x D v) := by
  have h := x.F.energy.inter (Iic E) (Iic D) measurableSet_Iic measurableSet_Iic
  rw [inter_eq_right.mpr (Iic_subset_Iic.mpr hDE)] at h
  simpa only [energyCut, boundedEnergy, mul_apply_eq_comp] using (DFunLike.congr_fun h v).symm

private theorem boundedEnergy_of_support {v : x.H.E} {D : ℝ} {A : ℕ → Prop}
    (h : Supported x v (fun m p _ => A m ∧ (freeTotal c.hbar p).1 ≤ D)) :
    boundedEnergy x D v := by
  apply (boundedEnergy_iff D v).mpr
  intro m
  refine (h m).mono fun p hp hD => ?_
  funext σ
  exact not_ne_iff.mp fun hnz => (not_le_of_gt hD) (hp σ hnz).2

private theorem join_support_add (hV : MeasurableSet V) {v w : x.H.E}
    (hv : InRegion x Vᶜ v) (hw : InRegion x V w) {D E : ℝ} {A B C : ℕ → Prop}
    (hA : Supported x v (fun m p _ => A m ∧ (freeTotal c.hbar p).1 ≤ D))
    (hB : Supported x w (fun m p _ => B m ∧ (freeTotal c.hbar p).1 ≤ E))
    (hC : ∀ a b, A a → B b → C (a + b)) :
    Supported x (join hV hv hw) (fun m p _ => C m ∧ (freeTotal c.hbar p).1 ≤ D + E) := by
  intro m
  refine (join_support hV hv hw hA hB m).mono fun p hp σ hnz => ?_
  obtain ⟨a, b, e, ⟨ha, hD⟩, ⟨hb, hE⟩⟩ := hp σ hnz
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  refine ⟨hcard ▸ hC a b ha hb, ?_⟩
  simp only [freeTotal, Prod.fst_sum] at hD hE ⊢
  rw [← e.sum_comp, Fintype.sum_sum_type]
  exact add_le_add hD hE

private theorem join_tendsto (hV : MeasurableSet V) {u v : x.H.E} {U W : ℕ → x.H.E}
    (hu : InRegion x Vᶜ u) (hv : InRegion x V v)
    (hU : ∀ d, InRegion x Vᶜ (U d)) (hW : ∀ d, InRegion x V (W d))
    (hUt : Tendsto U atTop (𝓝 u)) (hWt : Tendsto W atTop (𝓝 v)) :
    Tendsto (fun d => join hV (hU d) (hW d)) atTop (𝓝 (join hV hu hv)) := by
  have hdist (d : ℕ) : dist (join hV (hU d) (hW d)) (join hV hu hv) =
      Real.sqrt ((⟪U d, U d⟫_ℂ * ⟪W d, W d⟫_ℂ - ⟪u, U d⟫_ℂ * ⟪v, W d⟫_ℂ -
        (⟪U d, u⟫_ℂ * ⟪W d, v⟫_ℂ - ⟪u, u⟫_ℂ * ⟪v, v⟫_ℂ)).re) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ)]
    simp only [inner_sub_left, inner_sub_right, join_inner]
    rfl
  have h₁ := (hUt.inner (𝕜 := ℂ) hUt).mul (hWt.inner (𝕜 := ℂ) hWt)
  have h₂ := (hUt.inner (𝕜 := ℂ) (tendsto_const_nhds (x := u))).mul
    (hWt.inner (𝕜 := ℂ) (tendsto_const_nhds (x := v)))
  have h₃ := ((tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) hUt).mul
    ((tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) hWt)
  have ht := (h₁.sub h₃).sub (h₂.sub (tendsto_const_nhds (x := ⟪u,u⟫_ℂ * ⟪v,v⟫_ℂ)))
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [hdist]
  simpa only [Function.comp_apply, sub_self, Complex.zero_re, Real.sqrt_zero] using
    ((Complex.continuous_re.tendsto _).comp ht).sqrt

/-- A common increasing energy cutoff recovers the pairing at exact exterior counts. -/
theorem NewtonHiddenCore.exact_count {hV : MeasurableSet V} {n : ℕ} {T : Op completedHilbert}
    (h : NewtonHiddenCore c hV n T) : NewtonHiddenExact c hV n T := by
  intro u v w z hu hv hw hz k l huk hwl hln hzc
  let x := base c
  let cut := fun (s : x.H.E) (d : ℕ) => energyCut x (d : ℝ) s
  have hu' (d : ℕ) := energyCut_region (d : ℝ) hu
  have hv' (d : ℕ) := energyCut_region (d : ℝ) hv
  have hw' (d : ℕ) := energyCut_region (d : ℝ) hw
  have hz' (d : ℕ) := energyCut_region (d : ℝ) hz
  have huT : Tendsto (cut u) atTop (𝓝 u) := spectrum_Iic_tendsto x.F.energy u
  have hvT : Tendsto (cut v) atTop (𝓝 v) := spectrum_Iic_tendsto x.F.energy v
  have hwT : Tendsto (cut w) atTop (𝓝 w) := spectrum_Iic_tendsto x.F.energy w
  have hzT : Tendsto (cut z) atTop (𝓝 z) := spectrum_Iic_tendsto x.F.energy z
  have hLeft := join_tendsto hV hu hv hu' hv' huT hvT
  have hRight := join_tendsto hV hw hz hw' hz' hwT hzT
  have hLT := hLeft.inner (𝕜 := ℂ) ((T.continuous.tendsto _).comp hRight)
  have hRT := (huT.inner (𝕜 := ℂ) hwT).mul
    (hvT.inner (𝕜 := ℂ) ((T.continuous.tendsto _).comp hzT))
  apply tendsto_nhds_unique hLT
  refine hRT.congr fun d => ?_
  let D : ℝ := d
  have hD : 0 ≤ D := Nat.cast_nonneg d
  have hDE : D ≤ D + D := le_add_of_nonneg_right hD
  have huN := (number_fixed_iff (measurableSet_singleton (k : ℝ)) u).mp huk
  have hwN : Supported x w (fun m _ _ => m = l) := by
    simpa only [mem_singleton_iff, Nat.cast_inj] using
      (number_fixed_iff (measurableSet_singleton (l : ℝ)) w).mp hwl
  have hzN : Supported x z (fun m _ _ => m ≤ n - l) := by
    simpa only [mem_Iic, Nat.cast_le] using
      (number_fixed_iff (measurableSet_Iic (a := (↑(n - l) : ℝ))) z).mp hzc
  have hfree (s : x.H.E) :
      Supported x (cut s d) (fun _ p _ => True ∧ (freeTotal c.hbar p).1 ≤ D) :=
    energyCut_support D (fun _ => ae_of_all _ fun _ _ _ => trivial)
  have hwB := energyCut_support D hwN
  have hzB := energyCut_support D hzN
  have hL := join_support_add hV (hu' d) (hv' d) (hfree u) (hfree v)
    (C := fun _ => True) (fun _ _ _ _ => trivial)
  have hR := join_support_add hV (hw' d) (hz' d) hwB hzB
    (C := fun m => m ≤ n) (fun a b ha hb => by omega)
  have huK : x.F.number.P {(k : ℝ)} (cut u d) = cut u d :=
    (number_fixed_iff (measurableSet_singleton _) _).mpr fun m =>
      (energyCut_support D huN m).mono fun _ hp σ hnz => (hp σ hnz).1
  have hwK : x.F.number.P {(l : ℝ)} (cut w d) = cut w d :=
    (number_fixed_iff (measurableSet_singleton _) _).mpr fun m =>
      (hwB m).mono fun _ hp σ hnz => by
        simpa only [mem_singleton_iff, Nat.cast_inj] using (hp σ hnz).1
  have hzC : finiteCount x n (cut z d) :=
    (number_fixed_iff measurableSet_Iic _).mpr fun m =>
      (hzB m).mono fun _ hp σ hnz => by
        change (m : ℝ) ≤ (n : ℝ)
        exact Nat.cast_le.mpr ((hp σ hnz).1.trans (Nat.sub_le n l))
  have hRC : finiteCount x n (join hV (hw' d) (hz' d)) :=
    (number_fixed_iff measurableSet_Iic _).mpr fun m =>
      (hR m).mono fun _ hp σ hnz => by
        change (m : ℝ) ≤ (n : ℝ)
        exact Nat.cast_le.mpr (hp σ hnz).1
  exact (h (D + D) (add_nonneg hD hD) (hu' d) (hv' d) (hw' d) (hz' d)
    huK hwK hzC hRC (energyCut_bounded hDE v) (energyCut_bounded hDE z)
    (boundedEnergy_of_support hL) (boundedEnergy_of_support hR)).symm

end QG.Scalar.Fields
