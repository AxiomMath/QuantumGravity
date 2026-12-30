import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier

/-! Left quantization of the scalar grazing symbol and its higher-order words. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped Matrix InnerProductSpace SchwartzMap
open Finset

open private faceFlatComplexFourier_eq_grazing
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier

set_option autoImplicit false

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ

variable {κ : Type} [Fintype κ]

def pilotGrazingLeft (l : ℝ) (p v w X : Space3) (A B C : Mat) (d : ℂ) (z : Space3) : ℂ :=
  ((l^2 * ⟪p,v⟫_ℝ - l * ⟪w,X⟫_ℝ : ℝ) : ℂ) +
    (l:ℂ) * (∑ i, (v i:ℂ) * (z i:ℂ)) +
    (1/2 : ℂ) * (∑ i, ∑ j, A i j * ((X i:ℂ) * (X j:ℂ))) +
    (∑ i, ∑ j, B i j * ((X i:ℂ) * (z j:ℂ))) +
    (-Complex.I/2 * B.trace) +
    (1/2 : ℂ) * (∑ i, ∑ j, C i j * ((z i:ℂ) * (z j:ℂ))) + d

def pilotGrazingLeftHigher (l : ℝ) (X : Space3) (u v' : ℕ → κ → List (Fin 3))
    (D : ℕ → κ → ℂ) (k : ℕ) (z : Space3) : ℂ :=
  ∑ i ∈ range k, ((l⁻¹:ℝ):ℂ)^(i+1) * ∑ h,
    D i h * ((u i h).map (fun m => (X m:ℂ))).prod *
      ((v' i h).map (fun m => (z m:ℂ))).prod

private def grazingTemperateSymbols : Submodule ℂ (Space3 → ℂ) where
  carrier := {f | f.HasTemperateGrowth}
  zero_mem' := Function.HasTemperateGrowth.zero
  add_mem' hf hg := Function.HasTemperateGrowth.add hf hg
  smul_mem' c _ hf := (Function.HasTemperateGrowth.const c).smul hf

private def grazingWordSymbol (v : List (Fin 3)) : grazingTemperateSymbols :=
  ⟨fun z => (v.map (fun j => (z j : ℂ))).prod, by
    induction v with
    | nil => exact Function.HasTemperateGrowth.const 1
    | cons j v ih =>
      have hj : (fun z : Space3 => (z j : ℂ)).HasTemperateGrowth :=
        (Complex.ofRealCLM.comp (EuclideanSpace.proj j)).hasTemperateGrowth
      exact hj.fun_mul ih⟩

private theorem grazingWordSymbol_apply (v : List (Fin 3)) (z : Space3) :
    (grazingWordSymbol v : Space3 → ℂ) z = (v.map (fun j => (z j : ℂ))).prod := rfl

private def grazingQuantization (g : 𝓢(Space3, ℂ)) (X : Space3) :
    grazingTemperateSymbols →ₗ[ℂ] ℂ where
  toFun f :=
    faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ (f : Space3 → ℂ) (faceFlatComplexFourier g)) (-X)
  map_add' f h := by
    simp only [Submodule.coe_add, SchwartzMap.smulLeftCLM_add f.property h.property,
      add_apply, faceFlatComplexFourier_eq_grazing, map_add]
  map_smul' c f := by
    simp only [Submodule.coe_smul, SchwartzMap.smulLeftCLM_smul f.property,
      smul_apply, faceFlatComplexFourier_eq_grazing, map_smul, RingHom.id_apply]

private theorem grazingQuantization_word (g : 𝓢(Space3, ℂ)) (a : (Fin 3 → ℝ) → ℂ)
    (hg : ∀ x : Space3, g x = a (fun i => x i)) (X : Space3) (v : List (Fin 3)) :
    grazingQuantization g X (grazingWordSymbol v) =
      v.foldr pilotGrazingMomentum a (fun i => X i) :=
  (pilotGrazingFourier_word g a hg v).2 X

theorem pilotGrazingQuantized (g : 𝓢(Space3, ℂ)) (a : (Fin 3 → ℝ) → ℂ)
    (hg : ∀ x : Space3, g x = a (fun i => x i)) (l : ℝ) (p v w X : Space3)
    (A B C : Mat) (d : ℂ) (u v' : ℕ → κ → List (Fin 3)) (D : ℕ → κ → ℂ) (k : ℕ) :
    let x := fun i => X i
    let R := fun z => pilotGrazingLeft l p v w X A B C d z + pilotGrazingLeftHigher l X u v' D k z
    Function.HasTemperateGrowth R ∧ ∀ (F : Space3 → ℂ), Function.HasTemperateGrowth F →
      faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ (fun z => R z + F z)
        (faceFlatComplexFourier g)) (-X) =
      (((l^2 * ⟪p,v⟫_ℝ - l * ⟪w,X⟫_ℝ : ℝ) : ℂ) * a x) +
        (l:ℂ) * (∑ i, (v i:ℂ) * pilotGrazingMomentum i a x) +
        (pilotGrazingWeyl A B C a x + d * a x) +
        (∑ i ∈ range k, ((l⁻¹:ℝ):ℂ)^(i+1) * ∑ h, D i h *
          ((u i h).map (fun m => (x m:ℂ))).prod * (v' i h).foldr pilotGrazingMomentum a x) +
        faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ F (faceFlatComplexFourier g)) (-X) := by
  let P : grazingTemperateSymbols :=
    ((l^2 * ⟪p,v⟫_ℝ - l * ⟪w,X⟫_ℝ : ℝ) : ℂ) • grazingWordSymbol [] +
      (l : ℂ) • (∑ i, (v i : ℂ) • grazingWordSymbol [i]) +
      (1/2 : ℂ) • (∑ i, ∑ j, (A i j * ((X i : ℂ) * (X j : ℂ))) • grazingWordSymbol []) +
      (∑ i, ∑ j, (B i j * (X i : ℂ)) • grazingWordSymbol [j]) +
      (-Complex.I/2 * B.trace) • grazingWordSymbol [] +
      (1/2 : ℂ) • (∑ i, ∑ j, C i j • grazingWordSymbol [i, j]) +
      d • grazingWordSymbol []
  let H : grazingTemperateSymbols :=
    ∑ i ∈ range k, ((l⁻¹ : ℝ) : ℂ)^(i+1) • ∑ h,
      (D i h * ((u i h).map (fun m => (X m : ℂ))).prod) • grazingWordSymbol (v' i h)
  have hR : ((P + H : grazingTemperateSymbols) : Space3 → ℂ) =
      fun z => pilotGrazingLeft l p v w X A B C d z + pilotGrazingLeftHigher l X u v' D k z := by
    funext z
    simp only [P, H, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, Pi.add_apply,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul, grazingWordSymbol_apply, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc, pilotGrazingLeft,
      pilotGrazingLeftHigher]
  dsimp only
  refine ⟨?_, fun F hF => ?_⟩
  · rw [← hR]
    exact (P + H).property
  let E : grazingTemperateSymbols := ⟨F, hF⟩
  have hTotal : ((P + H + E : grazingTemperateSymbols) : Space3 → ℂ) =
      fun z => pilotGrazingLeft l p v w X A B C d z + pilotGrazingLeftHigher l X u v' D k z + F z := by
    rw [Submodule.coe_add, hR]
    rfl
  rw [← hTotal]
  change grazingQuantization g X (P + H + E) = _
  have hE : grazingQuantization g X E =
      faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ F (faceFlatComplexFourier g)) (-X) := rfl
  simp only [P, H, map_add, map_smul, map_sum, grazingQuantization_word g a hg X, hE,
    List.foldr_nil, List.foldr_cons, smul_eq_mul, pilotGrazingWeyl, mul_assoc]
  ring

end QG.Scalar.Measurements.Stations
