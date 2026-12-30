import QG.Oscillator.Flights
import QG.Oscillator.Dynamics

/-! Mixed finite products with the successive domains of their unbounded letters. -/

noncomputable section

namespace QG.Oscillator

open ScalarModel

variable {H : Hilbert} {g s : ℕ} {hbar : ℝ}

inductive ProductLetter where
  | generator
  | time (ζ : {z : ℂ // 0 ≤ z.re})
  | displacement (z : Label)
  | field (z : Label)

def ProductLetter.bounded (B : Resolution g s) (R : ℝ) : ProductLetter → Prop
  | .generator => True
  | .time ζ => ‖ζ.val‖ ≤ R
  | .displacement z => ‖B.project z.1‖ + ‖B.project z.2‖ ≤ R
  | .field z => ‖B.project z.1‖ + ‖B.project z.2‖ ≤ R

def productStep (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g + s))
    (E : Spectrum H) : ProductLetter → H.E → H.E → Prop
  | .generator, x, y => Graph E.operator x y
  | .time ζ, x, y => flight E ζ x = y
  | .displacement z, x, y => disp hh B U z x = y
  | .field z, x, y => Graph (fields hh B U z).operator x y

/-- The tail acts first, so each unbounded letter is applied on its own domain. -/
def productGraph (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g + s))
    (E : Spectrum H) : List ProductLetter → H.E → H.E → Prop
  | [], x, y => x = y
  | l :: t, x, y => ∃ v, productGraph hh B U E t x v ∧ productStep hh B U E l v y

variable {hh : 0 < hbar} {B : Resolution g s} {U : H.E ≃ₗᵢ[ℂ] Osc (g + s)}
  {E : Spectrum H} {x y u v : H.E}

theorem productStep_unique {l : ProductLetter}
    (hx : productStep hh B U E l x y) (hy : productStep hh B U E l x v) : y = v := by
  cases l with
  | generator => exact Spectral.graphUnique hx hy
  | time ζ => exact Eq.trans (Eq.symm hx) hy
  | displacement z => exact Eq.trans (Eq.symm hx) hy
  | field z => exact Spectral.graphUnique hx hy

private theorem graph_add_inputs {T : PartialOp H} (hx : Graph T x y) (hu : Graph T u v) :
    Graph T (x + u) (y + v) :=
  Recognition.graphMem.mpr
    (T.graph.add_mem (Recognition.graphMem.mp hx) (Recognition.graphMem.mp hu))

private theorem graph_smul_input {T : PartialOp H} (c : ℂ) (hx : Graph T x y) :
    Graph T (c • x) (c • y) :=
  Recognition.graphMem.mpr (T.graph.smul_mem c (Recognition.graphMem.mp hx))

theorem productStep_add {l : ProductLetter}
    (hx : productStep hh B U E l x y) (hu : productStep hh B U E l u v) :
    productStep hh B U E l (x + u) (y + v) := by
  cases l with
  | generator => exact graph_add_inputs hx hu
  | time ζ =>
    simp only [productStep] at hx hu ⊢
    rw [map_add, hx, hu]
  | displacement z =>
    simp only [productStep] at hx hu ⊢
    rw [map_add, hx, hu]
  | field z => exact graph_add_inputs hx hu

theorem productStep_smul {l : ProductLetter} (c : ℂ) (hx : productStep hh B U E l x y) :
    productStep hh B U E l (c • x) (c • y) := by
  cases l with
  | generator => exact graph_smul_input c hx
  | time ζ =>
    simp only [productStep] at hx ⊢
    rw [map_smul, hx]
  | displacement z =>
    simp only [productStep] at hx ⊢
    rw [map_smul, hx]
  | field z => exact graph_smul_input c hx

theorem productGraph_unique {l : List ProductLetter}
    (hx : productGraph hh B U E l x y) (hy : productGraph hh B U E l x v) : y = v := by
  induction l generalizing y v with
  | nil => exact Eq.trans (Eq.symm hx) hy
  | cons a t ih =>
    obtain ⟨p, hp, hpy⟩ := hx
    obtain ⟨q, hq, hqv⟩ := hy
    cases ih hp hq
    exact productStep_unique hpy hqv

theorem productGraph_add {l : List ProductLetter}
    (hx : productGraph hh B U E l x y) (hu : productGraph hh B U E l u v) :
    productGraph hh B U E l (x + u) (y + v) := by
  induction l generalizing y v with
  | nil => exact congrArg₂ (· + ·) hx hu
  | cons a t ih =>
    obtain ⟨p, hp, hpy⟩ := hx
    obtain ⟨q, hq, hqv⟩ := hu
    exact ⟨p + q, ih hp hq, productStep_add hpy hqv⟩

theorem productGraph_smul {l : List ProductLetter} (c : ℂ) (hx : productGraph hh B U E l x y) :
    productGraph hh B U E l (c • x) (c • y) := by
  induction l generalizing y with
  | nil => exact congrArg (c • ·) hx
  | cons a t ih =>
    obtain ⟨p, hp, hpy⟩ := hx
    exact ⟨c • p, ih hp, productStep_smul c hpy⟩

/-- A uniform estimate on the difference of the two products after `P` gives a
continuous difference operator on the full carrier. -/
theorem exists_boundedProductDifference (E F : Spectrum H) (P : Op H) (l : List ProductLetter)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : H.E, ∃ y z,
      productGraph hh B U E l (P x) y ∧ productGraph hh B U F l (P x) z ∧
        ‖y - z‖ ≤ C * ‖x‖) :
    ∃ A : Op H, ‖A‖ ≤ C ∧ ∀ x : H.E, ∃ y z,
      productGraph hh B U E l (P x) y ∧ productGraph hh B U F l (P x) z ∧
        A x = y - z := by
  choose y z hy hz hbound using h
  let L : H.E →ₗ[ℂ] H.E :=
    { toFun := fun x => y x - z x
      map_add' := fun x u => by
        have hyadd := productGraph_unique (hy (x + u))
          (by simpa only [map_add] using productGraph_add (hy x) (hy u))
        have hzadd := productGraph_unique (hz (x + u))
          (by simpa only [map_add] using productGraph_add (hz x) (hz u))
        simp only [hyadd, hzadd]
        exact add_sub_add_comm _ _ _ _
      map_smul' := fun c x => by
        have hysmul := productGraph_unique (hy (c • x))
          (by simpa only [map_smul] using productGraph_smul c (hy x))
        have hzsmul := productGraph_unique (hz (c • x))
          (by simpa only [map_smul] using productGraph_smul c (hz x))
        simp only [RingHom.id_apply, hysmul, hzsmul, smul_sub] }
  let A : Op H := L.mkContinuous C hbound
  exact ⟨A, A.opNorm_le_bound hC hbound, fun x => ⟨y x, z x, hy x, hz x, rfl⟩⟩

end QG.Oscillator
