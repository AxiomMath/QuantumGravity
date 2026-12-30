import QG.Scalar.Integration.SlowRows.RegisteredSlowJoin
import QG.Scalar.Integration.SlowRows.RegisteredSlowMiddleDefect
import QG.Scalar.Integration.SlowRows.RegisteredSlowContactStable
import QG.Scalar.Scattering.Transport.FieldContactSupport
import QG.Scalar.Scattering.RadialRegistration

/-! The normalized slow contact gives both signed join rules on its total prefix. -/

noncomputable section

open Filter Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false

private theorem slowContact_join_pair {H : Hilbert} (S : Sectors H) (R m : ℕ) (Y : Op H)
    (F : H.E → H.E → ℂ) (hRead : ∀ w x : H.E, x ∈ orderedLow S m → ⟪w, Y x⟫_ℂ = F w x)
    (u v z : H.E) (hu : u ∈ orderedLow S m) (hv : v ∈ orderedLow S m)
    (hJoin : fieldAttach S R v u ∈ orderedLow S m) :
    ⟪z, fieldJoinError S R Y u v⟫_ℂ =
      F z (fieldAttach S R v u) - F ((fieldAttach S R v).adjoint z) u -
        F ((fieldAttach S R u).adjoint z) v := by
  rw [fieldJoinError, inner_sub_right, inner_sub_right,
    ← (fieldAttach S R v).adjoint_inner_left (Y u) z,
    ← (fieldAttach S R u).adjoint_inner_left (Y v) z,
    hRead _ _ hJoin, hRead _ _ hu, hRead _ _ hv]

set_option maxHeartbeats 450000 in
/-- The finite-count normalized contact and its adjoint obey the unprojected
binary join rule with arbitrary bounded duals. -/
theorem slow_contact_join (c : Constants) {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) (a d : WickVertexCubeLabel N)
    (k M : ℕ) (q j i : Fin (wickVertexCubeDimension l)) (L : ℕ) (X : Op (base c).H)
    (hRead :
      let T := slowMiddle (wickVertexCubeColumns C l completedSectors) k M q j i
      ∀ u v : (base c).H.E, ⟪u, X v⟫_ℂ =
        slowContactForm completedSectors c.hbar T C a d
          (particleCut completedSectors L u) (particleCut completedSectors L v)) :
    SlowJoinRule (base c) completedSectors L X ∧
      SlowJoinRule (base c) completedSectors L X.adjoint := by
  let S := completedSectors
  let T := slowMiddle (wickVertexCubeColumns C l S) k M q j i
  let Q := slowContactForm S c.hbar T C a d
  let QAdj (w y : (base c).H.E) := star (Q y w)
  have hF : (base c).F = S.fock c.hbar := rfl
  have hCount : ∀ n (u : (base c).H.E), orderedCount S n u = u →
      orderedCount S (n+3) (T u) = T u :=
    slowMiddle_orderedCount S (wickVertexCubeModes C l)
      (fun _ => C.amplitude _) (wickVertexCubeModes_pair C l) k M q j i
  have hBoth (r s R : ℕ) (hL : r+s+3 ≤ L) (hR : r+s+4 ≤ R)
      (u v z : ℝ → (base c).H.E)
      (hu : FieldFlightProduct (base c) S r u) (hv : FieldFlightProduct (base c) S s v)
      (hz : ∃ B : ℝ, ∀ t, ‖z t‖ ≤ B) :
      Tendsto (fun t => ⟪z t, fieldJoinError S R X (u t) (v t)⟫_ℂ) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun t => ⟪z t, fieldJoinError S R X.adjoint (u t) (v t)⟫_ℂ)
        (cocompact ℝ) (𝓝 0) := by
    have hStable (w y : (base c).H.E) (hLow : w ∈ orderedLow S (r+s) ∨ y ∈ orderedLow S (r+s)) :
        ⟪w, X y⟫_ℂ = Q w y := slow_contact_prefix_stable S c.hbar T X C a d hRead hL w y hLow
    have hAdj (w y : (base c).H.E) (hy : y ∈ orderedLow S (r+s)) :
        ⟪w, X.adjoint y⟫_ℂ = QAdj w y := by
      calc
        _ = ⟪X w, y⟫_ℂ := X.adjoint_inner_right _ _
        _ = star ⟪y, X w⟫_ℂ := (inner_conj_symm (𝕜 := ℂ) (X w) y).symm
        _ = _ := congrArg star (hStable y w (Or.inl hy))
    have hPair (Y : Op (base c).H) (F : (base c).H.E → (base c).H.E → ℂ)
        (hReadY : ∀ w x, x ∈ orderedLow S (r+s) → ⟪w, Y x⟫_ℂ = F w x) (t : ℝ) :
        ⟪z t, fieldJoinError S R Y (u t) (v t)⟫_ℂ =
          F (z t) (fieldAttach S R (v t) (u t)) -
            F ((fieldAttach S R (v t)).adjoint (z t)) (u t) -
            F ((fieldAttach S R (u t)).adjoint (z t)) (v t) :=
      slowContact_join_pair S R (r+s) Y F hReadY (u t) (v t) (z t)
        (orderedLow_mono S (by omega) (hu.low hF t))
        (orderedLow_mono S (by omega) (hv.low hF t))
        (orderedLow_mono S (by omega)
          (fieldAttach_low S (hv.low hF t) (hu.low hF t) (by omega : s+r ≤ R)))
    have hDefect := slow_middle_defect S C l a d k M q j i hR
    have hDispU : FieldDispersed S c.hbar r u := hu.dispersed hF
    have hDispV : FieldDispersed S c.hbar s v := hv.dispersed hF
    obtain ⟨hUp, hDown⟩ := slow_contact_tendsto S c.quantum.ne' C l a d T hCount hR
      hDefect hDispU hDispV hz
    exact ⟨hUp.congr (fun t => (hPair X Q (fun w y hy => hStable w y (Or.inr hy)) t).symm),
      hDown.congr (fun t => (hPair X.adjoint QAdj hAdj t).symm)⟩
  exact ⟨fun r s R hL hR u v z hu hv hz => (hBoth r s R hL hR u v z hu hv hz).1,
    fun r s R hL hR u v z hu hv hz => (hBoth r s R hL hR u v z hu hv hz).2⟩

end QG.Scalar.Integration.RegisteredSplitting
