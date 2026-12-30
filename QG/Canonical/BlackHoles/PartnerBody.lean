import QG.Canonical.BlackHoles.BodyPlacement
import QG.Canonical.BlackHoles.PartnerFrame

/-! Volume V · The stored partner is an independent coherent factor of the physical large
body. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace ENNReal

namespace QG.Canonical.PartnerBody

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw

variable {c : Constants} {b : Radius} {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3}

/-- In the character basis the second sign is scalar-number parity. -/
def scalarCount {D : PartnerFrame.Data s μ} (a : D.Index) : ℕ :=
  if a.2.2 then 7 else 6

structure Data (x : Realized c) (p : Body.Calibration b) (d : Mesh s)
    (D : PartnerFrame.Data s μ) (τ C : ℝ)
    (base : ∀ m, Fin (dimension d m) → x.H.E)
    (large : ∀ m, 0 < m → threshold s < mass s m →
      BodyPlacement.Large x p s d.partner (mass s m) τ C (base m)) where
  axis : ∀ m, Fin (dimension d m) → D.Index → x.H.E
  partner : ℕ → D.Index → x.H.E
  slice : D.Index
  fixedSlice : ∀ m j, axis m j slice = base m j
  basis : ∀ m, 0 < m → threshold s < mass s m →
    ∀ n, 0 < n → threshold s < mass s n →
    ∀ j k a a', ⟪axis m j a, axis n k a'⟫_ℂ =
      if (m, j.val, a) = (n, k.val, a') then 1 else 0
  carries : ∀ m, 0 < m → threshold s < mass s m → PartnerFrame.Carries D x (partner m)
  stored : ∀ m, 0 < m → threshold s < mass s m →
    ∀ a, BodyPlacement.Partner x s d.partner (mass s m) τ C (partner m a)
  sectors : ∀ m, 0 < m → threshold s < mass s m →
    ∀ a, BodyPlacement.Supported x (partner m a) (fun n _ _ => n = scalarCount a)
  whole : ∀ m, 0 < m → threshold s < mass s m →
    ∀ j a, BodyPlacement.Whole x s d.partner (mass s m) τ C (axis m j a)
  support : ∀ m, 0 < m → threshold s < mass s m →
    ∀ j a, BodyPlacement.Supported x (axis m j a) (fun n k σ =>
      incomingShell (c := c) p s (mass s m) τ C n k σ ∧
        (BodyPlacement.bandLegs c k (BodyPlacement.partnerBand s C)).card = scalarCount a)
  product : ∀ m (hm : 0 < m) (high : threshold s < mass s m), ∀ j a,
    BodyPlacement.Product x (axis m j a) ((large m hm high).filling j)
      (large m hm high).hard (partner m a)

variable {x : Realized c} {p : Body.Calibration b} {d : Mesh s}
  {D : PartnerFrame.Data s μ} {τ C : ℝ} {base : ∀ m, Fin (dimension d m) → x.H.E}
  {large : ∀ m, 0 < m → threshold s < mass s m →
    BodyPlacement.Large x p s d.partner (mass s m) τ C (base m)}

/-- Apply the same translated interior graph test to the entire active
multiplicity and partner space at the level. -/
def Data.interior (W : Data x p d D τ C base large)
    (m : ℕ) (aperture shift δ : ℝ) (l : ℕ) : Prop :=
  let e := (Fintype.equivFin (Fin (dimension d m) × D.Index)).symm
  BodyPlacement.InteriorGraph x (fun i =>
    let j := e i
    W.axis m j.1 j.2) aperture shift δ l

theorem Data.interiorCoherent (W : Data x p d D τ C base large)
    {m : ℕ} {aperture shift δ : ℝ} {l : ℕ} (h : W.interior m aperture shift δ l)
    (X : Space3) (hX : ‖X‖ ≤ shift) (a : Fin (dimension d m) × D.Index → ℂ)
    (ha : (∑ j, ‖a j‖^2) ≤ 1) :
    let u := restore x 0 X (∑ j, a j • W.axis m j.1 j.2)
    ∃ z : ∀ n, Spins n → Shell n → ℂ,
      (∀ n σ, positionWave c (fun k => x.F.wave n u k σ) (z n σ)) ∧
      (∑' n, ∫⁻ y in {y : Shell n | ∃ j, aperture ≤ ‖y j‖},
        ∑ σ, ENNReal.ofReal ((1+(n:ℝ))^(2*l)*‖z n σ y‖^2)) ≤ ENNReal.ofReal (δ^2) := by
  let e := (Fintype.equivFin (Fin (dimension d m) × D.Index)).symm
  have hae : (∑ i, ‖a (e i)‖^2) ≤ 1 := by
    rwa [e.sum_comp (fun j => ‖a j‖^2)]
  obtain ⟨z, hz, ht⟩ := h X hX (fun i => a (e i)) hae
  refine ⟨z, ?_, ht⟩
  dsimp only at hz ⊢
  rw [e.sum_comp (fun j => a j • W.axis m j.1 j.2)] at hz
  exact hz

end QG.Canonical.PartnerBody
