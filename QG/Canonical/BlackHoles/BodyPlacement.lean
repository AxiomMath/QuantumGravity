import QG.ScalarModel.BlackHoles.Interior
import QG.Canonical.BlackHoles.ReferenceShell

/-! Volume V · Placement of the variable body before the common translation. The hard wave
is fixed across each level. Its coefficient, the filling and the stored partner multiply in
the actual Fock column used by the opening. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology InnerProductSpace ENNReal ComplexConjugate

namespace QG.Canonical.BodyPlacement

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw

variable {c : Constants} (x : Realized c)

def Supported (v : x.H.E) (test : ∀ n, Shell n → Spins n → Prop) : Prop :=
  ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → test n k σ

def SmoothSectors (v : x.H.E) : Prop :=
  ∀ n σ, ∃ g : Shell n → ℂ,
    (∀ l : ℕ, ContDiff ℝ l g) ∧
      (fun k => x.F.wave n v k σ) =ᵐ[volume] g

def RotationSinglet (v : x.H.E) : Prop :=
  ∀ A : Lorentz, A.L (1,0) = (1,0) → x.F.boost A v = v

def nearestScale (m : ℝ) :=
  sInf {a : ℝ | ∃ n : ℕ, a = (n:ℝ)^4 ∧ ∀ j : ℕ, |a-m| ≤ |(j:ℝ)^4-m|}

def bandLegs {n : ℕ} (c : Constants) (k : Shell n) (I : Set ℝ) :=
  Finset.univ.filter fun i => frequency c (k i) ∈ I

def bandMomentum {n : ℕ} (c : Constants) (k : Shell n) (I : Set ℝ) :=
  c.length • ∑ j ∈ bandLegs c k I, k j

def markerBand (a : ℝ) : Set ℝ :=
  {h | (∃ copy : Bool, Body.marker a copy h ≠ 0) ∨ Body.secondMarker a h}

def partnerBand (s : ScalarModel.BH.IdleLaw.Setting) (C : ℝ) : Set ℝ :=
  Set.Icc (r s.1^(2/5:ℝ)/C) (C*r s.1^(2/5:ℝ))

def occupiedBands (s : ScalarModel.BH.IdleLaw.Setting) (m C : ℝ) : Set ℝ :=
  if threshold s < m then
    Body.filling (nearestScale m) ∪ markerBand (nearestScale m) ∪
      Body.hardBand m ∪ partnerBand s C
  else
    {h | h/r s.1^(1/5:ℝ) ∈ Set.Ioo (1:ℝ) 1.1 ∪ Set.Ioo (2:ℝ) 2.1}

def Vacant (v : x.H.E) (I : Set ℝ) : Prop :=
  Supported x v (fun _ k _ => ∀ j, frequency c (k j) ∉ I)

/-- The upper branch checks only the travelling sector after mixing the two lists. -/
def HighTravel (s : ScalarModel.BH.IdleLaw.Setting) (C : ℝ) (v : x.H.E) : Prop :=
  Supported x v (fun n k _ =>
    (n:ℝ) ≤ r s.1^4 ∧ Body.energy c k ≤ 6*r s.1 ∧
    ∀ j, frequency c (k j) ≤ C*r s.1^(-9/10:ℝ))

def lowLegs (c : Constants) (s : ScalarModel.BH.IdleLaw.Setting) {n : ℕ} (k : Shell n) : Prop :=
  let R := r s.1
  (n : ℝ) ≤ R^4 ∧ Body.energy c k ∈ Set.Icc (0.1*R) (6*R) ∧
    roundedSum c k ≤ R^(7/10:ℝ) ∧
    ∀ j, frequency c (k j) ≤ R^(9/20:ℝ)

/-- The low and empty branches test all residual legs after packing. -/
def LowRest (s : ScalarModel.BH.IdleLaw.Setting) (v : x.H.E) : Prop :=
  Supported x v (fun _ k _ => lowLegs c s k)

/-- A real common amplitude, with the inward shell phase fixed by the selected radius. -/
def Hard (b : Radius) (m τ C : ℝ) (v : x.H.E) : Prop :=
  RotationSinglet x v ∧ ‖v‖ = 1 ∧
    (∀ n, n ≠ 8 → x.F.wave n v =ᵐ[volume] 0) ∧
    ∃ g : Shell 8 → ℝ,
      (∀ l : ℕ, ContDiff ℝ l g) ∧ HasCompactSupport g ∧
      (∀ k ∈ tsupport g,
        (∀ j, frequency c (k j) ∈ Body.hardBand m) ∧
          |Body.energy c k-m| + ‖Body.momentum c k‖ ≤ C*m^(-1+τ)) ∧
      (∫ k, (g k)^2) = 1 ∧
      (∫ k, Body.energy c k * (g k)^2) = m ∧
      ∀ᵐ k ∂volume, ∀ σ, x.F.wave 8 v k σ =
        if ∀ j, σ j = sc then ReferenceShell.coefficient c b g k else 0

/-- The calibrated filling and its scalar markers occupy only their own bands. -/
def Filling {b : Radius} (p : Body.Calibration b) (m τ C : ℝ) (v : x.H.E) : Prop :=
  RotationSinglet x v ∧ ‖v‖ = 1 ∧
    Supported x v (fun n k σ =>
      let a := nearestScale m
      let E := Body.bandSum c k (Body.filling a)
      let I := markerBand a
      (∀ j, frequency c (k j) ∈ Body.filling a ∨
        (frequency c (k j) ∈ I ∧ σ j = sc)) ∧
      ((bandLegs c k I).card = 3 ∨ (bandLegs c k I).card = 6) ∧
      (n:ℝ) ≤ C*m^2 ∧
      ‖bandMomentum c k I‖ ≤ C*a^(-1+τ) ∧
      ‖bandMomentum c k (Body.filling a)‖ + |E-(m/Body.kappa p true)^(8/3:ℝ)/a| ≤
        C*m^(-1+2*τ))

/-- The ordered centred polygon is rotated and rescaled at fixed total
ordinary momentum and energy. This is the physical tuple in the stored wave. -/
def partnerPolygon (c : Constants) {n : ℕ} (P : Space3) (ρ : ℝ)
    (G : Mat3) (shape : Shell n) : Shell n :=
  fun j => WithLp.toLp 2 (fun i => (P i/n+ρ*G.mulVec (shape j) i)/c.length)

/-- Its radial contribution to the half-density in centred momentum
coordinates. The shape measure absorbs the factor independent of orientation. -/
def polygonDensity (c : Constants) {n : ℕ} (P : Space3) (ρ : ℝ)
    (G : Mat3) (shape : Shell n) : ℝ :=
  ρ^(3*n-4) / deriv (fun a => Body.energy c (partnerPolygon c P a G shape)) ρ

def PolygonAngular (s : ScalarModel.BH.IdleLaw.Setting) {n : ℕ}
    (g : Shell n → ℂ) : Prop :=
  ∀ P (shape : Shell n) E (ρ : Mat3 → ℝ),
    (∑ j, shape j) = 0 → (∑ j, ‖shape j‖) = 1 →
    (∀ G, spinFrame G → 0 < ρ G ∧
      Body.energy c (partnerPolygon c P (ρ G) G shape) = E ∧
      0 < polygonDensity c P (ρ G) G shape) →
    ∃ a ∈ Driven.degree (Jp s), ∀ G, spinFrame G →
      a G = Real.sqrt (polygonDensity c P (ρ G) G shape) *
        g (partnerPolygon c P (ρ G) G shape)

def Partner (s : ScalarModel.BH.IdleLaw.Setting) (e m τ C : ℝ) (v : x.H.E) : Prop :=
  ‖v‖ = 1 ∧ SmoothSectors x v ∧
    (∀ n, n = 6 ∨ n = 7 → ∃ g : Shell n → ℂ,
      (∀ l : ℕ, ContDiff ℝ l g) ∧ PolygonAngular (c := c) s g ∧
      (fun k => x.F.wave n v k (fun _ => sc)) =ᵐ[volume] g) ∧
    Supported x v (fun n k σ =>
      (n = 6 ∨ n = 7) ∧
      (∀ j, σ j = sc ∧ frequency c (k j) ∈ partnerBand s C) ∧
      |Body.energy c k-e| + ‖Body.momentum c k‖ ≤ C*m^(-1+τ))

def Low (s : ScalarModel.BH.IdleLaw.Setting) (v : x.H.E) : Prop :=
  RotationSinglet x v ∧ SmoothSectors x v ∧
    Supported x v (fun n k σ => smallBody (c := c) s n k σ)

/-- In a large body every particle belongs to the filling, marker, hard
shell or stored partner. The whole column also obeys the partner price. -/
def Whole (s : ScalarModel.BH.IdleLaw.Setting) (e m τ C : ℝ) (v : x.H.E) : Prop :=
  Supported x v (fun _ k σ =>
    let a := nearestScale m
    let I := partnerBand s C
    (∀ j, frequency c (k j) ∈ Body.filling a ∨
      (σ j = sc ∧ frequency c (k j) ∈ markerBand a ∪ Body.hardBand m ∪ I)) ∧
    |Body.bandSum c k I-e| + ‖bandMomentum c k I‖ ≤ C*m^(-1+τ))

/-- Equality on exponential vectors specifies the normalized Fock product,
including its coherences, in the disjoint bands. -/
def Product (axis filling hard partner : x.H.E) : Prop :=
  ∀ f, Amplitude f → ⟪x.F.expVec f, axis⟫_ℂ =
    ⟪x.F.expVec f, filling⟫_ℂ * ⟪x.F.expVec f, hard⟫_ℂ *
      ⟪x.F.expVec f, partner⟫_ℂ

structure Large {b : Radius} (p : Body.Calibration b) (s : ScalarModel.BH.IdleLaw.Setting)
    (e m τ C : ℝ) {d : ℕ} (axis : Fin d → x.H.E) where
  hard : x.H.E
  filling : Fin d → x.H.E
  partner : Fin d → x.H.E
  phased : Hard x b m τ C hard
  filled : ∀ j, Filling x p m τ C (filling j)
  stored : ∀ j, Partner x s e m τ C (partner j)
  whole : ∀ j, Whole x s e m τ C (axis j)
  product : ∀ j, Product x (axis j) (filling j) hard (partner j)

variable {x} {b : Radius} {p : Body.Calibration b} {s : ScalarModel.BH.IdleLaw.Setting} {e m τ C : ℝ}
variable {d : ℕ} {axis : Fin d → x.H.E}

theorem Large.storedPrice (B : Large x p s e m τ C axis) (j : Fin d) (n : ℕ) :
    ∀ᵐ k : Shell n ∂volume, ∀ σ, x.F.wave n (axis j) k σ ≠ 0 →
      |Body.bandSum c k (partnerBand s C)-e| + ‖bandMomentum c k (partnerBand s C)‖ ≤
        C*m^(-1+τ) :=
  (B.whole j n).mono fun _ hk σ h => (hk σ h).2

theorem Large.productWithTravel (B : Large x p s e m τ C axis)
    (j : Fin d) {v y : x.H.E} (h : ∀ f, Amplitude f → ⟪x.F.expVec f,y⟫_ℂ =
      ⟪x.F.expVec f,axis j⟫_ℂ * ⟪x.F.expVec f,v⟫_ℂ)
    {f : Amp} (hf : Amplitude f) :
    ⟪x.F.expVec f,y⟫_ℂ =
      ⟪x.F.expVec f,B.filling j⟫_ℂ * ⟪x.F.expVec f,B.hard⟫_ℂ *
        ⟪x.F.expVec f,B.partner j⟫_ℂ * ⟪x.F.expVec f,v⟫_ℂ := by
  rw [h f hf, B.product j f hf]

theorem Low.two {v : x.H.E} (L : Low x s v) (n : ℕ) (hn : n ≠ 2) :
    x.F.wave n v =ᵐ[volume] 0 := by
  filter_upwards [L.2.2 n] with k hk
  funext σ
  by_contra h
  exact hn (hk σ h).1

/-- Fourier tails in the ordinary number graphs after the same physical
translation used at the opening. The coefficients range over the whole
unit ball of the chosen level, so the estimate is on coherent columns. -/
def InteriorGraph (x : Realized c) {d : ℕ} (axis : Fin d → x.H.E)
    (aperture shift δ : ℝ) (l : ℕ) : Prop :=
  ∀ X : Space3, ‖X‖ ≤ shift → ∀ a : Fin d → ℂ, (∑ j, ‖a j‖^2) ≤ 1 →
    let u := restore x 0 X (∑ j, a j • axis j)
    ∃ z : ∀ n, Spins n → Shell n → ℂ,
      (∀ n σ, positionWave c (fun k => x.F.wave n u k σ) (z n σ)) ∧
      (∑' n, ∫⁻ y in {y : Shell n | ∃ j, aperture ≤ ‖y j‖},
        ∑ σ, ENNReal.ofReal ((1+(n:ℝ))^(2*l)*‖z n σ y‖^2)) ≤
          ENNReal.ofReal (δ^2)

theorem InteriorGraph.mono {aperture common shift δ : ℝ} {l : ℕ}
    (h : InteriorGraph x axis aperture shift δ l) (hle : aperture ≤ common) :
    InteriorGraph x axis common shift δ l := by
  intro X hX a ha
  obtain ⟨z, hz, htail⟩ := h X hX a ha
  refine ⟨z, hz, le_trans (ENNReal.tsum_le_tsum fun n => lintegral_mono_set ?_) htail⟩
  intro y hy
  obtain ⟨j, hj⟩ := hy
  exact ⟨j, hle.trans hj⟩

end QG.Canonical.BodyPlacement
