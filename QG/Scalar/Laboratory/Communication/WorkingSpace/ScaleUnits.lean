import QG.Scalar.Laboratory.Communication.WorkingSpace.AxisBudget
import QG.Scalar.Laboratory.Communication.WorkingSpace.ScalePlane
import QG.Scalar.Laboratory.Communication.WorkingSpace.AxisDifference

/-! The two occupation decompositions used at a fixed stage.
The graph degree depends on the axis count and requested order.
The difference degree uses only the first graph. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson Approximation Fields Canonical.InstalledSupply OccupationSeries

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {c : Constants} {x : Realized c}

section
variable {ι : Type}

def PhysicalLadders (w : Field x) (j : ℕ) (q p : ι → Amp) (D : Columns x.H (ι → ℕ)) : Prop :=
  Shift (dilate (physicalS j) ∘ q) (dilate (physicalS j) ∘ p) ∧
  ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E)
    (w.Φ (dilate (physicalS j) (q i))) (w.Φ (dilate (physicalS j) (p i))) i

def FreeLadders (w : Field x) (q p : ι → Amp) (D : Columns x.H (ι → ℕ)) : Prop :=
  Shift q p ∧ ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E)
    (w.freeΦ (q i)) (w.freeΦ (p i)) i

def unitDegree (ι : Type) [Fintype ι] (m : ℕ) : ℕ :=
  (7*m+1) * Fintype.card ι

def differenceDegree (ι : Type) [Fintype ι] : ℕ :=
  (7+1) * (3 * Fintype.card ι)

def UnitDifferences {H : Hilbert} [Fintype ι] (E : Spectrum H) (U : Unitary H H) (δ : ℝ)
    (D' D : Columns H (ι → ℕ)) : Prop :=
  ∀ a b : ι → ℕ, RowDifference E U 1 (δ * wt a ^ differenceDegree ι * wt b ^ differenceDegree ι)
    (matrixUnit D' a b) (matrixUnit D a b)

end

variable (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
  (hx : x.θ.boundary = A.boundary S B) (w : Field x) (ι : Type) [Fintype ι]

include hx

theorem eventually_unitPrices (m : ℕ) :
    ∃ d : ℕ, ∀ᶠ j : ℕ in atTop, ∀ {q p : ι → Amp},
      AxisBudget j (2*m+3) q → AxisBudget j (2*m+3) p →
      ∀ D : Columns x.H (ι → ℕ),
        (PhysicalLadders w j q p D →
          UnitPrices (physicalSpectrum x S) D m (unitDegree ι m) ((j : ℝ)^d)) ∧
        (FreeLadders w q p D →
          UnitPrices (S.jointEnergy c.hbar 1) D m (unitDegree ι m) ((j : ℝ)^d)) := by
  obtain ⟨r, hr⟩ := eventually_plane_prices x A S B hx w m
  obtain ⟨G,hG,hUnit⟩ := axisOccupation_unitPrices (7*m)
  let n := 3 * Fintype.card ι
  obtain ⟨d,hPrice⟩ := (((PolynomialPrice.const G).mul (PolynomialPrice.monomial r)).pow n).bound
  refine ⟨d, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hr, hPrice] with j hj hPlane hSize q p hq hp D
  have hBase : 1 ≤ (j : ℝ)^r := one_le_pow₀ (by exact_mod_cast hj)
  have ha (i : ι) := hPlane (hq i).1 (hp i).1 (hq i).2.1 (hp i).2.1 (hq i).2.2 (hp i).2.2
  have enlarge {E : Spectrum x.H} (h : UnitPrices E D m (unitDegree ι m) ((G*(j : ℝ)^r)^n)) :
      UnitPrices E D m (unitDegree ι m) ((j : ℝ)^d) := by
    intro a b
    exact (h a b).mono_const (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hSize (pow_nonneg (wt_pos a).le _)) (pow_nonneg (wt_pos b).le _))
  constructor
  · intro hD
    apply enlarge
    exact hUnit (x := x) _ (physicalSpectrum_nonnegative x S) m _ hBase
      w.W w.Φ w.physical (fun h => ⟨physicalPlane A S B hx w h, fun _ => rfl⟩)
      hD.1 D hD.2 (fun i z => (ha i z).1)
  · intro hD
    apply enlarge
    exact hUnit (x := x) _ (S.joint_nonnegative c.quantum zero_le_one) m _ hBase
      S.displacement w.freeΦ (fun _ => field_ordinary x A S B hx w)
      (fun h => ⟨ordinaryPlane S h, fun _ => rfl⟩) hD.1 D hD.2 (fun i z => (ha i z).2)

/-- The two applications compare the uncut and corrected physical axes
on the physical graph, and the corrected and ordinary axes on the unit graph. -/
theorem eventually_unitDifferences :
    ∃ δ : ℕ → ℝ, RapidError δ ∧ ∀ᶠ j : ℕ in atTop, 0 ≤ δ j ∧
      ∀ {q' p' q p : ι → Amp}, AxisBudget j 5 q' → AxisBudget j 5 p' →
        AxisBudget j 5 q → AxisBudget j 5 p → AxisError j q' q → AxisError j p' p →
        ∀ D' D : Columns x.H (ι → ℕ), PhysicalLadders w j q' p' D' →
          (PhysicalLadders w j q p D → UnitDifferences (physicalSpectrum x S)
            (LinearIsometryEquiv.refl ℂ x.H.E) (δ j) D' D) ∧
          (FreeLadders w q p D → UnitDifferences (S.jointEnergy c.hbar 1)
            ((S.scaling (physicalS j)).trans x.J) (δ j) D' D) := by
  obtain ⟨r, hr⟩ := eventually_plane_prices x A S B hx w 1
  obtain ⟨ε, hε, he⟩ := eventually_plane_differences x A S B hx w
  obtain ⟨G,hG,hUnit⟩ := axisOccupation_unitDifferences 7
  let n := 3 * Fintype.card ι
  let δ (j : ℕ) := (n : ℝ) * (G * (j : ℝ)^r)^n * ε j
  have hδ : RapidError δ := hε.mul_left ((PolynomialPrice.const _).mul
    (((PolynomialPrice.const G).mul (PolynomialPrice.monomial r)).pow n))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hr, he] with j hj hPlane hDiff
  obtain ⟨he₀, he'⟩ := hDiff
  have hBase : 1 ≤ (j : ℝ)^r := one_le_pow₀ (by exact_mod_cast hj)
  refine ⟨by unfold δ; positivity, ?_⟩
  intro q' p' q p hq' hp' hq hp eq ep D' D hD'
  have hP (i : ι) := hPlane (hq i).1 (hp i).1 (hq i).2.1 (hp i).2.1 (hq i).2.2 (hp i).2.2
  have hE (i : ι) := he' (hq' i).1 (hp' i).1 (hq i).1 (hp i).1
    (hq' i).2.1 (hp' i).2.1 (hq i).2.1 (hp i).2.1 (hq i).2.2 (hp i).2.2 (eq i) (ep i)
  have hPhys {k : ℕ} {q₀ p₀ : Fin k → Amp} (h : Shift q₀ p₀) :
      ∃ V : PlaneAction x.H k, ∀ z, V.W z = w.W (planeAmp q₀ p₀ z) :=
    ⟨physicalPlane A S B hx w h, fun _ => rfl⟩
  have hPrice (a b : ι → ℕ) :
      (n : ℝ) * (G * (j : ℝ)^r)^n * wt a ^ differenceDegree ι * wt b ^ differenceDegree ι * ε j =
        δ j * wt a ^ differenceDegree ι * wt b ^ differenceDegree ι := by unfold δ; ring
  constructor
  · intro hD a b
    rw [← hPrice]
    exact hUnit (x := x) _ _ 1 _ _ hBase he₀ w.W w.W w.Φ w.Φ w.physical w.physical
      hPhys hPhys hD'.1 hD.1 D' D hD'.2 hD.2
      (fun i z => (hP i z).1) (fun i z => (hE i z).1) a b
  · intro hD a b
    rw [← hPrice]
    exact hUnit (x := x) _ _ 1 _ _ hBase he₀ w.W S.displacement w.Φ w.freeΦ w.physical
      (fun _ => field_ordinary x A S B hx w) hPhys (fun h => ⟨ordinaryPlane S h, fun _ => rfl⟩)
      hD'.1 hD.1 D' D hD'.2 hD.2
      (fun i z => (hP i z).2) (fun i z => (hE i z).2) a b

end QG.Scalar.Measurements.Laboratory
