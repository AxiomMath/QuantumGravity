import QG.Scalar.Laboratory.Communication.WorkingSpace.ScaleUnits
import QG.Scalar.Laboratory.Communication.WorkingSpace.MatrixDamping
import QG.Scalar.Laboratory.Communication.WorkingSpace.WriterPrice

/-! Finite graph orders for the damped occupation sums.
One exponent prices all axes up to the required order. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson Fields Canonical.InstalledSupply OccupationSeries PlanePrice

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {H : Hilbert} {ι : Type}

theorem PlanePrice.FieldPricesBelow.enlarge {E : Spectrum H} {Q : ι → Spectrum H}
    {k : ℕ} {C D : ℝ} (h : FieldPricesBelow E Q k C) (hCD : C ≤ D) :
    FieldPricesBelow E Q k D := by
  intro t ht i v b hv
  obtain ⟨u, hg, hp⟩ := h t ht i v b hv
  exact ⟨u,hg,bound_enlarge hp (mul_le_mul_of_nonneg_right hCD (bound_nonneg hv))⟩

def priceDepth (ι : Type) [Fintype ι] (m : ℕ) : ℕ :=
  m + 2 * dampingOrder ι (unitDegree ι m)

def compareDepth (ι : Type) [Fintype ι] : ℕ :=
  max 1 (2 * matrixDampingOrder ι (differenceDegree ι))

def dampingCost (ι : Type) [Fintype ι] (C : ℝ) (k : ℕ) : ℝ :=
  (1 + (Fintype.card ι : ℝ) * ((2*C) * (2*C)))^k

theorem dampingCost_polynomial (ι : Type) [Fintype ι] (d k : ℕ) :
    PolynomialPrice (fun j => dampingCost ι ((j : ℝ)^d) k) :=
  let h := (PolynomialPrice.const 2).mul (PolynomialPrice.monomial d)
  ((PolynomialPrice.const 1).add ((PolynomialPrice.const _).mul (h.mul h))).pow k

variable {c : Constants} {x : Realized c} (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
  (hx : x.θ.boundary = A.boundary S B) (w : Field x)

include hx

theorem eventually_fieldPrices (k : ℕ) :
    ∃ d : ℕ, ∀ᶠ j : ℕ in atTop, ∀ {ι : Type} {f : ι → Amp}, AxisBudget j (2*k+3) f →
      FieldPricesBelow (physicalSpectrum x S) (fun i => w.Φ (dilate (physicalS j) (f i))) k ((j : ℝ)^d) ∧
      FieldPricesBelow (S.jointEnergy c.hbar 1) (fun i => w.freeΦ (f i)) k ((j : ℝ)^d) := by
  obtain ⟨C,hC,h⟩ := installed_fieldPricesBelow x A S B hx w k
  have hJ : PolynomialPrice (fun j => (j : ℝ)) := by
    simpa only [pow_one] using PolynomialPrice.monomial 1
  obtain ⟨d,hd⟩ := (((PolynomialPrice.const C).mul
    (PolynomialPrice.logScale.pow (2*k+7))).mul hJ).bound
  refine ⟨d, ?_⟩
  filter_upwards [hd, eventually_ge_atTop (1:ℕ)] with j hj hj' ι f hf
  have hL : 1 ≤ physicalS j := one_le_pow₀ (by norm_num)
  have hM : 1 ≤ (j : ℝ) := by exact_mod_cast hj'
  have hN (i : ι) : normAmp (weightAmp (labelWeight (2*k+3)) (f i)) ≤ (j : ℝ) :=
    (hf i).2.2.trans (half_le_self (Nat.cast_nonneg _))
  obtain ⟨h₁,h₂⟩ := h hL hM f (fun i => (hf i).1) (fun i => (hf i).2.1) hN
  have hCj : C * (j : ℝ) ≤ (j : ℝ)^d :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hC)
      (one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hL)))) (Nat.cast_nonneg _)).trans hj
  exact ⟨h₁.enlarge hj, h₂.enlarge hCj⟩

/-- Use a single polynomial allowance on either occupation decomposition. -/
theorem eventually_damped (ι : Type) [Fintype ι] (m : ℕ) :
    ∃ d : ℕ, ∀ᶠ j : ℕ in atTop, ∀ {q p : ι → Amp},
      AxisBudget j (2*priceDepth ι m+3) q → AxisBudget j (2*priceDepth ι m+3) p →
      ∀ D : Columns x.H (ι → ℕ),
        let damp := fun E : Spectrum x.H => ∀ (v : x.H.E) (b : ℝ), E.graphBound (priceDepth ι m) v b →
          ∃ u, E.graphBound m u ((j : ℝ)^d*b) ∧ Damped D (unitDegree ι m) v u
        (PhysicalLadders w j q p D → damp (physicalSpectrum x S)) ∧
        (FreeLadders w q p D → damp (S.jointEnergy c.hbar 1)) := by
  let k := dampingOrder ι (unitDegree ι m)
  obtain ⟨r, hr⟩ := eventually_fieldPrices A S B hx w (priceDepth ι m)
  obtain ⟨d, hd⟩ := (dampingCost_polynomial ι r k).bound
  refine ⟨d, ?_⟩
  filter_upwards [hr,hd,eventually_ge_atTop (1:ℕ)] with j hF hDamp hj q p hq hp D damp
  have hBase : 1 ≤ (j : ℝ)^r := one_le_pow₀ (by exact_mod_cast hj)
  have pay {E : Spectrum x.H} (hE : E.nonnegative) {Q P : ι → Spectrum x.H}
      (hL : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (P i) i)
      (hq : FieldPricesBelow E Q (priceDepth ι m) ((j : ℝ)^r))
      (hp : FieldPricesBelow E P (priceDepth ι m) ((j : ℝ)^r)) : damp E := by
    intro v b hv
    obtain ⟨u,hu,hd⟩ := PlaneDamping.power_price_finite D hE hL hBase hq hp m k le_rfl hv
    exact ⟨u,bound_enlarge hu (mul_le_mul_of_nonneg_right hDamp (bound_nonneg hv)),hd⟩
  exact ⟨fun hD => pay (physicalSpectrum_nonnegative x S) hD.2 (hF hq).1 (hF hp).1,
    fun hD => pay (S.joint_nonnegative c.quantum zero_le_one) hD.2 (hF hq).2 (hF hp).2⟩

end QG.Scalar.Measurements.Laboratory
