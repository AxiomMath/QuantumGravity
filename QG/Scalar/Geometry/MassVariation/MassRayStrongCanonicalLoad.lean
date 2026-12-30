import QG.Scalar.Geometry.MassVariation.MassRayStrongLoadLift
import QG.Scalar.Geometry.MassVariation.MassRayCanonicalResidual

/-! Exact canonical strong residual from the finite value and rate jet
suppliers. The physical comparison uses the original weak tests. -/

noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal ContDiff InnerProductSpace
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048

open private spatialDifferentialWord_add spatialDifferentialWord_const_smul from
  QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private densityJet_first_value densityJet_first_gradient from QG.Scalar.Geometry.MassVariation.RateExpansionFirst

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := loadExponent_ge_one (.inl (false, none))
@[reducible] private local instance : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)
@[reducible] private local instance : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U S : Set X} {n : ℕ∞ω}

/-- Finite strong parameter regularity of an undifferentiated value
coefficient. Only the top physical derivative needs the finite exponent. -/
structure StrongValueCoefficient (n : ℕ∞ω) (U S : Set X) (f : X → Function3) : Prop where
  top : ∀ l : List Axis, l.length ≤ 5 → HasSmoothLpRepresentative n U S ∞ (fun z => spatialDerivative (f z) l)
  six : ∀ l : List Axis, l.length = 6 → HasSmoothLpRepresentative n U S 6 (fun z => spatialDerivative (f z) l)

/-- Finite strong parameter regularity of a rate. The top physical
derivative uses L² and all lower derivatives also use L³. -/
structure StrongRate (n : ℕ∞ω) (U S : Set X) (f : X → Function3) : Prop where
  two : ∀ l : List Axis, l.length ≤ 6 → HasSmoothLpRepresentative n U S 2 (fun z => spatialDerivative (f z) l)
  three : ∀ l : List Axis, l.length ≤ 5 → HasSmoothLpRepresentative n U S 3 (fun z => spatialDerivative (f z) l)

namespace HasSmoothLpRepresentative

theorem congr_on {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : X → Function3}
    (h : HasSmoothLpRepresentative n U S p f) (e : ∀ z ∈ S, f z = g z) :
    HasSmoothLpRepresentative n U S p g := by
  obtain ⟨F,hF,hrep⟩ := h
  exact ⟨F,hF, fun z hz => e z hz ▸ hrep z hz⟩

private theorem add {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : X → Function3}
    (hf : HasSmoothLpRepresentative n U S p f) (hg : HasSmoothLpRepresentative n U S p g) :
    HasSmoothLpRepresentative n U S p (fun z => f z + g z) := by
  obtain ⟨F,hF,rf⟩ := hf
  obtain ⟨G,hG,rg⟩ := hg
  exact ⟨fun z => F z + G z, hF.add hG, fun z hz =>
    (Lp.coeFn_add (F z) (G z)).trans ((rf z hz).add (rg z hz))⟩

private theorem const_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : X → Function3} (c : ℝ)
    (hf : HasSmoothLpRepresentative n U S p f) :
    HasSmoothLpRepresentative n U S p (fun z => c • f z) := by
  obtain ⟨F,hF,rf⟩ := hf
  refine ⟨fun z => c • F z, hF.const_smul c, fun z hz => ?_⟩
  exact (Lp.coeFn_smul c (F z)).trans ((rf z hz).mono fun x e => congrArg (c • ·) e)

private theorem word_sum {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} {f : ι → X → Function3}
    (I : Finset ι) (l : List Axis)
    (hf : ∀ i ∈ I, ∀ z ∈ S, ∀ m : ℕ, ContDiff ℝ m (f i z))
    (h : ∀ i ∈ I, HasSmoothLpRepresentative n U S p (fun z => spatialDerivative (f i z) l)) :
    HasSmoothLpRepresentative n U S p (fun z => spatialDerivative (∑ i ∈ I, f i z) l) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, spatialDerivative_zero]
    exact ⟨fun _ => 0, contDiffOn_const, fun _ _ => Lp.coeFn_zero ℝ p volume⟩
  | @insert i I hi ih =>
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hfI (j) (hj : j ∈ I) := hf j (Finset.mem_insert_of_mem hj)
    have hsum (z : X) (hz : z ∈ S) (m : ℕ) : ContDiff ℝ m (∑ j ∈ I, f j z) :=
      by
        rw [show (∑ j ∈ I, f j z) = (fun x => ∑ j ∈ I, f j z x) by funext x; rw [Finset.sum_apply]]
        exact ContDiff.sum fun j hj => hfI j hj z hz m
    have h₁ := h i (Finset.mem_insert_self _ _)
    have hr := ih hfI (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine (h₁.add hr).congr_on fun z hz => ?_
    simp only [Finset.sum_insert hi]
    exact (spatialDifferentialWord_add (hfi z hz) (hsum z hz) l).symm

private theorem word_linComb {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : X → Function3}
    (l : List Axis) (a b : ℝ)
    (hf : ∀ z ∈ S, ∀ m : ℕ, ContDiff ℝ m (f z))
    (hg : ∀ z ∈ S, ∀ m : ℕ, ContDiff ℝ m (g z))
    (h₁ : HasSmoothLpRepresentative n U S p (fun z => spatialDerivative (f z) l))
    (h₂ : HasSmoothLpRepresentative n U S p (fun z => spatialDerivative (g z) l)) :
    HasSmoothLpRepresentative n U S p (fun z => spatialDerivative (a • f z + b • g z) l) := by
  refine ((h₁.const_smul a).add (h₂.const_smul b)).congr_on fun z hz => ?_
  exact ((spatialDifferentialWord_add (fun m => (hf z hz m).const_smul a)
      (fun m => (hg z hz m).const_smul b) l).trans
    (congrArg₂ (· + ·) (spatialDifferentialWord_const_smul a l)
      (spatialDifferentialWord_const_smul b l))).symm

end HasSmoothLpRepresentative

/-- Given the finite coefficient and rate jet maps and their genuine
physical representatives, the entire canonical strong residual is Cⁿ.
The order-zero pairing is the weak variation for the zero-source action. -/
theorem canonicalStrongResidual_of_jet_suppliers (c : Constants) (y : X → Amp) (a : X → Aux)
    (hdet : ∀ z ∈ S, ∀ x, 0 < (baseDensityValues c (y z) (a z) x).metric.det)
    (hK : ∀ i j, StrongValueCoefficient n U S (fun z x => rateEntry c (baseDensityValues c (y z) (a z) x) i j))
    (hV : ∀ l i j, StrongValueCoefficient n U S
      (fun z x => rateEntryVariation c (baseDensityValues c (y z) (a z) x) l i j))
    (hR : ∀ i, StrongRate n U S (fun z x => (baseDensityRates c (y z) (a z) x).entry i))
    (hKa : ∀ z ∈ S, ∀ i j, SpatialJetMemLp ∞ (fun x => rateEntry c (baseDensityValues c (y z) (a z) x) i j))
    (hVa : ∀ z ∈ S, ∀ l i j, SpatialJetMemLp ∞
      (fun x => rateEntryVariation c (baseDensityValues c (y z) (a z) x) l i j))
    (hR₂ : ∀ z ∈ S, ∀ i, SpatialJetMemLp 2 (fun x => (baseDensityRates c (y z) (a z) x).entry i))
    (hR₃ : ∀ z ∈ S, ∀ i, SpatialJetMemLp 3 (fun x => (baseDensityRates c (y z) (a z) x).entry i)) :
    ∃ F : X → (AuxiliarySlot → ScalarCompletion 6), ContDiffOn ℝ n F U ∧
      (∀ z ∈ S, ∀ v : TestAux, compactAux v →
        ⟪strongAuxiliaryForget (F z), includeWeakAux v⟫_ℝ = weakVariation c (y z) (a z) (testAux v)) ∧
      (∀ z ∈ S, Energy.Stationary c (y z) 0 (a z) → SmoothEnergy (y z) → F z = 0) := by
  let K (i j : RateIndex) (z : X) (x : Space3) := rateEntry c (baseDensityValues c (y z) (a z) x) i j
  let V (l : AuxiliarySlot) (i j : RateIndex) (z : X) (x : Space3) :=
    rateEntryVariation c (baseDensityValues c (y z) (a z) x) l i j
  let R (i : RateIndex) (z : X) (x : Space3) := (baseDensityRates c (y z) (a z) x).entry i
  let f (i : AuxiliaryJet) (z : X) := canonicalLoadCoefficient c (y z) (a z) i
  have hf (z : X) (hz : z ∈ S) (i : AuxiliaryJet) : SpatialJetMemLp (loadExponent i) (f i z) :=
    canonicalLoadCoefficient_spatialJetMemLp (hdet z hz) (hKa z hz) (hVa z hz) (hR₂ z hz) (hR₃ z hz) i
  have hjets (b : Orders 6) (i : AuxiliaryJet) :
      HasSmoothLpRepresentative n U S (loadExponent i)
        (fun z => spatialDerivative (f i z) (List.ofFn b.2)) := by
    let w := List.ofFn b.2
    have hw : w.length ≤ 6 := by simpa only [w, List.length_ofFn, Nat.lt_succ_iff] using b.1.isLt
    rcases i with l | l
    · let M (i j : RateIndex) (z : X) : Function3 := fun x => V l i j z x * R i z x * R j z x
      have hs (i j : RateIndex) (z : X) (hz : z ∈ S) (m : ℕ) : ContDiff ℝ m (M i j z) :=
        (((hVa z hz l i j).smooth m).mul ((hR₂ z hz i).smooth m)).mul ((hR₂ z hz j).smooth m)
      have hm (i j : RateIndex) :
          HasSmoothLpRepresentative n U S (6 / 5) (fun z => spatialDerivative (M i j z) w) :=
        strong_value_load_product w hw (fun z hz => (hVa z hz l i j).smooth)
          (fun z hz => (hR₂ z hz i).smooth) (fun z hz => (hR₂ z hz j).smooth)
          (hV l i j).top (hV l i j).six (hR i).two (hR i).three (hR j).two (hR j).three
      have H := HasSmoothLpRepresentative.word_sum (f := fun i z => ∑ j, M i j z) Finset.univ w
        (fun i _ z hz m => by
          rw [show (∑ j, M i j z) = (fun x => ∑ j, M i j z x) by funext x; rw [Finset.sum_apply]]
          exact ContDiff.sum fun j _ => hs i j z hz m)
        (fun i _ => HasSmoothLpRepresentative.word_sum Finset.univ w (fun j _ => hs i j) (fun j _ => hm i j))
      refine H.congr_on fun z hz => congrArg (fun p : Function3 => spatialDerivative p w) ?_
      funext x
      simpa only [Finset.sum_apply, M, V, R, f, canonicalLoadCoefficient] using
        (densityJet_first_value c _ _ (hdet z hz x) l).symm
    · let D (i j : RateIndex) (z : X) := rateGradientEntry l i • R j z + rateGradientEntry l j • R i z
      let M (i j : RateIndex) (z : X) : Function3 := fun x => K i j z x * D i j z x
      have hsD (i j : RateIndex) (z : X) (hz : z ∈ S) (m : ℕ) : ContDiff ℝ m (D i j z) := by
        exact (((hR₂ z hz j).smooth m).const_smul (rateGradientEntry l i)).add
          (((hR₂ z hz i).smooth m).const_smul (rateGradientEntry l j))
      have hs (i j : RateIndex) (z : X) (hz : z ∈ S) (m : ℕ) : ContDiff ℝ m (M i j z) :=
        ((hKa z hz i j).smooth m).mul (hsD i j z hz m)
      have hm (i j : RateIndex) :
          HasSmoothLpRepresentative n U S 2 (fun z => spatialDerivative (M i j z) w) :=
        strong_gradient_load_product w hw (fun z hz => (hKa z hz i j).smooth) (hsD i j)
          (hK i j).top (hK i j).six
          (fun b hb => HasSmoothLpRepresentative.word_linComb b _ _
            (fun z hz => (hR₂ z hz j).smooth) (fun z hz => (hR₂ z hz i).smooth)
            ((hR j).two b hb) ((hR i).two b hb))
          (fun b hb => HasSmoothLpRepresentative.word_linComb b _ _
            (fun z hz => (hR₂ z hz j).smooth) (fun z hz => (hR₂ z hz i).smooth)
            ((hR j).three b hb) ((hR i).three b hb))
      have H := HasSmoothLpRepresentative.word_sum (f := fun i z => ∑ j, M i j z) Finset.univ w
        (fun i _ z hz m => by
          rw [show (∑ j, M i j z) = (fun x => ∑ j, M i j z x) by funext x; rw [Finset.sum_apply]]
          exact ContDiff.sum fun j _ => hs i j z hz m)
        (fun i _ => HasSmoothLpRepresentative.word_sum Finset.univ w (fun j _ => hs i j) (fun j _ => hm i j))
      refine H.congr_on fun z hz => congrArg (fun p : Function3 => spatialDerivative p w) ?_
      funext x
      simpa only [Finset.sum_apply, M, D, K, R, f, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm (rateGradientEntry l _), canonicalLoadCoefficient] using
        (densityJet_first_gradient c _ _ (hdet z hz x) l).symm
  obtain ⟨F,hF,hFrep⟩ := strongAuxiliaryLoad_contDiffOn f hf hjets
  have hmem (z : X) (hz : z ∈ S) (i : AuxiliaryJet) :
      MemLp (canonicalLoadCoefficient c (y z) (a z) i) (loadExponent i) volume := (hf z hz i).memLp []
  have he (z : X) (hz : z ∈ S) : strongAuxiliaryForget (F z) =
    weakAuxiliaryLoad (canonicalAuxiliaryLoad c (y z) (a z) (hmem z hz)) := hFrep z hz
  refine ⟨F,hF,fun z hz v hv => ?_,fun z hz hst hy => ?_⟩
  · rw [he z hz]
    exact canonicalAuxiliaryLoad_test c (y z) (a z) (hmem z hz) v hv
  · apply strongAuxiliaryForget_injective
    rw [he z hz, map_zero]
    exact canonicalAuxiliaryLoad_eq_zero_of_stationary hst hy _

end QG.Scalar.Geometry.Dirichlet
