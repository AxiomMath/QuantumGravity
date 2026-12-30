import QG.Scalar.Geometry.Dirichlet.RateCoefficient
import QG.Scalar.Geometry.Dirichlet.AuxInput
import QG.Scalar.Geometry.Dirichlet.PerturbJet
import QG.Scalar.Geometry.Dirichlet.EllipticTestAux

/-! The differentiated dual action as a sum of terms on Schwartz tests.
Each term retains an integrable representative of its linearization. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Scalar.Geometry.Dirichlet
open QG.Geometry QG.ScalarModel

set_option synthInstance.maxSize 2048

abbrev Load := Auxiliary 2 →L[ℝ] ℝ

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def DualForm (G D : X → TestAux → Function3) : Prop :=
  ∃ F : X → Load, AnalyticAt ℝ F 0 ∧ F 0 = 0 ∧
    (∀ᶠ z in 𝓝 0, ∀ b, Integrable (G z b) ∧ F z (includeAux 2 b) = ∫ x, G z b x) ∧
    ∀ z b, Integrable (D z b) ∧ fderiv ℝ F 0 z (includeAux 2 b) = ∫ x, D z b x

namespace DualForm

theorem zero : DualForm (fun (_ : X) _ _ => 0) (fun _ _ _ => 0) := by
  refine ⟨fun _ => 0, analyticAt_const, rfl, .of_forall fun _ _ => ?_, fun _ _ => ?_⟩
  · simp
  · simp

theorem add {G D H E : X → TestAux → Function3} (h : DualForm G D) (k : DualForm H E) :
    DualForm (fun z b x => G z b x + H z b x) (fun z b x => D z b x + E z b x) := by
  obtain ⟨F,hF,h0,hg,hd⟩ := h
  obtain ⟨P,hP,h1,hh,he⟩ := k
  refine ⟨_, hF.fun_add hP, by simp only [h0,h1,add_zero], ?_, fun z b => ?_⟩
  · filter_upwards [hg,hh] with z ha hc b
    exact ⟨(ha b).1.add (hc b).1, by rw [add_apply,(ha b).2,(hc b).2,
      integral_add (ha b).1 (hc b).1]⟩
  · have hf := hF.differentiableAt.hasFDerivAt.add hP.differentiableAt.hasFDerivAt
    refine ⟨(hd z b).1.add (he z b).1, ?_⟩
    change fderiv ℝ (F + P) 0 z (includeAux 2 b) = ∫ x, D z b x + E z b x
    rw [hf.fderiv, add_apply, add_apply, (hd z b).2, (he z b).2,
      integral_add (hd z b).1 (he z b).1]

theorem sum {ι : Type*} (s : Finset ι) {G D : ι → X → TestAux → Function3}
    (h : ∀ i ∈ s, DualForm (G i) (D i)) :
    DualForm (fun z b x => ∑ i ∈ s, G i z b x) (fun z b x => ∑ i ∈ s, D i z b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem total {ι : Type*} [Fintype ι] {G D : ι → X → TestAux → Function3}
    (h : ∀ i, DualForm (G i) (D i)) :
    DualForm (fun z b x => ∑ i, G i z b x) (fun z b x => ∑ i, D i z b x) :=
  sum _ fun i _ => h i

theorem congr {G D G' D' : X → TestAux → Function3} (h : DualForm G D)
    (hg : ∀ᶠ z in 𝓝 0, ∀ b, G z b =ᵐ[volume] G' z b)
    (hd : ∀ z b, D z b =ᵐ[volume] D' z b) : DualForm G' D' := by
  obtain ⟨F, hF, h0, hG, hD⟩ := h
  refine ⟨F, hF, h0, ?_, fun z b => ?_⟩
  · filter_upwards [hG, hg] with z h₁ h₂ b
    exact ⟨(h₁ b).1.congr (h₂ b), (h₁ b).2.trans (integral_congr_ae (h₂ b))⟩
  · exact ⟨(hD z b).1.congr (hd z b), (hD z b).2.trans (integral_congr_ae (hd z b))⟩

end DualForm

theorem testSlot_elliptic (l : AuxiliarySlot) (b : TestAux) :
    testSlot l (ellipticAux b) = ellipticTest (testSlot l b) := by
  rcases l with ⟨(_|_), (_|j)⟩ <;> rfl

theorem auxiliaryJetAt_value (l : AuxiliarySlot) (b : TestAux) (x : Space3) :
    auxiliaryJetAt (testAux (ellipticAux b)) x (.inl l) = ellipticTest (testSlot l b) x := by
  rcases l with ⟨(_|_), (_|j)⟩ <;> rfl

theorem auxiliaryJetAt_gradient (l : AuxiliarySlot) (i : Axis) (b : TestAux) (x : Space3) :
    auxiliaryJetAt (testAux (ellipticAux b)) x (.inr (l,i)) =
      ellipticTest (testD i (testSlot l b)) x := by
  have hl (f : Test) : testD i (ellipticTest f) = ellipticTest (testD i f) := by
    have he (g : Test) : testD i (testLap g) = testLap (testD i g) :=
      testLap_commutes [i] g
    simp only [ellipticTest, map_add, map_sub, he]
  rw [← hl]
  rcases l with ⟨(_|_), (_|j)⟩ <;> rfl

private def precomposeLoad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Auxiliary 2 →L[ℝ] E) : (E →L[ℝ] ℝ) →L[ℝ] Load :=
  ContinuousLinearMap.flip (E := E →L[ℝ] ℝ) (F := Auxiliary 2 →L[ℝ] E) (G := Load)
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (ContinuousLinearMap.compL ℝ (Auxiliary 2) E ℝ) j

private def gradientLoad (l : AuxiliarySlot) (i : Axis) : Rate →L[ℝ] Load :=
  precomposeLoad (gradientRate i ∘L slot l) ∘L
    (innerSL ℝ : Rate →L[ℝ] Rate →L[ℝ] ℝ)

private theorem gradientLoad_test (l : AuxiliarySlot) (i : Axis) (u : Rate) (b : TestAux) :
    Integrable (fun x => rateValue u x * auxiliaryJetAt (testAux (ellipticAux b)) x (.inr (l,i))) ∧
    gradientLoad l i u (includeAux 2 b) =
      ∫ x, rateValue u x * auxiliaryJetAt (testAux (ellipticAux b)) x (.inr (l,i)) := by
  let g := ellipticTest (testD i (testSlot l b))
  have hm := Lp.memLp (rateValue u)
  simp_rw [auxiliaryJetAt_gradient]
  refine ⟨hm.integrable_mul (g.memLp 2 volume), ?_⟩
  change ⟪u, gradientRate i (slot l (includeAux 2 b))⟫_ℝ = _
  rw [slot_test, gradientRate_test, ratePair_test, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [g.coeFn_toLp 2 volume] with x hx
  change ⟪rateValue u x, g.toLp 2 volume x⟫_ℝ = rateValue u x * g x
  rw [hx, Real.inner_apply, mul_comm]

private def valueLoad (l : AuxiliarySlot) : Rate →L[ℝ] Rate →L[ℝ] Load :=
  (ContinuousLinearMap.compL ℝ Rate (ScalarCompletion 2 →L[ℝ] ℝ) Load
    (precomposeLoad (slot l))) ∘L valuePair

private theorem valueLoad_test (l : AuxiliarySlot) (u v : Rate) (b : TestAux) :
    Integrable (fun x => rateValue u x * rateValue v x *
      auxiliaryJetAt (testAux (ellipticAux b)) x (.inl l)) ∧
    valueLoad l u v (includeAux 2 b) = ∫ x, rateValue u x * rateValue v x *
      auxiliaryJetAt (testAux (ellipticAux b)) x (.inl l) := by
  let g := ellipticTest (testSlot l b)
  simp only [auxiliaryJetAt_value]
  refine ⟨?_, ?_⟩
  · exact ((Lp.memLp (rateValue u)).integrable_mul (Lp.memLp (rateValue v))).mul_bdd
      g.continuous.aestronglyMeasurable (.of_forall g.toBoundedContinuousFunction.norm_coe_le_norm)
  · change valuePair u v (slot l (includeAux 2 b)) = _
    rw [slot_test, valuePair_test]
    rfl

namespace DualForm

set_option maxHeartbeats 1600000 in
/-- A rate and a gradient test give a differentiated load. The coefficient
enters its linearization only through its spatially constant vacuum value. -/
theorem gradient {f : X → Function3} (hf : Coefficient f) (A : X →L[ℝ] Rate)
    (l : AuxiliarySlot) (i : Axis) :
    DualForm (fun z b x => f z x * rateValue (A z) x *
      auxiliaryJetAt (testAux (ellipticAux b)) x (.inr (l, i)))
      (fun z b x => f 0 0 * rateValue (A z) x *
        auxiliaryJetAt (testAux (ellipticAux b)) x (.inr (l, i))) := by
  obtain ⟨P, hP, hP₀, hP', hrep⟩ := hf.times_rate A
  let L : Rate →L[ℝ] Load := gradientLoad l i
  have hF' : HasFDerivAt (L ∘ P) (L ∘L (f 0 0 • A)) 0 :=
    HasFDerivAt.comp (𝕜 := ℝ) (G := Load) (f := P) (g := L) (g' := L)
      0 (L.hasFDerivAt (x := P 0)) hP'
  have hL : AnalyticAt ℝ (L : Rate → Load) (P 0) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Rate) (F := Load) L (P 0)
  have hF : AnalyticAt ℝ (L ∘ P) 0 :=
    AnalyticAt.comp (f := P) hL hP
  refine ⟨L ∘ P, hF, by simp [hP₀], ?_, fun z b => ?_⟩
  · filter_upwards [hrep] with z hz b
    obtain ⟨hi, he⟩ := gradientLoad_test l i (P z) b
    have h : (fun x => rateValue (P z) x * auxiliaryJetAt (testAux (ellipticAux b)) x (.inr (l, i)))
        =ᵐ[volume] fun x => f z x * rateValue (A z) x *
          auxiliaryJetAt (testAux (ellipticAux b)) x (.inr (l, i)) :=
      hz.mono fun x hx => congrArg (fun t : ℝ =>
        t * auxiliaryJetAt (testAux (ellipticAux b)) x (.inr (l, i))) hx
    exact ⟨hi.congr h, he.trans (integral_congr_ae h)⟩
  · obtain ⟨hi, he⟩ := gradientLoad_test l i (A z) b
    refine ⟨by simpa only [mul_assoc] using hi.const_mul (f 0 0), ?_⟩
    rw [hF'.fderiv]
    change L ((f 0 0 • A) z) (includeAux 2 b) = _
    rw [smul_apply, map_smul, smul_apply, smul_eq_mul, he]
    simp only [mul_assoc, integral_const_mul]

set_option maxHeartbeats 1600000 in
/-- Two linear rates against a value test contribute an analytic load
whose linearization at the vacuum vanishes. -/
theorem value {f : X → Function3} (hf : Coefficient f) (A B : X →L[ℝ] Rate)
    (l : AuxiliarySlot) :
    DualForm (fun z b x => f z x * rateValue (A z) x * rateValue (B z) x *
      auxiliaryJetAt (testAux (ellipticAux b)) x (.inl l)) (fun _ _ _ => 0) := by
  obtain ⟨P, hP, hP₀, _, hrep⟩ := hf.times_rate A
  let L : Rate →L[ℝ] Rate →L[ℝ] Load := valueLoad l
  have hL : AnalyticAt ℝ (fun p : Rate × Rate => L p.1 p.2) (P 0, B 0) :=
    ContinuousLinearMap.analyticAt_bilinear (𝕜 := ℝ) (E := Rate) (F := Rate) (G := Load)
      L (P 0, B 0)
  have hF : AnalyticAt ℝ (fun z => L (P z) (B z)) 0 :=
    AnalyticAt.comp (f := fun z : X => (P z, B z)) hL (hP.prod (B.analyticAt 0))
  have hF' := analytic_pair_flat (W := Load) L hP (B.analyticAt 0) hP₀ (map_zero B)
  refine ⟨fun z => L (P z) (B z), hF, by simp [hP₀], ?_, fun z b => ?_⟩
  · filter_upwards [hrep] with z hz b
    obtain ⟨hi, he⟩ := valueLoad_test l (P z) (B z) b
    have h : (fun x => rateValue (P z) x * rateValue (B z) x *
        auxiliaryJetAt (testAux (ellipticAux b)) x (.inl l)) =ᵐ[volume]
        fun x => f z x * rateValue (A z) x * rateValue (B z) x *
          auxiliaryJetAt (testAux (ellipticAux b)) x (.inl l) :=
      hz.mono fun x hx => congrArg (fun t : ℝ =>
        t * rateValue (B z) x * auxiliaryJetAt (testAux (ellipticAux b)) x (.inl l)) hx
    exact ⟨hi.congr h, he.trans (integral_congr_ae h)⟩
  · simp [hF'.fderiv]

end DualForm

end QG.Scalar.Geometry.Dirichlet
