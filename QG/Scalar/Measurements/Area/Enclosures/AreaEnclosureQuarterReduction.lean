import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCoherentModular
import QG.Spectral.Core
import QG.Spectral.Cuts
import Mathlib.MeasureTheory.Integral.Pi

/-! Occupation and logit-cut removal for the commutant modular quarter graph. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

open private screenExp_continuous from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
open private enclosureExpSymbol_mul from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantOneBody

variable {H : Hilbert} {hbar : ℝ}

def commutantQuarterSymbol (u : ℝ) : ℂ := Real.sqrt (Real.sqrt u)

theorem commutantQuarterSymbol_measurable : Measurable commutantQuarterSymbol := by
  unfold commutantQuarterSymbol
  fun_prop

/-- The original physical number projections sum strongly on every vector. -/
theorem fockOccupation_hasSum (F : Fock H hbar) (v : H.E) :
    HasSum (fun n : ℕ => F.number.P ({(n : ℝ)} : Set ℝ) v) v := by
  let D (n : ℕ) : Set ℝ := {(n : ℝ)}
  have hm : ∀ n, MeasurableSet (D n) := fun _ => measurableSet_singleton _
  have hd : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j hij
    exact disjoint_singleton.mpr (fun h => hij (Nat.cast_inj.mp h))
  have hEq : F.number.P (⋃ n, D n) v = v := by
    apply ext_inner_left ℂ
    intro y
    rw [← (F.inner y _).tsum_eq, ← (F.inner y v).tsum_eq]
    apply tsum_congr
    intro n
    apply sectorInner_congr EventuallyEq.rfl
    have hh : (n : ℝ) ∈ ⋃ j, D j := mem_iUnion.mpr ⟨n,rfl⟩
    filter_upwards [F.count (⋃ j, D j) (MeasurableSet.iUnion hm) n v] with k hk
    simpa only [hh, ite_true] using hk
  simpa only [hEq] using F.number.add D hm hd v

/-- Strong summation of the physical occupations transports their graph pairs
through any closed complex-linear operator. -/
theorem coherent_graph_of_occupations (F : Fock H hbar) (A : PartialOp H) (hA : A.IsClosed)
    {a b : dialScreen}
    (h : ∀ n : ℕ, Graph A (screenExpOccupation F n a) (screenExpOccupation F n b)) :
    Graph A (screenExp F a) (screenExp F b) := by
  apply graphLimit hA (fockOccupation_hasSum F (screenExp F a))
    (fockOccupation_hasSum F (screenExp F b))
  apply Eventually.of_forall
  intro s
  apply graphMem.mpr
  change (∑ n ∈ s, screenExpOccupation F n a,∑ n ∈ s, screenExpOccupation F n b) ∈ A.graph
  have hsum : (∑ n ∈ s, (screenExpOccupation F n a,screenExpOccupation F n b)) ∈ A.graph :=
    A.graph.sum_mem fun n _ => graphMem.mp (h n)
  convert hsum using 1
  apply Prod.ext
  · exact (map_sum (LinearMap.fst ℂ H.E H.E) (fun n => (screenExpOccupation F n a,screenExpOccupation F n b)) s).symm
  · exact (map_sum (LinearMap.snd ℂ H.E H.E) (fun n => (screenExpOccupation F n a,screenExpOccupation F n b)) s).symm

/-- It suffices to identify the modular quarter action on each bounded
logit cut in each physical occupation. -/
theorem commutantQuarter_of_cut_occupations (F : Fock H hbar) (D : Spectrum H)
    (KR : Spectrum areaEnclosureScreenHilbert)
    (hCut : ∀ (m n : ℕ) (a b : dialScreen),
      (∀ᵐ k ∂ KR.law a, k ∈ band freq m) →
      Graph (KR.mult (enclosureExpSymbol (1 / 4))) a b →
      Graph (D.mult commutantQuarterSymbol)
        (screenExpOccupation F n a) (screenExpOccupation F n b)) :
    coherentWeightGraph F (KR.mult (enclosureExpSymbol (1 / 4))) ⊆
      ((D.mult commutantQuarterSymbol).graph : Set (H.E × H.E)) := by
  have hClosed := multClosed D commutantQuarterSymbol_measurable
  apply coherentWeightGraph_le_graph F _ _ hClosed
  intro a b hb
  let s (m : ℕ) := band freq m
  have hs (m : ℕ) : MeasurableSet (s m) := bandMeas freqMeas m
  have hA : Tendsto (fun m => KR.P (s m) a) atTop (𝓝 a) := bandLimit KR freqMeas a
  have hB : Tendsto (fun m => KR.P (s m) b) atTop (𝓝 b) := bandLimit KR freqMeas b
  have hC : Continuous (screenExp F) := screenExp_continuous F
  apply graphLimit hClosed ((hC.tendsto a).comp hA) ((hC.tendsto b).comp hB)
  apply Eventually.of_forall
  intro m
  apply coherent_graph_of_occupations F _ hClosed
  intro n
  apply hCut m n
  · rw [projLaw KR (hs m)]
    exact ae_restrict_mem (hs m)
  · exact projectionGraph (hs m) (enclosureExpSymbol_measurable _) hb

/-- A real exponential one-particle orbit gives the product spectral
Gram in the physical occupation, with the exact Fock normalization. -/
theorem occupationExpOrbit_gram (F : Fock H hbar)
    (KR : Spectrum areaEnclosureScreenHilbert) (n : ℕ)
    (a : dialScreen) (g : ℝ → dialScreen)
    (hg : ∀ t : ℝ, Graph (KR.mult (enclosureExpSymbol t)) a (g t)) (s t : ℝ) :
    ⟪screenExpOccupation F n (g s),screenExpOccupation F n (g t)⟫_ℂ =
      (↑(∫ k : Fin n → ℝ, Real.exp ((s+t) * ∑ j, k j)
        ∂Measure.pi (fun _ => KR.law a)) : ℂ) / n.factorial := by
  have hSym := symmetricOfSelfAdjoint (KR.real (fun k => Real.exp (s*k)) (by fun_prop))
  have hStep : Graph (KR.mult (enclosureExpSymbol s)) (g t) (g (s+t)) := by
    apply (graphProduct (enclosureExpSymbol_measurable t) (enclosureExpSymbol_measurable s)
      (hg t)).mpr
    rw [enclosureExpSymbol_mul]
    exact hg _
  rw [screenExpOccupation_inner, symmetricPair hSym (hg s) hStep,
    graphDiag KR (enclosureExpSymbol_measurable _) (hg (s+t))]
  simp only [enclosureExpSymbol, integral_complex_ofReal, ← Complex.ofReal_pow]
  congr 2
  let := KR.finite a
  have he (k : Fin n → ℝ) : Real.exp ((s+t) * ∑ j, k j) =
      ∏ j, Real.exp ((s+t) * k j) := by
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [he]
  simpa only [Fintype.card_fin] using
    (integral_fintype_prod_eq_pow (ι := Fin n) (μ := KR.law a)
      (fun k => Real.exp ((s+t) * k))).symm

/-- A fixed-input spectral graph is closed under simultaneous pointwise
symbol convergence and strong convergence of the graph outputs. -/
theorem spectralGraph_of_pointwise_and_strong (D : Spectrum H) {v w : H.E}
    {f : ℝ → ℂ} {p : ℕ → ℝ → ℂ} {u : ℕ → H.E}
    (hf : Measurable f) (hp : ∀ n, Measurable (p n))
    (hpoint : ∀ᵐ x ∂D.law v, Tendsto (fun n => p n x) atTop (𝓝 (f x)))
    (hu : ∀ n, Graph (D.mult (p n)) v (u n)) (hlim : Tendsto u atTop (𝓝 w)) :
    Graph (D.mult f) v w := by
  obtain ⟨z,hz,_⟩ := graphOfCutBound hf hp hpoint
    ((hlim.norm.eventually_le_const (lt_add_one ‖w‖)).frequently.mono fun i hi => ⟨_,hu i,hi⟩)
  suffices hzw : z = w by rwa [hzw] at hz
  by_contra hne
  let ε := ‖z-w‖ / 4
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  have hnear : ∀ᶠ n in atTop, ‖u n - w‖ ≤ ε := by
    apply ((hlim.sub tendsto_const_nhds).norm.eventually_le_const _)
    simpa only [sub_self, norm_zero] using hε
  obtain ⟨i,hi⟩ := hnear.exists
  have hdiff {a b : ℝ → ℂ} {x y : H.E} (ha : Measurable a) (hb : Measurable b)
      (hx : Graph (D.mult a) v x) (hy : Graph (D.mult b) v y) :
      Graph (D.mult (a-b)) v (x-y) := by
    simpa only [sub_eq_add_neg, neg_one_smul] using
      graphAdd ha (hb.const_smul (-1 : ℂ)) hx (graphSmul hb hy (-1))
  obtain ⟨y,hy,hyb⟩ := graphOfCutBound (C := 2 * ε) (hf.sub (hp i)) (fun j => (hp j).sub (hp i))
    (hpoint.mono fun x hx => hx.sub tendsto_const_nhds)
    (hnear.frequently.mono fun j hj => ⟨u j-u i, hdiff (hp j) (hp i) (hu j) (hu i), by
      have ht := norm_add_le (u j-w) (-(u i-w))
      rw [norm_neg, show u j - w + -(u i - w) = u j - u i by abel] at ht
      linarith⟩)
  rw [graphUnique hy (hdiff hf (hp i) hz (hu i))] at hyb
  have ht := norm_add_le (z-u i) (u i-w)
  rw [sub_add_sub_cancel] at ht
  dsimp only [ε] at hi hyb
  dsimp only [ε] at hε
  have hpz : 0 < ‖z-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  linarith

end QG.Scalar.Laboratory.Enlargement
