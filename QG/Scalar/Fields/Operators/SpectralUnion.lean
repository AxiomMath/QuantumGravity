import QG.Boson.Characteristics
import QG.Recognition.Transfer
import QG.Spectral.Forms
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The positive Stone generator of a consistent increasing family of bounded cuts. -/

noncomputable section
open Filter MeasureTheory NormedSpace
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Recognition

variable {H : Hilbert}

local instance : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ (Op H)

private def cutUnitary (T : Op H) (t : ℝ) : Op H :=
  exp (t • (Complex.I • T))

private theorem cutUnitary_norm {T : Op H} (hT : IsSelfAdjoint T) (t : ℝ) (v : H.E) :
    ‖cutUnitary T t v‖ = ‖v‖ := by
  have hskew : t • (Complex.I • T) ∈ skewAdjoint (Op H) := by
    rw [skewAdjoint.mem_iff, star_smul, star_smul, hT.star_eq]
    simp [Complex.conj_I]
  have hu := (Unitary.mem_iff.mp (exp_mem_unitary_of_mem_skewAdjoint hskew)).1
  exact ((cutUnitary T t).norm_map_iff_adjoint_comp_self.mpr hu) v

private theorem cutUnitary_add (T : Op H) (s t : ℝ) (v : H.E) :
    cutUnitary T s (cutUnitary T t v) = cutUnitary T (s + t) v := by
  have hcomm := ((Commute.refl (Complex.I • T)).smul_left s).smul_right t
  simp only [cutUnitary, add_smul, exp_add_of_commute hcomm]
  rfl

private theorem cutUnitary_zero (T : Op H) (v : H.E) : cutUnitary T 0 v = v := by
  simp [cutUnitary]

private theorem cutUnitary_deriv (T : Op H) (v : H.E) :
    HasDerivAt (fun t => cutUnitary T t v) (Complex.I • T v) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • T) 0
  have he := ((ContinuousLinearMap.apply ℂ H.E v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) h
  simpa [cutUnitary, Function.comp_def] using he

private theorem cutUnitary_commute {D T : Op H} (h : Commute D T) (t : ℝ) :
    Commute D (cutUnitary T t) :=
  ((h.smul_right Complex.I).smul_right t).exp_right

private theorem wave_commute (A : Spectrum H) (D : Op H)
    (hD : ∀ t, Commute D (A.bounded (wave t))) {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    Commute D (A.bounded f) := by
  apply ContinuousLinearMap.ext
  intro v
  change D (A.bounded f v) = A.bounded f (D v)
  let := A.finite v
  let := A.finite (D v)
  let h : Represents (fromSpectral A).action v (A.law v) := (fromSpectral A).repr v
  let k : Represents (fromSpectral A).action (D v) (A.law (D v)) := (fromSpectral A).repr (D v)
  rw [boundedEval A hf, boundedEval A hf]
  change D (h.vec f) = k.vec f
  apply (characterTests wave waveBB waveZero waveAdd waveNeg waveDetermines).induction
    (A.law v + A.law (D v)) (fun g => D (h.vec g) = k.vec g)
  · intro t
    have he : D (A.bounded (wave t) v) = A.bounded (wave t) (D v) :=
      DFunLike.congr_fun (hD t).eq v
    rw [boundedEval A (waveBB t), boundedEval A (waveBB t)] at he
    exact he
  · simp [Represents.vec]
  · intro f g hf hg ef eg
    rw [h.add (bbLp _ hf) (bbLp _ hg), k.add (bbLp _ hf) (bbLp _ hg), map_add, ef, eg]
  · intro c f hf ef
    rw [h.smul c (bbLp _ hf), k.smul c (bbLp _ hf), map_smul, ef]
  intro u bu eu hu
  have h₁ := sqMulLimit (Measure.le_add_right (μ := A.law v) le_rfl) bu hf bbOne hu
  have h₂ := sqMulLimit (Measure.le_add_left (μ := A.law (D v)) le_rfl) bu hf bbOne hu
  simp only [mul_one] at h₁ h₂
  exact tendsto_nhds_unique
    (((D.continuous.comp h.iso.continuous).tendsto _ |>.comp h₁).congr eu)
    ((k.iso.continuous.tendsto _).comp h₂)

/-- A consistent sequence of positive bounded operators on increasing projections
has a nonnegative spectral resolution, with the same bounded commutant. -/
theorem spectralUnion (P T : ℕ → Op H)
    (hP : ∀ n, IsSelfAdjoint (P n))
    (hPP : ∀ n m, n ≤ m → P m * P n = P n)
    (hlim : ∀ v : H.E, Tendsto (fun n => P n v) atTop (𝓝 v))
    (hT : ∀ n, (T n).IsPositive)
    (hTP : ∀ n m, n ≤ m → T m * P n = T n) :
    ∃ A : Spectrum H, A.nonnegative ∧
      (∀ n (v : H.E), P n v = v → Graph A.operator v (T n v)) ∧
      ∀ D : Op H, (∀ n, Commute D (T n)) →
        ∀ {f : ℝ → ℂ}, IsBoundedBorel f → Commute D (A.bounded f) := by
  have hPT (n m : ℕ) (hm : n ≤ m) : P n * T m = T n := by
    have he := congrArg star (hTP n m hm)
    simpa only [star_mul, (hP n).star_eq, (hT m).isSelfAdjoint.star_eq,
      (hT n).isSelfAdjoint.star_eq] using he
  have hPTComm (n m : ℕ) : Commute (P n) (T m) := by
    rcases le_total n m with h | h
    · exact (hPT n m h).trans (hTP n m h).symm
    have hrev : P m * P n = P m := by
      simpa only [star_mul, (hP n).star_eq, (hP m).star_eq] using congrArg star (hPP m n h)
    show P n * T m = T m * P n
    calc
      P n * T m = P n * (P m * T m) := by rw [hPT m m le_rfl]
      _ = T m := by rw [← mul_assoc, hPP m n h, hPT m m le_rfl]
      _ = T m * P n := by
        conv_rhs => rw [← hTP m m le_rfl, mul_assoc, hrev, hTP m m le_rfl]
  let U := fun n t => cutUnitary (T n) t
  have hnorm (n : ℕ) (t : ℝ) (v : H.E) : ‖U n t v‖ = ‖v‖ :=
    cutUnitary_norm (hT n).isSelfAdjoint t v
  have hrestrict (n m : ℕ) (hm : n ≤ m) (t : ℝ) (v : H.E) :
      U m t (P n v) = U n t (P n v) := by
    have hsem : SemiconjBy (P n) (T n) (T m) :=
      (hPT n n le_rfl).trans (hTP n m hm).symm
    have he := DFunLike.congr_fun ((hsem.smul_right Complex.I).smul_right t).exp_right.eq v
    have hc := DFunLike.congr_fun (cutUnitary_commute (hPTComm n n) t).eq v
    exact he.symm.trans hc
  have hdist (n m : ℕ) (hm : n ≤ m) (t : ℝ) (v : H.E) :
      dist (U m t v) (U n t v) ≤ 2 * ‖v - P n v‖ := by
    calc
      dist (U m t v) (U n t v) ≤
          dist (U m t v) (U m t (P n v)) + dist (U m t (P n v)) (U n t v) :=
        dist_triangle _ _ _
      _ = _ := by
        have he : dist (U m t (P n v)) (U n t v) = ‖v - P n v‖ := by
          rw [hrestrict n m hm, dist_comm, dist_eq_norm, ← map_sub, hnorm]
        rw [he, dist_eq_norm, ← map_sub, hnorm, two_mul]
  have herror (v : H.E) : Tendsto (fun n => 2 * ‖v - P n v‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := v)).sub (hlim v)).norm
  have hcauchy (t : ℝ) (v : H.E) : CauchySeq fun n => U n t v := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((herror v).eventually_lt_const hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total n m with h | h
    · exact (hdist n m h t v).trans_lt (hN n hn)
    · rw [dist_comm]
      exact (hdist m n h t v).trans_lt (hN m hm)
  choose V hV using fun t v => cauchySeq_tendsto_of_complete (hcauchy t v)
  have hVrestrict (n : ℕ) (v : H.E) (hv : P n v = v) (t : ℝ) :
      V t v = U n t v := by
    apply tendsto_nhds_unique (hV t v)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun m hm => ?_⟩)
    simpa only [hv] using (hrestrict n m hm t v).symm
  have hVdist (n : ℕ) (t : ℝ) (v : H.E) :
      dist (V t v) (U n t v) ≤ 2 * ‖v - P n v‖ := by
    apply le_of_tendsto ((hV t v).dist tendsto_const_nhds)
    exact eventually_atTop.mpr ⟨n, fun m hm => hdist n m hm t v⟩
  have hVcont (v : H.E) : Continuous fun t => V t v := by
    have hu : TendstoUniformly (fun n t => U n t v) (fun t => V t v) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [(herror v).eventually_lt_const hε] with n hn t
      exact (hVdist n t v).trans_lt hn
    have he (n : ℕ) : Continuous fun t => U n t v :=
      (ContinuousLinearMap.apply ℂ H.E v).continuous.comp
        (differentiable_exp_smul_const ℝ (Complex.I • T n)).continuous
    exact hu.continuous (Eventually.of_forall he).frequently
  let L (t : ℝ) : H.E →ₗᵢ[ℂ] H.E :=
    { toFun := V t
      map_add' := fun v w => tendsto_nhds_unique (hV t (v + w))
        (((hV t v).add (hV t w)).congr fun n => (map_add (U n t) v w).symm)
      map_smul' := fun a v => tendsto_nhds_unique (hV t (a • v))
        (((hV t v).const_smul a).congr fun n => (map_smul (U n t) a v).symm)
      norm_map' := fun v => tendsto_nhds_unique (hV t v).norm
        (tendsto_const_nhds.congr fun n => (hnorm n t v).symm) }
  have hVL (t : ℝ) (v : H.E) : L t v = V t v := rfl
  have hVzero (v : H.E) : V 0 v = v :=
    tendsto_nhds_unique (hV 0 v) (tendsto_const_nhds.congr fun n => (cutUnitary_zero (T n) v).symm)
  have hVgroup (s t : ℝ) (v : H.E) : V s (V t v) = V (s + t) v := by
    change L s (L t v) = L (s + t) v
    apply tendsto_nhds_unique
      (((L s).continuous.comp (L t).continuous).tendsto v |>.comp (hlim v))
    refine (((L (s + t)).continuous.tendsto v).comp (hlim v)).congr fun n => ?_
    change V (s + t) (P n v) = V s (V t (P n v))
    have hp : P n (P n v) = P n v := DFunLike.congr_fun (hPP n n le_rfl) v
    rw [hVrestrict n _ hp, hVrestrict n _ hp]
    have hpn : P n (U n t (P n v)) = U n t (P n v) := by
      have he := DFunLike.congr_fun (cutUnitary_commute (hPTComm n n) t).eq (P n v)
      change P n (U n t (P n v)) = U n t (P n v)
      exact he.trans (congrArg (U n t) hp)
    rw [hVrestrict n _ hpn]
    exact (cutUnitary_add (T n) s t (P n v)).symm
  let G (t : ℝ) : Unitary H H := LinearIsometryEquiv.ofSurjective (L t) (fun v => by
    refine ⟨V (-t) v, ?_⟩
    rw [hVL, hVgroup, add_neg_cancel, hVzero])
  have hG (t : ℝ) (v : H.E) : G t v = V t v := rfl
  obtain ⟨A, hA⟩ := Boson.stone_exists G
    (fun s t v => by simpa only [hG] using hVgroup s t v)
    (fun v => by simpa only [hG] using hVcont v)
  have hgraph (n : ℕ) (v : H.E) (hv : P n v = v) : Graph A.operator v (T n v) := by
    apply (hA.2 v (T n v)).mp
    convert cutUnitary_deriv (T n) v using 1
    exact funext fun t => (hG t v).trans (hVrestrict n v hv t)
  have hComm (D : Op H) (hD : ∀ n, Commute D (T n)) (t : ℝ) (v : H.E) :
      D (G t v) = G t (D v) := by
    simp only [hG]
    apply tendsto_nhds_unique ((D.continuous.tendsto _).comp (hV t v))
    exact (hV t (D v)).congr fun n =>
      (DFunLike.congr_fun (cutUnitary_commute (hD n) t).eq v).symm
  refine ⟨A, QG.Spectral.operatorNonnegative ?_, hgraph, ?_⟩
  · intro v w hw
    have hpos (n : ℕ) : 0 ≤ (⟪P n v, P n w⟫_ℂ).re := by
      have hp : P n (P n v) = P n v := DFunLike.congr_fun (hPP n n le_rfl) v
      obtain ⟨hdom, hvalue⟩ := hgraph n (P n v) hp
      have hderiv := ((P n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hA.2 v w).mpr hw)
      change HasDerivAt (fun t => P n (G t v)) (P n (Complex.I • w)) 0 at hderiv
      rw [map_smul] at hderiv
      have hd : Graph A.operator (P n v) (P n w) := (hA.2 _ _).mp (by
        simpa only [hComm (P n) (hPTComm n)] using hderiv)
      obtain ⟨hd', hv'⟩ := hd
      have he : P n w = T n (P n v) := hv'.symm.trans hvalue
      rw [he]
      exact (hT n).re_inner_nonneg_right _
    have h := (Complex.continuous_re.tendsto _).comp ((hlim v).inner (hlim w))
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds h hpos
  · intro D hD f hf
    apply wave_commute A D _ hf
    intro t
    apply ContinuousLinearMap.ext
    intro v
    change D (A.bounded (wave t) v) = A.bounded (wave t) (D v)
    exact (congrArg D (hA.1 t v).symm).trans ((hComm D hD t v).trans (hA.1 t (D v)))

end QG.Scalar.Fields
