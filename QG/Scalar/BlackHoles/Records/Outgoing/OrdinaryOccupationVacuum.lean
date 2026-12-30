import QG.Scalar.BlackHoles.Records.OpticalTransport.CompactOccupationWaves
import QG.Scalar.BlackHoles.Records.Memory.JoinFixedNumberRotation
import QG.Boson.Ordinary
import QG.Boson.PowerCore.Coefficients
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

/-! Identification of the zero column of a finite installed occupation chart
in ordinary Fock coordinates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel Boson Recognition
open QG.Canonical.CompactModes

variable {ι : Type} [Fintype ι]

private def occupationDegree (a : ι → ℕ) : ℕ := ∑ i, a i

private abbrev OccupationDegree (ι : Type) [Fintype ι] (n : ℕ) :=
  {a : ι → ℕ // occupationDegree a = n}

private noncomputable instance occupationDegreeFintype (n : ℕ) :
    Fintype (OccupationDegree ι n) :=
  Fintype.ofInjective
    (fun a i => (⟨a.val i, Nat.lt_succ_of_le (by
      have h : a.val i ≤ occupationDegree a.val :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (a.val j)) (Finset.mem_univ i)
      rw [a.property] at h
      exact h)⟩ : Fin (n + 1)))
    (fun a b h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

private def occupationPower (z : ι → ℂ) (a : ι → ℕ) : ℂ := ∏ i, z i ^ a i

private theorem occupationPower_ray (z : ι → ℂ) (a : ι → ℕ) (w : ℂ) :
    occupationPower (fun i => w * z i) a = w ^ occupationDegree a * occupationPower z a := by
  simp only [occupationPower, occupationDegree, mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]

private theorem hasSum_occupationDegree {a : (ι → ℕ) → ℂ} {z : ι → ℂ} {w e : ℂ}
    (h : HasSum (fun b => a b * occupationPower (fun i => w * z i) b) e) :
    HasSum (fun n => (∑ b : OccupationDegree ι n, a b.val * occupationPower z b.val) * w ^ n) e := by
  have he := (Equiv.sigmaFiberEquiv (occupationDegree (ι := ι))).hasSum_iff.mpr h
  apply he.sigma
  intro n
  rw [Finset.sum_mul]
  apply (hasSum_fintype _).congr_fun
  intro b
  change a b.val * occupationPower (fun i => w * z i) b.val = _
  rw [occupationPower_ray, b.property]
  ring

private theorem mixedPowerSeries_coeff_zero {a b : ℕ → ℂ}
    (h : ∀ z : ℂ, ∃ e, HasSum (fun n => a n * z ^ n) e ∧ HasSum (fun n => b n * conj z ^ n) e)
    (n : ℕ) (hn : n ≠ 0) : a n = 0 := by
  have hc (z : ℂ) : a n * z ^ n = b n * conj z ^ n := by
    apply sub_eq_zero.mp
    apply power_coeff_zero_real (a := fun j => a j * z ^ j - b j * conj z ^ j) _ n
    intro t
    obtain ⟨e, he, hf⟩ := h ((t : ℂ) * z)
    rw [← sub_self e]
    refine (he.sub hf).congr_fun fun j => ?_
    simp only [map_mul, Complex.conj_ofReal, mul_pow]
    ring
  have hab : a n = b n := by simpa only [one_pow, mul_one, map_one] using hc 1
  let z := Complex.exp ((Real.pi : ℂ) / (2 * (n : ℂ)) * Complex.I)
  have hN : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hz : z ^ n = Complex.I := by
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    calc
      _ = Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) := by congr 1; field_simp
      _ = _ := Complex.exp_pi_div_two_mul_I
  have hzc : conj z ^ n = -Complex.I := by rw [← map_pow, hz, Complex.conj_I]
  have hh := hc z
  rw [← hab, hz, hzc] at hh
  have hzero : a n * Complex.I = 0 := by linear_combination hh / 2
  exact (mul_eq_zero.mp hzero).resolve_right Complex.I_ne_zero

private theorem occupationPower_coeff_zero (a : (ι → ℕ) → ℂ) (n : ℕ)
    (h : ∀ z : ι → ℂ, ∑ b : OccupationDegree ι n, a b.val * occupationPower z b.val = 0)
    (b : OccupationDegree ι n) : a b.val = 0 := by
  let exp (b : OccupationDegree ι n) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm b.val
  have hi : Function.Injective exp := Finsupp.equivFunOnFinite.symm.injective.comp Subtype.val_injective
  let P : MvPolynomial ι ℂ := ∑ b, MvPolynomial.monomial (exp b) (a b.val)
  have hp : P = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_zero]
    convert h z using 1
    simp only [P, map_sum, MvPolynomial.eval_monomial]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  have hb : P.coeff (exp b) = a b.val := by
    rw [show P = _ from rfl, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, hi.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rwa [hp, AddMonoidAlgebra.coeff_zero, eq_comm] at hb

open QG.Scalar.Microscopic (portSum portSum_valid pairAmp_portSum_right)
open private pairAmp_portSum_left from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

variable {c : Constants} {x : Realized c} {δ : ℝ} {C : Control x δ}
  {axis : ι → Amp} {U : Algebra x.H} {F : Columns x.H (ι → ℕ)}

private def chartLabel (axis : ι → Amp) (z : ι → ℂ) : Amp :=
  ∑ i, z i • axis i

private theorem chartLabel_eq_portSum (z : ι → ℂ) :
    chartLabel axis z = portSum axis (Finsupp.equivFunOnFinite.symm z) := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  · rfl
  · intro i
    exact zero_smul ℂ (axis i)

private theorem chartLabel_valid (I : Installed C axis U F) (z : ι → ℂ) :
    Amplitude (chartLabel axis z) := by
  rw [chartLabel_eq_portSum]
  exact portSum_valid axis (fun i => (I.orthogonal i i).1) _

private theorem chartLabel_pair_left (I : Installed C axis U F) (z : ι → ℂ)
    {g : Amp} (hg : Amplitude g) :
    pairAmp (chartLabel axis z) g = ∑ i, conj (z i) * pairAmp (axis i) g := by
  rw [chartLabel_eq_portSum, pairAmp_portSum_left axis (fun i => (I.orthogonal i i).1) _ hg]
  let w : ι →₀ ℂ := Finsupp.equivFunOnFinite.symm z
  calc
    (∑ i ∈ w.support, conj (w i) * pairAmp (axis i) g) =
        ∑ i, conj (w i) * pairAmp (axis i) g :=
      Finset.sum_subset (Finset.subset_univ w.support) (fun i _ hi => by
        rw [Finsupp.notMem_support_iff.mp hi, map_zero, zero_mul])
    _ = _ := by simp only [w, Finsupp.equivFunOnFinite_symm_apply_apply]

private theorem chartLabel_pair_self (I : Installed C axis U F) (z : ι → ℂ) :
    pairAmp (chartLabel axis z) (chartLabel axis z) = ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
  rw [chartLabel_pair_left I z (chartLabel_valid I z), Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [chartLabel_eq_portSum, pairAmp_portSum_right axis (fun j => (I.orthogonal j j).1)
    (fun j k => (I.orthogonal j k).2)]
  simpa only [Complex.ofReal_pow, Finsupp.equivFunOnFinite_symm_apply_apply] using
    Complex.conj_mul' (z i)

private theorem chartLabel_ray (z : ι → ℂ) (w : ℂ) :
    chartLabel axis (fun i => w * z i) = w • chartLabel axis z := by
  simp only [chartLabel, Finset.smul_sum, mul_smul]

private theorem ordinary_coherent_pair (f g : Amp) (hf : Amplitude f) (hg : Amplitude g)
    (hfg : pairAmp f g = 0) (v : x.H.E) :
    Complex.exp (pairAmp f f / 2) * ⟪x.F.expVec g, x.F.D f v⟫_ℂ =
      Complex.exp (pairAmp g g / 2) * ⟪x.F.expVec (-f), (x.F.D g).symm v⟫_ℂ := by
  have hgf : pairAmp g f = 0 := by rw [← pair_conj, hfg, map_zero]
  have hgn : pairAmp g (-f) = 0 := by
    rw [← neg_one_smul ℂ f, pair_smul_right, hgf, mul_zero]
  have hfn : pairAmp f (-f) = -pairAmp f f := by
    rw [← neg_one_smul ℂ f, pair_smul_right, neg_one_mul]
  have hD : x.F.D f (x.F.D g (x.F.expVec (-f))) =
      Complex.exp (pairAmp f f / 2 - pairAmp g g / 2) • x.F.expVec g := by
    rw [x.F.ordinary _ _ hg (amplitude_neg hf), map_smul,
      x.F.ordinary _ _ hf (amplitude_add hg (amplitude_neg hf)), hgn, sub_zero,
      pair_add_right hg (amplitude_neg hf) hf, hfg, hfn, zero_add, sub_neg_eq_add,
      show f + (g + -f) = g by abel, smul_smul, ← Complex.exp_add]
    congr 1
    ring
  have hi : ⟪x.F.D f (x.F.D g (x.F.expVec (-f))), x.F.D f v⟫_ℂ =
      ⟪x.F.expVec (-f), (x.F.D g).symm v⟫_ℂ := by
    rw [(x.F.D f).inner_map_map]
    calc
      _ = ⟪x.F.D g (x.F.expVec (-f)), x.F.D g ((x.F.D g).symm v)⟫_ℂ := by
        rw [LinearIsometryEquiv.apply_symm_apply]
      _ = _ := (x.F.D g).inner_map_map _ _
  rw [hD, inner_smul_left, ← Complex.exp_conj, map_sub, map_div₀, map_div₀,
    pair_conj, pair_conj] at hi
  simp only [map_ofNat] at hi
  rw [← hi, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private theorem chart_cross_hasSum (I : Installed C axis U F) {g : Amp}
    (hg : Amplitude g) (haxis : ∀ i, pairAmp (axis i) g = 0) (u : F.rem.E)
    (z : ι → ℂ) :
    HasSum (fun a => (⟪x.F.expVec g, C.put.symm (F.V a u)⟫_ℂ /
        ∏ i, (Real.sqrt (a i).factorial : ℂ)) * occupationPower z a)
      (Complex.exp (pairAmp g g / 2) *
        ⟪x.F.expVec (-(chartLabel axis z)), (x.F.D g).symm (C.put.symm (F.V 0 u))⟫_ℂ) := by
  have hcross : pairAmp (chartLabel axis z) g = 0 := by
    simp only [chartLabel_pair_left I z hg, haxis, mul_zero, Finset.sum_const_zero]
  have h := (innerSL ℂ (x.F.expVec g)).hasSum (I.coherent z u)
  simp only [innerSL_apply_apply, inner_smul_right, ← Complex.coe_smul, Complex.ofReal_exp,
    Complex.ofReal_div, Complex.ofReal_ofNat] at h
  change HasSum _ (Complex.exp ((((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ)) / 2) *
    ⟪x.F.expVec g, x.F.D (chartLabel axis z) (C.put.symm (F.V 0 u))⟫_ℂ) at h
  rw [← chartLabel_pair_self I z, ordinary_coherent_pair _ _ (chartLabel_valid I z) hg hcross] at h
  refine h.congr_fun fun a => ?_
  rw [Finset.prod_div_distrib, occupationPower]
  ring

/-- An ordinary coherent vector whose one-particle amplitude is
orthogonal to the complete finite list lies in the ordinary zero chart. -/
theorem ordinaryOccupation_vacuum_of_coherent (I : Installed C axis U F)
    {g : Amp} (hg : Amplitude g) (haxis : ∀ i, pairAmp (axis i) g = 0) :
    x.F.expVec g ∈ C.put.symm '' range (F.V 0) := by
  let v := C.put (x.F.expVec g)
  have horth (a : ι → ℕ) (ha : a ≠ 0) (u : F.rem.E) :
      ⟪v, F.V a u⟫_ℂ = 0 := by
    let N := occupationDegree a
    have hn : N ≠ 0 := by
      intro h
      apply ha
      funext i
      have hbound := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
      exact Nat.eq_zero_of_le_zero (h ▸ hbound)
    let weight (b : ι → ℕ) :=
      ⟪x.F.expVec g, C.put.symm (F.V b u)⟫_ℂ / ∏ i, (Real.sqrt (b i).factorial : ℂ)
    have hdegree (z : ι → ℂ) :
        ∑ b : OccupationDegree ι N, weight b.val * occupationPower z b.val = 0 := by
      let f := chartLabel axis z
      let u' := (x.F.D g).symm (C.put.symm (F.V 0 u))
      apply mixedPowerSeries_coeff_zero
        (a := fun n => ∑ b : OccupationDegree ι n, weight b.val * occupationPower z b.val)
        (b := fun n => Complex.exp (pairAmp g g / 2) *
          sectorInner (exponentialSector (-f) n) (x.F.wave n u')) _ N hn
      intro w
      have hL := hasSum_occupationDegree (chart_cross_hasSum I hg haxis u (fun i => w * z i))
      rw [chartLabel_ray] at hL
      have hR := (x.F.inner (x.F.expVec (-(w • f))) u').mul_left (Complex.exp (pairAmp g g / 2))
      refine ⟨_, hL, hR.congr_fun fun n => ?_⟩
      rw [sectorInner_congr (x.F.exponential _ (amplitude_neg (amplitude_smul w
        (chartLabel_valid I z))) n) EventuallyEq.rfl, ← smul_neg, exponential_scale, sector_smul_left]
      simp only [map_pow]
      ring
    have hz := occupationPower_coeff_zero weight N hdegree ⟨a, rfl⟩
    have hden : (∏ i, (Real.sqrt (a i).factorial : ℂ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      exact fun i _ => Complex.ofReal_ne_zero.mpr (by positivity)
    have hinner := (div_eq_zero_iff.mp hz).resolve_right hden
    calc
      ⟪v, F.V a u⟫_ℂ = ⟪C.put (x.F.expVec g), C.put (C.put.symm (F.V a u))⟫_ℂ := by
        rw [C.put.apply_symm_apply]
      _ = _ := (C.put.inner_map_map _ _).trans hinner
  let W := (F.V (0 : ι → ℕ)).toContinuousLinearMap
  let w := v - W (W.adjoint v)
  have hz (a : ι → ℕ) (u : F.rem.E) : ⟪w, F.V a u⟫_ℂ = 0 := by
    by_cases ha : a = 0
    · subst a
      dsimp only [w]
      rw [inner_sub_left]
      have hin : ⟪W (W.adjoint v), F.V 0 u⟫_ℂ = ⟪v, F.V 0 u⟫_ℂ := by
        change ⟪F.V 0 (W.adjoint v), F.V 0 u⟫_ℂ = _
        rw [(F.V 0).inner_map_map, W.adjoint_inner_left]
        rfl
      rw [hin, sub_self]
    · rw [show ⟪w, F.V a u⟫_ℂ = ⟪v, F.V a u⟫_ℂ -
        ⟪F.V 0 (W.adjoint v), F.V a u⟫_ℂ by exact inner_sub_left _ _ _,
        horth a ha u, F.orthogonal 0 a (Ne.symm ha), sub_zero]
  let P := innerSL ℂ w
  have hspan : Submodule.span ℂ (⋃ a, range (F.V a)) ≤ P.ker := by
    apply Submodule.span_le.mpr
    rintro _ hv
    obtain ⟨a, u, rfl⟩ := mem_iUnion.mp hv
    exact hz a u
  have hw : w ∈ P.ker := by
    apply closure_minimal hspan P.isClosed_ker
    exact F.total.closure_eq ▸ mem_univ w
  have hzero : w = 0 := inner_self_eq_zero.mp hw
  have he : F.V 0 (W.adjoint v) = v := (sub_eq_zero.mp hzero).symm
  exact ⟨F.V 0 (W.adjoint v), mem_range_self _, by rw [he, show C.put.symm v = _ from
    C.put.symm_apply_apply _]⟩

end QG.Scalar.Records
