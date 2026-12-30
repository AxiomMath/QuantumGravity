import QG.Scalar.Fields.Peierls.WaitEulerParameterJets
import QG.Scalar.Fields.Slices.SliceCovariantAuxiliary

/-! The infinitesimal directions of smooth families of solutions solve the
homogeneous linearized covariant Euler equation. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Integration

open ScalarModel QG.Scalar.Fields

private theorem parameterRate_smooth {O : Set (ℝ × Four)} (hO : IsOpen O)
    {f : ℝ × Four → ℝ} (hf : ContDiffOn ℝ ∞ f O)
    {S : Set Four} (hS : MapsTo (fun q : Four => ((0 : ℝ), q)) S O) :
    ContDiffOn ℝ ∞ (fun q => deriv (fun a => f (a,q)) 0) S := by
  have hL : ContDiffOn ℝ ∞ (fun q : Four => ((0 : ℝ), q)) S :=
    contDiff_const.contDiffOn.prodMk contDiff_id.contDiffOn
  have hd := ((hf.fderiv_of_isOpen hO (by simp)).comp hL hS).clm_apply
    (contDiffOn_const (c := ((1 : ℝ), (0 : Four))))
  refine hd.congr fun q hq => ?_
  have hF := (hf.contDiffAt (hO.mem_nhds (hS hq))).differentiableAt (by simp)
  exact (hF.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) q))).deriv

/-- The spacetime metric and scalar rates of the actual parameter family. -/
def developmentParameterRate (A : ℝ → Development) : Source :=
  (fun q => Matrix.of fun i j => deriv (fun a => (A a).1 q i j) 0,
   fun q => deriv (fun a => (A a).2 q) 0)

/-- Pointwise Euler homogeneity follows by comparing the actual smooth
solution curve with its affine tangent. Only a neighborhood of the base
point in the parameter–spacetime product domain is needed. -/
theorem covariantEulerVariation_developmentParameterRate {c : Constants}
    {A : ℝ → Development} {O : Set (ℝ × Four)} (hO : IsOpen O)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun z : ℝ × Four => (A z.1).1 z.2 i j) O)
    (hφ : ContDiffOn ℝ ∞ (fun z : ℝ × Four => (A z.1).2 z.2) O)
    (hdet : ∀ z ∈ O, ((A z.1).1 z.2).det ≠ 0)
    (he : ∀ z ∈ O, fieldEq c (A z.1).1 (A z.1).2 z.2 = 0)
    {p : Four} (hp : (0,p) ∈ O) :
    let u := developmentParameterRate A
    (covariantEulerVariation c (A 0).1 (A 0).2 u).1 p = 0 ∧
    (covariantEulerVariation c (A 0).1 (A 0).2 u).2 p = 0 := by
  let u := developmentParameterRate A
  let S : Set Four := (fun q : Four => ((0 : ℝ), q)) ⁻¹' O
  have hL : Continuous (fun q : Four => ((0 : ℝ), q)) := continuous_const.prodMk continuous_id
  have hS : IsOpen S := hL.isOpen_preimage O hO
  let T := O ∩ Prod.snd ⁻¹' S
  have hT : IsOpen T := hO.inter (continuous_snd.isOpen_preimage S hS)
  have hpT : (0,p) ∈ T := ⟨hp,hp⟩
  let B (z : ℝ × Four) := (A 0).1 z.2 + z.1 • u.1 z.2
  let G (z : ℝ × Four) := (A 0).2 z.2 + z.1 * u.2 z.2
  have hbase : MapsTo (fun q : Four => ((0 : ℝ), q)) S O := fun _ hq => hq
  have hproj : MapsTo (Prod.snd : ℝ × Four → Four) T S := fun _ hz => hz.2
  have hComp {f : ℝ × Four → ℝ} (hf : ContDiffOn ℝ ∞ f O) :
      ContDiffOn ℝ ∞ (fun z : ℝ × Four => f (0,z.2)) T :=
    (hf.comp (contDiff_const.contDiffOn.prodMk contDiff_id.contDiffOn) hbase).comp
      contDiff_snd.contDiffOn hproj
  have hBS (i j : Index) : ContDiffOn ℝ ∞ (fun z => B z i j) T :=
    (hComp (hg i j)).add (contDiff_fst.contDiffOn.mul
      ((parameterRate_smooth hO (hg i j) hbase).comp contDiff_snd.contDiffOn hproj))
  have hGS : ContDiffOn ℝ ∞ G T :=
    (hComp hφ).add (contDiff_fst.contDiffOn.mul
      ((parameterRate_smooth hO hφ hbase).comp contDiff_snd.contDiffOn hproj))
  have hDetB : ContinuousOn (fun z => (B z).det) T := by
    simp only [Matrix.det_apply']
    exact (ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul (contDiffOn_prod fun j _ => hBS (σ j) j)).continuousOn
  let U := T ∩ (fun z => (B z).det) ⁻¹' {r : ℝ | r ≠ 0}
  have hU : IsOpen U := hDetB.isOpen_inter_preimage hT isOpen_ne
  have hpU : (0,p) ∈ U := ⟨hpT, by simpa [B] using hdet (0,p) hp⟩
  have hRate {f : ℝ × Four → ℝ} (hf : ContDiffOn ℝ ∞ f O)
      {q : Four} (hq : (0,q) ∈ U) :
      HasDerivAt (fun a => f (a,q)) (deriv (fun a => f (a,q)) 0) 0 := by
    have h := (hf.contDiffAt (hO.mem_nhds hq.1.1)).comp 0
      (contDiffAt_id.prodMk (contDiffAt_const (c := q)))
    exact (h.differentiableAt (by simp)).hasDerivAt
  have hM (i j : Index) : SameParameterTangent U
      (fun z => (A z.1).1 z.2 i j) (fun z => B z i j) := by
    refine ⟨(hg i j).mono (fun _ hz => hz.1.1), (hBS i j).mono inter_subset_left,
      fun q _ => by simp [B], ?_⟩
    intro q hq
    exact ⟨u.1 q i j, hRate (hg i j) hq,
      by
        change HasDerivAt (fun a : ℝ => (A 0).1 q i j + a * u.1 q i j) (u.1 q i j) 0
        simpa only [one_mul] using
          (((hasDerivAt_id' (0 : ℝ)).mul_const (u.1 q i j)).const_add ((A 0).1 q i j))⟩
  have hG : SameParameterTangent U (fun z => (A z.1).2 z.2) G := by
    refine ⟨hφ.mono (fun _ hz => hz.1.1), hGS.mono inter_subset_left,
      fun q _ => by simp [G], ?_⟩
    intro q hq
    exact ⟨u.2 q, hRate hφ hq, by
      change HasDerivAt (fun a : ℝ => (A 0).2 q + a * u.2 q) (u.2 q) 0
      simpa only [one_mul] using
        (((hasDerivAt_id' (0 : ℝ)).mul_const (u.2 q)).const_add ((A 0).2 q))⟩
  obtain ⟨hEM, hES⟩ := SameParameterTangent.euler_entries (c := c) hU hM hG
    (fun z hz => hdet z hz.1.1) (fun _ hz => hz.2)
  have hn : ∀ᶠ a : ℝ in 𝓝 0, (a,p) ∈ O :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually (hO.mem_nhds hp)
  have hm (i j : Index) :
      HasDerivAt (fun a => (fieldEq c (fun q => B (a,q)) (fun q => G (a,q)) p).1 i j) 0 0 := by
    obtain ⟨d, hActual, hAffine⟩ := (hEM i j).rate p hpU
    have hZero : HasDerivAt (fun a => (fieldEq c (A a).1 (A a).2 p).1 i j) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hn.mono fun a ha => by
        have hz : fieldEq c (A a).1 (A a).2 p = 0 := he (a,p) ha
        simp only [hz, Prod.fst_zero, Matrix.zero_apply])
    exact (hActual.unique hZero) ▸ hAffine
  obtain ⟨d, hActual, hAffine⟩ := hES.rate p hpU
  have hZero : HasDerivAt (fun a => (fieldEq c (A a).1 (A a).2 p).2) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hn.mono fun a ha => by
      have hz : fieldEq c (A a).1 (A a).2 p = 0 := he (a,p) ha
      simp only [hz, Prod.snd_zero])
  have hs : HasDerivAt (fun a => (fieldEq c (fun q => B (a,q)) (fun q => G (a,q)) p).2) 0 0 :=
    (hActual.unique hZero) ▸ hAffine
  have hFull := (tensor_hasDerivAt_of_entries hm).prodMk hs
  let E := covariantEulerVariation c (A 0).1 (A 0).2 u
  have hDeriv : (E.1 p, E.2 p) = (0, 0) := hFull.deriv
  exact ⟨congrArg Prod.fst hDeriv, congrArg Prod.snd hDeriv⟩

end QG.Scalar.Integration
