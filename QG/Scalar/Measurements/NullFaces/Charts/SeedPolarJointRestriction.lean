import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingJointTube

/-! Open smallness conditions on one joint signed areal chart. -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def jointScalarPullback (f : X × ℝ × ℝ → ℝ)
    (q : (X × ℝ) × ℝ → ℝ × ℝ) (a : (X × ℝ) × ℝ) : ℝ :=
  f (a.1.1,(q a).1,(q a).2)

def seedJointScalarRadial (f : X × ℝ × ℝ → ℝ)
    (q : (X × ℝ) × ℝ → ℝ × ℝ) (a : (X × ℝ) × ℝ) : ℝ :=
  fderiv ℝ (jointScalarPullback f q) a ((0,0),1)

def seedJointScalarTransverse (α f : X × ℝ × ℝ → ℝ)
    (q : (X × ℝ) × ℝ → ℝ × ℝ) (a : (X × ℝ) × ℝ) : ℝ :=
  -(α (a.1.1,a.1.2,0))⁻¹ * fderiv ℝ (jointScalarPullback f q) a ((0,1),0)

private def jointPolarRadial (f : X × ℝ × ℝ → ℝ)
    (q : (X × ℝ) × ℝ → ℝ × ℝ) (a : (X × ℝ) × ℝ) : ℝ :=
  a.2 * seedJointScalarRadial f q a

private def jointPolarTransverse (α f : X × ℝ × ℝ → ℝ)
    (q : (X × ℝ) × ℝ → ℝ × ℝ) (a : (X × ℝ) × ℝ) : ℝ :=
  a.2 * seedJointScalarTransverse α f q a

theorem jointScalarPullback_smooth {f : X × ℝ × ℝ → ℝ}
    {q : (X × ℝ) × ℝ → ℝ × ℝ} {U : Set ((X × ℝ) × ℝ)} {O : Set (X × ℝ × ℝ)}
    (hq : ContDiffOn ℝ ∞ q U) (hf : ContDiffOn ℝ ∞ f O)
    (hState : MapsTo (fun a => (a.1.1,(q a).1,(q a).2)) U O) :
    ContDiffOn ℝ ∞ (jointScalarPullback f q) U :=
  hf.comp (contDiffOn_fst.fst.prodMk hq) hState

private theorem jointPolarWeighted_continuous {α f : X × ℝ × ℝ → ℝ}
    {q : (X × ℝ) × ℝ → ℝ × ℝ} {U : Set ((X × ℝ) × ℝ)} (hU : IsOpen U)
    (hq : ContDiffOn ℝ ∞ q U) {O : Set (X × ℝ × ℝ)}
    (hα : ContinuousOn α O) (hf : ContDiffOn ℝ ∞ f O)
    (hα₀ : ∀ a ∈ O, α a ≠ 0)
    (hState : MapsTo (fun a => (a.1.1,(q a).1,(q a).2)) U O)
    (hAxis : MapsTo (fun a => (a.1.1,a.1.2,0)) U O) :
    ContinuousOn (jointPolarRadial f q) U ∧ ContinuousOn (jointPolarTransverse α f q) U := by
  have hD := (((jointScalarPullback_smooth hq hf hState).of_le
    (by simp : (2 : ℕ∞ω) ≤ ∞)).fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn
  have hC := hα.comp (continuous_fst.fst.prodMk
    (continuous_fst.snd.prodMk continuous_const)).continuousOn hAxis
  exact ⟨continuousOn_snd.mul (hD.clm_apply continuousOn_const),
    continuousOn_snd.mul ((hC.inv₀ (fun a ha => hα₀ _ (hAxis ha))).neg.mul
      (hD.clm_apply continuousOn_const))⟩

/-- The proper-time normalized reads are jointly smooth before choosing
the marked seed strength and radius. -/
theorem seedJointScalarReads_smooth {α f : X × ℝ × ℝ → ℝ}
    {q : (X × ℝ) × ℝ → ℝ × ℝ} {U : Set ((X × ℝ) × ℝ)} (hU : IsOpen U)
    (hq : ContDiffOn ℝ ∞ q U) {O : Set (X × ℝ × ℝ)}
    (hα : ContDiffOn ℝ ∞ α O) (hf : ContDiffOn ℝ ∞ f O)
    (hα₀ : ∀ a ∈ O, α a ≠ 0)
    (hState : MapsTo (fun a => (a.1.1,(q a).1,(q a).2)) U O)
    (hAxis : MapsTo (fun a => (a.1.1,a.1.2,0)) U O) :
    ContDiffOn ℝ ∞ (seedJointScalarRadial f q) U ∧
      ContDiffOn ℝ ∞ (seedJointScalarTransverse α f q) U := by
  have hD := (jointScalarPullback_smooth hq hf hState).fderiv_of_isOpen hU (m := ∞) (by simp)
  have hC := hα.comp (contDiffOn_fst.fst.prodMk
    (contDiffOn_fst.snd.prodMk contDiffOn_const)) hAxis
  exact ⟨hD.clm_apply contDiffOn_const, (hC.inv (fun a ha => hα₀ _ (hAxis ha))).neg.mul
    (hD.clm_apply contDiffOn_const)⟩

/-- Radial differentiation and central proper-time differentiation agree
with the two normalized joint reads on the original chart. -/
theorem seedJointScalarReads_eq {α f : X × ℝ × ℝ → ℝ}
    {q : (X × ℝ) × ℝ → ℝ × ℝ} {p : X} {T : ℝ → ℝ} {t r : ℝ}
    (hT : HasDerivAt T (-(α (p,t,0))⁻¹) 0) (hT₀ : T 0 = t)
    (hq : DifferentiableAt ℝ (jointScalarPullback f q) ((p,t),r)) :
    let Φ (a : ℝ × ℝ) :=
      let y := q ((p,T a.1),a.2)
      f (p,y.1,y.2)
    deriv (fun s => Φ (0,s)) r = seedJointScalarRadial f q ((p,t),r) ∧
    deriv (fun s => Φ (s,r)) 0 = seedJointScalarTransverse α f q ((p,t),r) := by
  let L := fderiv ℝ (jointScalarPullback f q) ((p,t),r)
  let n := -(α (p,t,0))⁻¹
  have hF : HasFDerivAt (jointScalarPullback f q) L ((p,T 0),r) := hT₀ ▸ hq.hasFDerivAt
  have hR := hF.comp_hasDerivAt r ((hasDerivAt_const r (p,T 0)).prodMk (hasDerivAt_id' r))
  have hU := hF.comp_hasDerivAt 0
    (((hasDerivAt_const (0 : ℝ) p).prodMk hT).prodMk (hasDerivAt_const (0 : ℝ) r))
  have hRad : HasDerivAt (fun s => jointScalarPullback f q ((p,T 0),s)) (L ((0,0),1)) r := hR
  have hTrans : HasDerivAt (fun s => jointScalarPullback f q ((p,T s),r)) (L ((0,n),0)) 0 := hU
  have hDir : (((0,n),0) : (X × ℝ) × ℝ) = n • (((0,1),0) : (X × ℝ) × ℝ) := by simp
  change deriv (fun s => jointScalarPullback f q ((p,T 0),s)) r = _ ∧
    deriv (fun s => jointScalarPullback f q ((p,T s),r)) 0 = _
  rw [hRad.deriv,hTrans.deriv,hDir,map_smul]
  exact ⟨rfl,rfl⟩

private theorem jointPolarWeighted_eq {α f : X × ℝ × ℝ → ℝ}
    {q : (X × ℝ) × ℝ → ℝ × ℝ} {p : X} {T : ℝ → ℝ} {t r : ℝ}
    (hT : HasDerivAt T (-(α (p,t,0))⁻¹) 0) (hT₀ : T 0 = t)
    (hq : DifferentiableAt ℝ (jointScalarPullback f q) ((p,t),r)) :
    let Φ (a : ℝ × ℝ) :=
      let y := q ((p,T a.1),a.2)
      f (p,y.1,y.2)
    r * deriv (fun s => Φ (0,s)) r = jointPolarRadial f q ((p,t),r) ∧
    r * deriv (fun s => Φ (s,r)) 0 = jointPolarTransverse α f q ((p,t),r) := by
  obtain ⟨hR,hU⟩ := seedJointScalarReads_eq hT hT₀ hq
  exact ⟨congrArg (r * ·) hR,congrArg (r * ·) hU⟩

/-- Scalar inequalities sufficient for the determinant once the regular
areal lapse is within one eighth of one. The arguments are scaled by radius. -/
def SeedPolarScalarSmall (γ dr du : ℝ) : Prop :=
  γ * dr^2 ≤ 1 ∧ |γ / 2 * dr * du| ≤ 1/8 ∧ γ * du^2 ≤ 24

private theorem jointPolarRadiusGuard {α f : X × ℝ × ℝ → ℝ}
    {q : (X × ℝ) × ℝ → ℝ × ℝ} {U : Set ((X × ℝ) × ℝ)} (hU : IsOpen U)
    (hq : ContDiffOn ℝ ∞ q U) {O : Set (X × ℝ × ℝ)}
    (hα : ContinuousOn α O) (hf : ContDiffOn ℝ ∞ f O)
    (hα₀ : ∀ a ∈ O, α a ≠ 0)
    (hState : MapsTo (fun a => (a.1.1,(q a).1,(q a).2)) U O)
    (hAxis : MapsTo (fun a => (a.1.1,a.1.2,0)) U O)
    {k : (X × ℝ) × ℝ → ℝ} (hk : ContinuousOn k U)
    {p₀ : X} (h0 : ((p₀,0),0) ∈ U) (γ : ℝ) :
    ∃ δ > 0, ∀ a ∈ ball ((p₀,0),0) δ,
      a ∈ U ∧ |k a - k ((p₀,0),0)| < 1/16 ∧
      SeedPolarScalarSmall γ (jointPolarRadial f q a) (jointPolarTransverse α f q a) := by
  obtain ⟨hR,hT⟩ := jointPolarWeighted_continuous hU hq hα hf hα₀ hState hAxis
  let dr := jointPolarRadial f q
  let du := jointPolarTransverse α f q
  let a₀ : (X × ℝ) × ℝ := ((p₀,0),0)
  have hDr : dr a₀ = 0 := zero_mul _
  have hDu : du a₀ = 0 := zero_mul _
  have hK := ((hk.sub (continuousOn_const (c := k a₀))).abs.continuousAt (hU.mem_nhds h0))
  have hRad := ((continuousOn_const (c := γ)).mul (hR.pow 2)).continuousAt (hU.mem_nhds h0)
  have hMix := (((continuousOn_const (c := γ/2)).mul hR).mul hT).abs.continuousAt (hU.mem_nhds h0)
  have hTrans := ((continuousOn_const (c := γ)).mul (hT.pow 2)).continuousAt (hU.mem_nhds h0)
  have hNK : ∀ᶠ a in 𝓝 a₀, |k a - k a₀| < 1/16 :=
    hK.eventually_lt continuousAt_const (by
      change |k a₀ - k a₀| < (1/16 : ℝ)
      norm_num)
  have hNR : ∀ᶠ a in 𝓝 a₀, γ * dr a^2 < 1 :=
    hRad.eventually_lt continuousAt_const (by
      change γ * dr a₀^2 < 1
      simp [hDr])
  have hNM : ∀ᶠ a in 𝓝 a₀, |γ / 2 * dr a * du a| < 1/8 :=
    hMix.eventually_lt continuousAt_const (by
      change |γ / 2 * dr a₀ * du a₀| < 1/8
      norm_num [hDr])
  have hNT : ∀ᶠ a in 𝓝 a₀, γ * du a^2 < 24 :=
    hTrans.eventually_lt continuousAt_const (by
      change γ * du a₀^2 < 24
      norm_num [hDu])
  apply Metric.eventually_nhds_iff.mp
  filter_upwards [hU.mem_nhds h0,hNK,hNR,hNM,hNT] with a ha hA hB hC hD
  exact ⟨ha,hA,hB.le,hC.le,hD.le⟩

end QG.Scalar.Laboratory
