import QG.Scalar.Scattering.Radial.SoftAngularNorm
import QG.Scalar.Scattering.SoftLimits.Packets.SoftFormedPair

/-! The stationary part of the actual three-body output. Both the
full angular expression and its recoil limit act on the same packet. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {U V : Set (Shell 2)} {F : Set (Sector 2)}
  {A : CollisionData} {r R : ℝ}

private theorem softPole_price_div {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    {k : Shell 3} (h : r ≤ ‖k 2‖) {z : ℂ} (hz : ‖z‖ ≤ C) :
    ‖z / (‖k 2‖ : ℂ)‖ ≤ C / r := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact (div_le_div_of_nonneg_right hz (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left hC hr h)

theorem softPoleImage_bound (A : CollisionData) (c : Constants) (hA : A.Rs ≤ 1/2)
    (h : Hard U V) (hr : 0 < r) (hR : 0 < R) :
    let Q := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    ∃ C ≥ (0:ℝ), SoftAngularBound U Q C 0 (softResidueBlock c) ∧
      ∀ᶠ a in 𝓝[>] (0:ℝ), SoftAngularBound U Q C a
        (softScaledBlock (prescribedBlock A c true 2 3) a) := by
  intro Q
  obtain ⟨C,hC,hbound⟩ := softPole_uniform A c hA h hr hR
  obtain ⟨D,hD,hres⟩ := softResidue_bound c h
  have hcone := (softBand_data h hr (R := R)).2.2.1
  refine ⟨(C+D)/r,by positivity,⟨softResidueBlock_measurable c,?_⟩,?_⟩
  · intro k hk n hn i j
    have h₀ := hcone k hk
    have he : total (softPolePair 0 k n) = total (firstTwo k) := by
      rw [softPolePair_zero,total_boostedRestPair _ h₀.1]
    exact softPole_price_div (add_nonneg hC hD) hr hk.2.1
      ((hres _ hn _ hk.1 he _ h₀.2 i j).trans (le_add_of_nonneg_left hC))
  filter_upwards [self_mem_nhdsWithin,hbound] with a ha hb
  refine ⟨softScaledBlock_measurable (measurable_prescribedBlock A c true) a,?_⟩
  intro k hk n hn i j
  obtain ⟨h₀,h₂⟩ := hcone k hk
  rw [softScaledBlock_pole _ _ ha _ _ h₂]
  exact softPole_price_div (add_nonneg hC hD) hr hk.2.1
    ((hb k hk.1 hk.2 _ hn (softPolePair_total h₀ a n) i j).1.trans (le_add_of_nonneg_right hD))

/-- A pointwise limit in the moving angular chart. -/
theorem softPoleImage_limit (hA : A.Rs ≤ 1/2) (h : Hard U V)
    {k : Shell 3} (hV : firstTwo k ∈ V) (hP : total (firstTwo k) ∈ futureCone) (hl : k 2 ≠ 0)
    {θ : Angle} (hp : softPolePair 0 k θ ∈ U)
    (hg : ∀ i, let t := signedLegs (boostedRestPair (total (firstTwo k)) θ) (firstTwo k) i
      t.1 - ⟪t.2, unitDirection (k 2)⟫_ℝ ≠ 0)
    (i : Spins 2) (j : Spins 3) :
    Tendsto (fun a => softScaledBlock (prescribedBlock A c true 2 3) a
      (softPolePair a k θ) k i j) (𝓝[>] 0) (𝓝 (softResidueBlock c (softPolePair 0 k θ) k i j)) := by
  rw [softPolePair_zero] at hp ⊢
  have hpair := softPolePair_limit (a := id) (d := 𝓝[>] (0:ℝ)) tendsto_id
    (tendsto_const_nhds (x := k)) hP θ
  have ht := softPole_tendsto A c hA tendsto_id hpair (tendsto_const_nhds (x := k))
    h hp hV (total_boostedRestPair _ hP θ) hl (Eventually.of_forall fun a =>
      softPolePair_total hP a θ) hg i j
  refine (ht.div_const (‖k 2‖ : ℂ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (softScaledBlock_pole _ _ ha _ _ hl _ _).symm

theorem softInput_enclosure (hUV : Hard U V) : Hard (permutedShellSet U) V := by
  obtain ⟨hU,_,d,hd,hp,hq,hv⟩ := hard_permutedShellSet hUV
  exact ⟨hU,hUV.2.1,d,hd,hp,fun y hy => hq y ⟨Equiv.refl _,hy⟩,
    fun x hx y hy => hv x hx y ⟨Equiv.refl _,hy⟩⟩

/-- The full stationary angular kernel, before passing the left and right
radial transforms, converges to the canonical prediction in output norm.
The estimate is uniform over the entire supported ordered test ball. -/
theorem softPoleImage_uniform (hA : A.Rs ≤ 1/2) (hUV : Hard U V)
    (hF : SmoothPackets c F U) (hr : 0 < r) (hR : 0 < R)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) {ε : ℝ} (hε : 0 < ε) :
    let Q := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    ∀ᶠ n in atTop, ∀ u ∈ F,
      let g := softAngularImage (softScaledBlock (prescribedBlock A c true 2 3) (a n))
        (a n) (symmetrize u)
      normSector (cartesian c (Q.indicator (g - formed c (a n) none u))) < ε ∧
        ∀ v, supported Q v → normSector (cartesian c v) ≤ 1 →
          ‖softRead v g - softRead v (formed c (a n) none u)‖ < ε := by
  intro Q
  obtain ⟨hQ,⟨δ,hδ,hleg⟩,hcone,_⟩ := softBand_data (R := R) hUV hr
  have h' := softInput_enclosure hUV
  obtain ⟨C,hC,hD,hB⟩ := softPoleImage_bound A c hA h' hr hR
  obtain ⟨M,hM,hinput⟩ := softAngularInput_smooth hUV.1 hF
  by_contra hfail
  obtain ⟨s,hs,hsbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hfail)
  simp only [not_forall,exists_prop] at hsbad
  choose u hu hbad using hsbad
  let b := a ∘ s
  have hb : Tendsto b atTop (𝓝[>] 0) := ha.comp hs.tendsto_atTop
  let f n := symmetrize (u n)
  let B n := softScaledBlock (prescribedBlock A c true 2 3) (b n)
  have hi (n) : SoftAngularInput (permutedShellSet U) M (f n) := hinput _ (hu n)
  obtain ⟨hmem,hlim⟩ := softAngular_norm (c := c) (B := B) h'.1.isClosed hQ hδ hleg
    (fun k hk => (hcone k hk).1) hb hC hM (hb.eventually hB) hD hi hi
    (fun hp i => softAngularInput_close hF hu hp i) (by
      filter_upwards [ae_restrict_mem hQ.measurableSet,ae_restrict_of_ae softShellAlignment]
        with k hk hgap
      obtain ⟨hP,hl⟩ := hcone k hk
      filter_upwards [hgap hP hl] with θ hg hp i j
      exact (softPoleImage_limit hA h' hk.1 hP hl hp hg i j).comp hb)
  obtain ⟨n,hn,hLp⟩ := ((hlim.eventually_lt_const hε).and hmem).exists
  dsimp only [B,f] at hn hLp
  rw [softAngularImage_residue c _ (b n)] at hn hLp
  apply hbad n
  refine ⟨hn,?_⟩
  intro v hv hv₁
  let g := softAngularImage (B n) (b n) (f n)
  let Z := formed c (b n) none (u n)
  let J (w : Sector 3) := fun k => (onShell k : ℂ) * ∑ j, conj (v k j) * w k j
  have hJ : J (g - Z) = J g - J Z := by
    funext k
    simp only [J,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  have hiZ : Integrable (J Z) := (soft_formed_pair hUV hF (hu n) hr hv (b n)).1 none
  have hi : Integrable (J (g - Z)) := softBand_pairing_integrable c hv hδ hleg hLp
  have hig : Integrable (J g) := by
    rw [hJ] at hi
    simpa only [sub_add_cancel] using hi.add hiZ
  have he : softRead v g - softRead v Z = ∫ k, J (g - Z) k := by
    rw [hJ]
    exact (integral_sub hig hiZ).symm
  change ‖softRead v g - softRead v Z‖ < ε
  rw [he]
  exact (softBand_pairing_le c hv hδ hleg hv₁ hLp).trans_lt hn

end QG.Scalar.Scattering
