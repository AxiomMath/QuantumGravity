import QG.Scalar.Scattering.LateTime.Waves.LateInverseIteration
import QG.Scalar.Scattering.LateTime.Waves.LateSingleFlight
import QG.Scalar.Scattering.Products.LateSingleReturn
import QG.Scalar.Scattering.DatedPackets.DatedResidueBall

/-! Approximate the inverse of the physical pole by finitely many
regular corrections. The Taylor order is fixed before the annulus.
Both support endpoints are preserved, including under iteration. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition QG.Scalar.Integration.RegisteredSplitting Canonical.RadialGroup

variable {N : ℕ} {c : Constants} {windows : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {U : Fin 2 → ℕ → Op x.H}
    {T : Op x.H} {Z Q : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}
    {p : Packets x} {f : Factors x} {w : Field x} {A : CollisionData} {full : Bool}

/-- The degree of the inverse leg floor after k corrections, each
using the same degree-k single-particle return. -/
def lateInverseCost (k : ℕ) := (15+2*lateColourCost k)*(k+1)

private theorem lateRegularInverse_small {σ J : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) (1/2))
    (hJ : 0 ≤ J) (hsmall : (1+J)*σ ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    σ^2 + J*σ^(k+1) ≤ σ := by
  have h₁ : σ ≤ 1 := hσ.2.trans (by norm_num)
  calc
    _ ≤ σ^2 + J*σ^2 := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hσ.1.le h₁ (by omega)) hJ)
    _ = (1+J)*σ*σ := by ring
    _ ≤ σ := mul_le_of_le_one_left hσ.1.le hsmall

set_option maxHeartbeats 1100000 in
/-- A regular raw input with bounded norm, retained original support
and inverse error of the full Taylor order. The clip hypotheses are
only the ones needed for a single cut and its degree-k polynomial. -/
theorem DatedRotation.late_regular_inverse (hΓ : DatedRotation x S Z Γ)
    (z : Residues p f w) (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar)
    (hvac : z.vacuum = fun j g => x.J (cutMark (lateShear c) S B j g))
    (ha : Assigned x f) (hgen : GeneratorLaw p A full) (hR : RadialEnds f)
    (hreg : f.regular = Z.trans Q) (hs : Scheduled W j₀ windows) (hd : 25 ≤ windows.d)
    (hU : ∀ i, windows.DatedWindow C (ramp c) (profile c) S (U i))
    (hl : ∀ i, windows.DatedLimit x S i (U i) (Γ i))
    {k : ℕ} (hk : 1 ≤ k) {E : ℝ} (hE : 0 < E)
    (hfix : ∀ V ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x E v → finiteCount x (2+k) v → V v = v) :
    ∃ P ≥ (0 : ℝ), ∃ R ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {δ b D : ℝ}, δ ∈ Ioc (0 : ℝ) 1 → b ∈ Ioc (0 : ℝ) 1 →
      2*(c.hbar*b) ≤ c.hbar*(1/L) → 0 ≤ D →
      ∀ (j : MarkKind) {a : Amp}, LateLeg a δ D →
      (∀ q, a q ≠ 0 → ‖q‖ ∈ Icc δ (b^2/32)) →
      ∃ g : Amp, LateLeg g δ (P*D/δ^lateInverseCost k) ∧
        (∀ q, g q ≠ 0 → ‖q‖ ∈ Icc δ (b^2/32)) ∧ normAmp g ≤ 2*normAmp a ∧
        normAmp (a - z.z j g) ≤ R*(L ^ (-1/2 : ℝ))^(k+1)*normAmp a := by
  obtain ⟨P,hP,hflight⟩ := hΓ.late_single_flight p hT B hF hs hd hU hl k
  let J := 3*((k : ℝ)+2)*(17/16)
  have hJ : 0 ≤ J := by unfold J; positivity
  let m := 15+2*lateColourCost k
  have ht : Tendsto (fun L : ℝ => L ^ (-1/2 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)
  have ht' := ht.const_mul (1+J)
  rw [mul_zero] at ht'
  refine ⟨(P+2)^(k+1),by positivity,1+(k+1:ℝ)*J,by positivity,?_⟩
  filter_upwards [hflight,hΓ.late_return z hT B hF hvac ha hgen hR hreg k hE hfix,
      datedResidue_ball z zero_lt_one, ht.eventually_le_const (by norm_num : (0 : ℝ) < 1/2),
      ht'.eventually_le_const zero_lt_one,eventually_gt_atTop (0 : ℝ)]
    with L hflight' hret hball hhalf hsmall hL δ b D hδ hb hscale hD j a hleg hband
  let σ := L ^ (-1/2 : ℝ)
  have hσ : σ ∈ Ioc (0 : ℝ) (1/2) := ⟨Real.rpow_pos_of_pos hL _,hhalf⟩
  have hσ' := hσ.1
  have hδ' := hδ.1
  have hprice : b^2/32 ≤ 1/L := by
    have hb₀ := hb.1
    have hb' : 2*b ≤ 1/L := (mul_le_mul_iff_right₀ c.quantum).mp
      ((show c.hbar*(2*b) = 2*(c.hbar*b) by ring).trans_le hscale)
    linarith only [hb',hb₀,mul_le_mul_of_nonneg_left hb.2 hb₀.le]
  have hstep {D : ℝ} (hD : 0 ≤ D) {g : Amp} (hg : LateLeg g δ D)
      (hgs : ∀ q, g q ≠ 0 → ‖q‖ ∈ Icc δ (b^2/32)) :
      ∃ y : Amp, LateLeg y δ ((P/δ^m)*D) ∧ (∀ q, y q ≠ 0 → ‖q‖ ∈ Icc δ (b^2/32)) ∧
        normAmp (g-y) ≤ σ*normAmp g ∧
        ‖p.single (z.z j g) - p.single y‖ ≤ J*σ^(k+1)*normAmp g := by
    obtain ⟨y,hy,hys,heq⟩ := hflight' hδ hb hscale hD j hg hgs
    have hlow := (late_cut_low p hT B hF hδ hb j hg.valid hgs).1
    have hclose : ‖p.single (z.z j g) - p.single y‖ ≤ J*σ^(k+1)*normAmp g := by
      rw [← heq]
      exact (hret j g hg.valid (boundedEnergy_mono hscale hlow)).2.2.2.trans_eq
        (by unfold σ J; ring)
    rw [div_mul_eq_mul_div]
    refine ⟨y,hy,hys,?_,hclose⟩
    have hband' : inBand 0 (1/L) g := Eventually.of_forall fun q hout => by
      by_contra hne
      exact hout ⟨norm_nonneg _,(hgs q hne).2.trans hprice⟩
    have hnear := hball j g hg.valid hband'
    have hz := (z.positive j g hg.valid).1
    have hpw : L ^ (-2 + (1:ℝ)) = σ^2 := by
      rw [pow_two, ← Real.rpow_add hL]
      norm_num
    rw [hpw,← single_norm p (amplitude_sub hz hg.valid),single_sub p hz hg.valid,
      norm_sub_rev] at hnear
    rw [← single_norm p (amplitude_sub hg.valid hy.valid),single_sub p hg.valid hy.valid]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (p.single (z.z j g)) _).trans
      ((add_le_add hnear hclose).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (lateRegularInverse_small hσ hJ hsmall hk) (Real.sqrt_nonneg _)
  obtain ⟨g,hg,hgb,hgN,hgE⟩ := late_inverse_iteration z j (by positivity : 0 ≤ P/δ^m)
    (by positivity : 0 ≤ J*σ^(k+1)) ⟨hσ.1.le,hσ.2⟩ hstep k hD hleg hband
  refine ⟨g,hg.mono ?_,hgb,hgN,hgE.trans_eq (by unfold σ; ring)⟩
  have hm := pow_le_one₀ hδ.1.le hδ.2 (n := m)
  have hle : P/δ^m+2 ≤ (P+2)/δ^m := by
    rw [add_div]
    exact add_le_add le_rfl (le_div_self (by norm_num) (pow_pos hδ.1 _) hm)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle (k+1)) hD).trans_eq ?_
  rw [div_pow,div_mul_eq_mul_div,← pow_mul]
  rfl

end QG.Scalar.Scattering
