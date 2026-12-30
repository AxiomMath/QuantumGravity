import QG.Scalar.Scattering.Radial.SoftPoleValue
import QG.Scalar.Scattering.Radial.SoftAngularPlateau
import QG.Scalar.Scattering.SoftLimits.Packets.SoftPairAlignment
import QG.Scalar.Scattering.PhaseSpace.PairConservation
import QG.Scalar.Scattering.Shifts.SoftShiftImage
import QG.Scalar.Scattering.Collision.Occupation.OccupationFibreIntegral

/-! Removing the moving angular caps in the physical last-slot block. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type*} {d : Filter ι} {a : ι → ℝ} {p : ι → Shell 2} {k : ι → Shell 3}
  {x : Shell 2} {y : Shell 3} {U V : Set (Shell 2)}

open private futureCone_add_null from QG.Scalar.Scattering.Collision.Occupation.OccupationFibreIntegral

private theorem soft_close_limit {X : Type*} [PseudoMetricSpace X] {u v : ι → X} {v₀ : X}
    {ε : ι → ℝ} (hv : Tendsto v d (𝓝 v₀)) (he : Tendsto ε d (𝓝 0))
    (hu : ∀ᶠ n in d, dist (u n) (v n) ≤ ε n) : Tendsto u d (𝓝 v₀) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (hu.mono fun n hn => (dist_triangle _ (v n) _).trans (add_le_add_left hn _)) ?_
  simpa only [zero_add] using he.add (tendsto_iff_dist_tendsto_zero.mp hv)

private theorem soft_nominal_limit (ha : Tendsto a d (𝓝[>] 0))
    (hk : Tendsto k d (𝓝 y)) (hUV : Hard U V) (hv : ∀ᶠ n in d, firstTwo (k n) ∈ V) :
    Tendsto (fun n => softNominalPair (softRecoilShell (a n) (k n))) d (𝓝 (firstTwo y)) := by
  obtain ⟨_, hV, δ, hδ, _, hlegs, _⟩ := hUV
  obtain ⟨C,_,b,hb,hq⟩ := softNominalPair_recoil V hV
    (fun v h => ordinary_total_future_of_mass_pos v (hδ.trans_le (hlegs v h).2))
  have hfirst := (softShift_coords hk).1
  have hlast : Tendsto (fun n => ‖a n ^ 5 • k n 2‖) d (𝓝 0) := by
    simpa using (((ha.mono_right nhdsWithin_le_nhds).pow 5).smul (tendsto_pi_nhds.mp hk 2)).norm
  have hbound := hlast.const_mul C
  rw [mul_zero] at hbound
  refine soft_close_limit hfirst hbound ?_
  filter_upwards [hv,hlast.eventually_le_const hb] with n hn hm
  have h₁ : firstTwo (softRecoilShell (a n) (k n)) = firstTwo (k n) := by
    funext j
    fin_cases j <;> rfl
  have h₂ : softRecoilShell (a n) (k n) 2 = a n ^ 5 • k n 2 := Fin.snoc_last _ _
  rw [← h₁,← h₂]
  exact (hq _ (h₁ ▸ hn) (h₂ ▸ hm)).2.2.2

/-- The filtered full coefficient, evaluated at a conserving pair and
a recoiling triple, tends to the same signed residue for either species. -/
theorem softPole_tendsto (A : CollisionData) (c : Constants) (hA : A.Rs ≤ 1/2)
    (ha : Tendsto a d (𝓝[>] 0)) (hp : Tendsto p d (𝓝 x)) (hk : Tendsto k d (𝓝 y))
    (hUV : Hard U V) (hx : x ∈ U) (hy : firstTwo y ∈ V)
    (ht : total x = total (firstTwo y)) (hl : y 2 ≠ 0)
    (hc : ∀ᶠ n in d, total (p n) = total (softRecoilShell (a n) (k n)))
    (hg : ∀ i, let t := signedLegs x (firstTwo y) i
      t.1 - ⟪t.2, unitDirection (y 2)⟫_ℝ ≠ 0)
    (i : Spins 2) (j : Spins 3) :
    Tendsto (fun n => softPoleValue A c (a n) (p n) (softRecoilShell (a n) (k n)) i j) d
      (𝓝 (softResidue c x (firstTwo y) (y 2) i j)) := by
  obtain ⟨δ,hδ,P,Q,hPQ,hP,hQ,_⟩ := softHardMargins hUV
  have hfirst := (softShift_coords hk).1
  have hu := (tendsto_iff_dist_tendsto_zero.mp hp).eventually_le_const hδ
  have hv := (tendsto_iff_dist_tendsto_zero.mp hfirst).eventually_le_const hδ
  have hv' : ∀ᶠ n in d, firstTwo (k n) ∈ Q := hv.mono fun n hn => hQ _ hy _ hn
  have hlast := tendsto_pi_nhds.mp hk 2
  have hlim := softResidue_tendsto c hp (soft_nominal_limit ha hk hPQ hv') hlast
    hUV hx hy ht hl hg i j
  have hplateau := softAngularPlateau A c hUV ha hp hk hx hy ht hl (by
    rintro (b | b) hb
    · exact hg (.inl b)
    · fin_cases b
      · exact hg (.inr 0)
      · exact hg (.inr 1)
      · exact (hb rfl).elim)
  have hpos := norm_pos_iff.mpr hl
  obtain ⟨C,_,hC⟩ := softPole_uniform A c hA hPQ (half_pos hpos) (show 0 < ‖y 2‖ + 1 by positivity)
  have hsmall := (softPole_vanish.comp ha).const_mul C
  rw [mul_zero] at hsmall
  refine soft_close_limit hlim hsmall ?_
  filter_upwards [ha.eventually hC,hu,hv',hc,hplateau,
    hlast.norm.eventually_const_le (half_lt_self hpos),
    hlast.norm.eventually_le_const (lt_add_one _)] with n hbound hn hn' he hw h₁ h₂
  obtain ⟨_,herr,hmask⟩ := hbound (k n) hn' ⟨h₁,h₂⟩ _ (hP _ hx _ hn) he i j
  rw [hmask (by rw [softRecoilShell_scale]; exact hw), Complex.ofReal_one,one_mul] at herr
  rw [dist_eq_norm]
  exact herr

/-- The incoming pair of the actual angular integral in hard units. -/
def softPolePair (a : ℝ) (k : Shell 3) (n : Angle) : Shell 2 :=
  boostedRestPair (total (softRecoilShell a k)) n

theorem softRecoilShell_limit (ha : Tendsto a d (𝓝[>] 0)) (hk : Tendsto k d (𝓝 y)) :
    Tendsto (fun b => softRecoilShell (a b) (k b)) d (𝓝 (Fin.snoc (firstTwo y) 0)) := by
  have hlast : Tendsto (fun b => a b ^ 5 • k b 2) d (𝓝 0) := by
    simpa using ((ha.mono_right nhdsWithin_le_nhds).pow 5).smul (softShift_coords hk).2
  apply tendsto_pi_nhds.mpr
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [softRecoilShell,Fin.snoc_last] using hlast
  · simpa only [softRecoilShell,Fin.snoc_castSucc] using
      (tendsto_pi_nhds.mp (softShift_coords hk).1 i)

theorem softRecoilShell_future {k : Shell 3} (h : total (firstTwo k) ∈ futureCone) (a : ℝ) :
    total (softRecoilShell a k) ∈ futureCone := by
  rw [softRecoilShell,total_shell_snoc]
  exact futureCone_add_null h _

theorem softPolePair_total {k : Shell 3} (h : total (firstTwo k) ∈ futureCone) (a : ℝ) (n : Angle) :
    total (softPolePair a k n) = total (softRecoilShell a k) :=
  total_boostedRestPair _ (softRecoilShell_future h a) n

private theorem softBoost_limit {P : ι → Four} {P₀ : Four} (ht : Tendsto P d (𝓝 P₀))
    (h : P₀ ∈ futureCone) (n : Angle) :
    Tendsto (fun b => boostedRestPair (P b) n) d (𝓝 (boostedRestPair P₀ n)) := by
  have hB := (continuousAt_boostedRestPair (z := (P₀,n)) h).tendsto
  simpa only [Function.comp_def] using hB.comp (ht.prodMk_nhds (tendsto_const_nhds (x := n)))

theorem softPolePair_limit (ha : Tendsto a d (𝓝[>] 0)) (hk : Tendsto k d (𝓝 y))
    (hy : total (firstTwo y) ∈ futureCone) (n : Angle) :
    Tendsto (fun b => softPolePair (a b) (k b) n) d (𝓝 (boostedRestPair (total (firstTwo y)) n)) := by
  obtain ⟨hfirst,hl⟩ := softShift_coords hk
  unfold softPolePair softRecoilShell
  exact softBoost_limit (softShiftShell_total ha hfirst hl) hy n

end QG.Scalar.Scattering
