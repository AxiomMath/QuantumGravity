import QG.Scalar.Measurements.Survey.Apparatus.PilotBondiFace
import QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTTLabel
import Mathlib.Topology.Order.IntermediateValue

/-! An open annular part of the original causal diamond on the geometry under test. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Canonical
open private radialADM_pair from QG.Scalar.Measurements.Survey.Apparatus.PilotBondiFace

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b : ℝ} {z : Label} {G : Canonical.Null.Diamond e b z}

private theorem pilotRadialADM_verticalPiece (A : PilotRadialADM G)
    {s t : ℝ} {q : Space3} (hst : s ≤ t) (hq : 0 < ‖q‖)
    (hTube : ∀ a ∈ Icc s t, a ∈ G.slab ∧ (a,‖q‖) ∈ A.region ∧
      |A.shift (a,‖q‖)| ≤ A.lightSpeed (a,‖q‖)) :
    causalPiece G.g G.slab (s,q) (t,q) := by
  let date (u : ℝ) := s + (t-s) * u
  let f (u : ℝ) : Four := (date u,q)
  refine ⟨f, by simp [f,date], by simp [f,date], by dsimp [f,date]; fun_prop, ?_⟩
  intro u hu
  have hDate : date u ∈ Icc s t := by
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hst) hu.1)
    · change s + (t-s) * u ≤ t
      nlinarith only [mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr hst)]
  let p := (date u,‖q‖)
  obtain ⟨hSlab,hA,hShift⟩ := hTube _ hDate
  have hDeriv : HasDerivAt f (t-s, (0 : Space3)) u := by
    simpa [f,date,Function.comp_def] using
      ((hasDerivAt_const u s).add ((hasDerivAt_id u).const_mul (t-s))).prodMk
        (hasDerivAt_const u q)
  refine ⟨hSlab, by rw [hDeriv.deriv]; exact sub_nonneg.mpr hst, ?_⟩
  have hψ := A.ψ_pos p hA
  have hN := A.lapse_pos p hA
  have hSq : A.shift p ^ 2 ≤ A.lightSpeed p ^ 2 := by
    rw [← sq_abs (A.shift p)]
    exact (sq_le_sq₀ (abs_nonneg _) (div_pos hN (by positivity)).le).mpr hShift
  have hBound : A.ψ p ^ 4 * A.shift p ^ 2 ≤ A.lapse p ^ 2 := calc
    _ ≤ A.ψ p ^ 4 * A.lightSpeed p ^ 2 := mul_le_mul_of_nonneg_left hSq (by positivity)
    _ = _ := by
      unfold PilotRadialADM.lightSpeed
      field_simp
  rw [hDeriv.deriv, show f u = (date u,q) from rfl, A.metric _ _ hA hq,
    show ((t-s,0) : Four) = (t-s,(0 : ℝ) • grazingUnitRadius q) by simp,
    radialADM_pair _ _ _ (grazingUnitRadius_norm (norm_pos_iff.mp hq))]
  change -(A.lapse p ^ 2) * (t-s)^2 +
    A.ψ p ^ 4 * (0 + A.shift p * (t-s))^2 ≤ 0
  calc
    _ = (A.ψ p ^ 4 * A.shift p ^ 2 - A.lapse p ^ 2) * (t-s)^2 := by ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hBound) (sq_nonneg _)

private theorem pilotBondi_radius_antitone_of_shift {A : PilotRadialADM G} (F : PilotBondiFace A)
    {T : ℝ} (hTF : T < F.time)
    (hShift : ∀ s ∈ Icc 0 T, |A.shift (s,F.radius s)| ≤ A.lightSpeed (s,F.radius s)) :
    AntitoneOn F.radius (Icc 0 T) := by
  have hD (s : ℝ) (hs : s ∈ Icc 0 T) := F.deriv_radius s
    ⟨(neg_lt_zero.mpr F.time_pos).trans_le hs.1, hs.2.trans_lt hTF⟩
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun s hs => (hD s hs).continuousAt.continuousWithinAt) ?_ ?_
  · exact fun s hs => (hD s (interior_subset hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [(hD s (interior_subset hs)).deriv]
    exact neg_nonpos.mpr (by linarith only [(abs_le.mp (hShift s (interior_subset hs))).1])

/-- A point strictly within the two radial crossing ranges lies in the
interior of the canonical two-tip causal relation. The past sphere must
be attached to the canonical past tip on the same metric. The upper
sphere is the original Bondi face of that metric. -/
theorem pilotBondi_radialBand_subset_domain {A : PilotRadialADM G} (F : PilotBondiFace A)
    {a T lo hi : ℝ} (ha : a ≤ 0) (hTF : T < F.time) (hlo : 0 ≤ lo)
    (hSlab : Icc a T ⊆ G.slab) (hTube : Icc a T ×ˢ Ioo lo hi ⊆ A.region)
    (hShift : ∀ s ∈ Icc a T, ∀ r, (s,r) ∈ A.region →
      |A.shift (s,r)| ≤ A.lightSpeed (s,r))
    (lowerRadius : ℝ → ℝ) (hLower : ContinuousOn lowerRadius (Icc a 0)) (hRim : lowerRadius 0 = b)
    (hPast : ∀ s ∈ Icc a 0, ∀ n : Space3, ‖n‖ = 1 →
      Reaches G.g G.slab (G.past,0) (s,lowerRadius s • n))
    {p : Four} (ht : p.1 ∈ Ioo 0 T) (hr : ‖p.2‖ ∈ Ioo lo hi)
    (hBottom : max (lowerRadius a) (F.radius T) < ‖p.2‖) (hTop : ‖p.2‖ < min b (F.radius p.1)) :
    p ∈ G.domain := by
  let U : Set Four := {p | p.1 ∈ Ioo 0 T ∧ ‖p.2‖ ∈ Ioo lo hi ∧
    max (lowerRadius a) (F.radius T) < ‖p.2‖ ∧ ‖p.2‖ < min b (F.radius p.1)}
  have hFace (s : ℝ) (hs : s ∈ Icc 0 T) := F.deriv_radius s
    ⟨(neg_lt_zero.mpr F.time_pos).trans_le hs.1, hs.2.trans_lt hTF⟩
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr (by
    intro q hq
    obtain ⟨hqDate,hqRadius,hqBottom,hqTop⟩ := hq
    have hF := (hFace _ (Ioo_subset_Icc_self hqDate)).continuousAt.comp continuousAt_fst
    have hDate : ∀ᶠ w : Four in 𝓝 q, w.1 ∈ Ioo 0 T :=
      (isOpen_Ioo.preimage continuous_fst).mem_nhds hqDate
    have hRadius : ∀ᶠ w : Four in 𝓝 q, ‖w.2‖ ∈ Ioo lo hi :=
      (isOpen_Ioo.preimage continuous_snd.norm).mem_nhds hqRadius
    have hBottom : ∀ᶠ w : Four in 𝓝 q, max (lowerRadius a) (F.radius T) < ‖w.2‖ :=
      (isOpen_lt continuous_const continuous_snd.norm).mem_nhds hqBottom
    have hUpper : ∀ᶠ w : Four in 𝓝 q, ‖w.2‖ < min b (F.radius w.1) :=
      continuousAt_snd.norm.eventually_lt (continuousAt_const.min hF) hqTop
    exact hDate.and (hRadius.and (hBottom.and hUpper)))
  rw [G.diamond]
  refine interior_maximal ?_ hU (show p ∈ U from ⟨ht,hr,hBottom,hTop⟩)
  intro q hq
  obtain ⟨hqDate,hqRadius,hqBottom,hqTop⟩ := hq
  let r := ‖q.2‖
  let n := grazingUnitRadius q.2
  have hPos : 0 < r := hlo.trans_lt hqRadius.1
  have hn : ‖n‖ = 1 := grazingUnitRadius_norm (norm_pos_iff.mp hPos)
  have hqEq : r • n = q.2 := by
    rw [show n = r⁻¹ • q.2 from rfl, smul_smul, mul_inv_cancel₀ hPos.ne', one_smul]
  obtain ⟨s,hs,hsR⟩ := intermediate_value_Icc ha hLower
    (show r ∈ Icc (lowerRadius a) (lowerRadius 0) from
      ⟨((le_max_left _ _).trans_lt hqBottom).le, hRim.symm ▸ (hqTop.trans_le (min_le_left _ _)).le⟩)
  have hFC : ContinuousOn F.radius (Icc q.1 T) := fun u hu =>
    (hFace u ⟨hqDate.1.le.trans hu.1,hu.2⟩).continuousAt.continuousWithinAt
  obtain ⟨u,hu,huR⟩ := intermediate_value_Icc' hqDate.2.le hFC
    (show r ∈ Icc (F.radius T) (F.radius q.1) from
      ⟨((le_max_right _ _).trans_lt hqBottom).le, (hqTop.trans_le (min_le_right _ _)).le⟩)
  have hTubeAt (s' : ℝ) (hs' : s' ∈ Icc a T) :
      s' ∈ G.slab ∧ (s',‖q.2‖) ∈ A.region ∧
        |A.shift (s',‖q.2‖)| ≤ A.lightSpeed (s',‖q.2‖) := by
    have hin : (s',‖q.2‖) ∈ A.region :=
      hTube (show (s',‖q.2‖) ∈ Icc a T ×ˢ Ioo lo hi from ⟨hs',hqRadius⟩)
    exact ⟨hSlab hs',hin,hShift s' hs' _ hin⟩
  have hL := pilotRadialADM_verticalPiece A (hs.2.trans hqDate.1.le) hPos
    (fun t ht => hTubeAt t ⟨hs.1.trans ht.1, ht.2.trans hqDate.2.le⟩)
  have hR := pilotRadialADM_verticalPiece A hu.1 hPos
    (fun t ht => hTubeAt t ⟨ha.trans (hqDate.1.le.trans ht.1), ht.2.trans hu.2⟩)
  have hPast' := hPast s hs n hn
  have hFuture := (F.futureBoundary ⟨hqDate.1.le.trans hu.1, hu.2.trans_lt hTF⟩ hn).1
  rw [hsR,hqEq] at hPast'
  rw [huR,hqEq] at hFuture
  exact ⟨hPast'.tail hL, hFuture.head hR⟩

open Canonical.StationSources

/-- The actual causal-domain supplier for both stationary reciprocal
banks. The direction and geometry under test are those of the original
diamond. The two errors in the upper radial comparison are spent at
each powered point before applying the annular causal argument. -/
theorem pilotGrazing_banks_subset_domain {A : PilotRadialADM G} (F : PilotBondiFace A)
    {a T lo hi : ℝ} (ha : a ≤ 0) (hT : 0 < T) (hTF : T < F.time) (hlo : 0 ≤ lo)
    (hSlab : Icc a T ⊆ G.slab) (hTube : Icc a T ×ˢ Ioo lo hi ⊆ A.region)
    (hShift : ∀ s ∈ Icc a T, ∀ r, (s,r) ∈ A.region →
      |A.shift (s,r)| ≤ A.lightSpeed (s,r))
    (lowerRadius : ℝ → ℝ) (hLower : ContinuousOn lowerRadius (Icc a 0)) (hRim : lowerRadius 0 = b)
    (hPast : ∀ s ∈ Icc a 0, ∀ n : Space3, ‖n‖ = 1 →
      Reaches G.g G.slab (G.past,0) (s,lowerRadius s • n))
    {y : ℝ → Space3} {R : ℝ → ℝ} {u : ℝ → ℝ} {date : Bool → ℝ}
    {S : Set Space3} {ℓ depth : ℝ} {N : ℕ} (hN : 0 < N) (hDepth : 0 < depth)
    (hDates : ∀ side, bumpDates u (date side) ⊆ Ioo 0 T)
    (hRadial : ∀ side t, t ∈ bumpDates u (date side) →
      ∀ q ∈ grazingDilatedSupport S (y (date side)) ℓ,
        ‖q‖ ∈ Ioo lo hi ∧ max (lowerRadius a) (F.radius T) < ‖q‖)
    (hRay : ∀ side t, t ∈ bumpDates u (date side) →
      depth / (2*N) ≤ R t - ‖y t‖)
    (hFace : ∀ side t, t ∈ bumpDates u (date side) →
      |F.radius t - R t| ≤ depth / (8*N))
    (hSupport : ∀ side t, t ∈ bumpDates u (date side) →
      ∀ q ∈ grazingDilatedSupport S (y (date side)) ℓ, dist q (y t) ≤ depth / (8*N)) :
    ∀ side, bumpDates u (date side) ×ˢ grazingDilatedSupport S (y (date side)) ℓ ⊆ G.domain := by
  have hAnti := pilotBondi_radius_antitone_of_shift F hTF (fun t ht =>
    hShift t ⟨ha.trans ht.1,ht.2⟩ _ (F.inside t
      ⟨(neg_lt_zero.mpr F.time_pos).trans_le ht.1, ht.2.trans_lt hTF⟩))
  rintro side ⟨t,q⟩ ⟨ht,hq⟩
  have ht' := hDates side ht
  obtain ⟨hqAnn,hqBottom⟩ := hRadial side t ht q hq
  have hNorm := (dist_norm_norm_le q (y t)).trans (hSupport side t ht q hq)
  rw [Real.dist_eq,abs_le] at hNorm
  have hF := (abs_le.mp (hFace side t ht)).1
  have hGap := hRay side t ht
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hScale : depth / (2*(N:ℝ)) = 4 * (depth / (8*(N:ℝ))) := by field_simp; ring
  have hPos : 0 < depth / (8*(N:ℝ)) := by positivity
  have hUpper : ‖q‖ < F.radius t := by
    rw [hScale] at hGap
    linarith only [hNorm.2,hF,hGap,hPos]
  refine pilotBondi_radialBand_subset_domain F ha hTF hlo hSlab hTube hShift lowerRadius hLower hRim hPast
    ht' hqAnn hqBottom (lt_min ?_ ?_)
  · have hB := hAnti ⟨le_rfl,hT.le⟩ (Ioo_subset_Icc_self ht') ht'.1.le
    rw [F.initial_radius] at hB
    exact hUpper.trans_le hB
  · exact hUpper

end QG.Scalar.Laboratory.NativePilotAdmission
