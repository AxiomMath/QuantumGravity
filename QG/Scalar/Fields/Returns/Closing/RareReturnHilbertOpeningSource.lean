import QG.Scalar.Fields.Returns.Closing.RareReturnInstalledOpeningGap
import QG.Scalar.Fields.Returns.Gap.RareReturnGapRotationRemainder

/-! The carried scalar splitting source on the original completed carrier. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private free_wave from QG.Scalar.Fields.Returns.Closing.RareReturnColumn
open private pair_character freeFlight_cis from QG.Scalar.Fields.Returns.Closing.RareReturnPairTransport
open private tensorScalarSector tensorScalarValue tensorScalarSector_sub from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private wave_sub_ae from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private cutDyad from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private stoneOrbit_continuous from QG.Scalar.Fields.Returns.Gap.RareReturnGapRotationRemainder

private abbrev GapKernel := Space3 × Space3 → Axis → Axis → ℂ

/-- The energy difference between the free outgoing momenta and their total
momentum. The observable is diagonal in each original Fock sector. -/
private def openingGapObservable : ShellObservable ℝ where
  value _ k := (∑ j, ‖k j‖) - ‖∑ j, k j‖
  measurable _ := by fun_prop
  perm _ σ k := by
    change (∑ j, ‖k (σ j)‖) - ‖∑ j, k (σ j)‖ = _
    rw [Equiv.sum_comp σ (fun j => ‖k j‖), Equiv.sum_comp σ k]

private theorem openingGapObservable_two (k : Shell 2) :
    openingGapObservable.value 2 k = rareSplitGap (k 0,k 1) := by
  simp only [openingGapObservable, Fin.sum_univ_two, rareSplitGap]

private theorem openingGap_filter_support (cut : ShearCut) (D : RareGapCut)
    {L : ℝ} (hL : 0 < L) (q : Space3 × Space3) (hq : rareGapFilter cut D L q ≠ 0) :
    ‖q.1‖ + ‖q.2‖ ≤ 2*L := by
  obtain ⟨n, hn⟩ : ∃ n, rareReturn_gapShell cut D n (L⁻¹ • q) ≠ 0 := by
    by_contra! h
    apply hq
    change (∑' n, rareReturn_gapShell cut D n (L⁻¹ • q)) = 0
    simp only [h, tsum_zero]
  have hb (i : Fin 3) : ‖planeTriple q i‖ ≤ L := by
    have h := ((rareReturn_gapShell_comoving_support cut D n hL q hn).1 i).2
    have ht : (1 : ℝ) ≤ cutDyad D.first n := one_le_pow₀ (by norm_num)
    exact h.le.trans (mul_le_of_le_one_right hL.le (inv_le_one_of_one_le₀ ht))
  have h₀ : ‖q.1‖ ≤ L := hb 0
  have h₁ : ‖q.2‖ ≤ L := hb 1
  linarith

private theorem openingGap_kernel_zero (c : Constants) (cut : ShearCut) (D : RareGapCut)
    {L : ℝ} (hL : 0 < L) (f : Amp) (q : Space3 × Space3) (hq : 2*L < ‖q.1‖ + ‖q.2‖)
    (i j : Axis) : rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) f q i j = 0 := by
  have hG : rareGapFilter cut D L q = 0 :=
    not_not.mp fun hz => hq.not_ge (openingGap_filter_support cut D hL q hz)
  simp only [rareReturn_openingPairKernel, Pi.zero_apply, hG, Complex.ofReal_zero,
    zero_mul, add_zero, mul_zero]

private theorem openingGap_sector_zero {H : Hilbert} (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) {L : ℝ} (hL : 0 < L) (f : Amp) {v : H.E}
    (hv : S.wave 2 v =ᵐ[volume] rareReturn_openingPairSector c 0 (rareGapFilter cut D L) f)
    (hv₀ : ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0) (n : ℕ) :
    ∀ᵐ k ∂volume, 2*c.hbar*L < (freeTotal c.hbar k).1 → S.wave n v k = 0 := by
  by_cases hn : n = 2
  · subst n
    filter_upwards [hv] with k hk hE
    have hb : 2*L < ‖k 0‖ + ‖k 1‖ := by
      rw [freeTotal_time, Fin.sum_univ_two, ← mul_add, show 2*c.hbar*L = c.hbar*(2*L) by ring] at hE
      exact lt_of_mul_lt_mul_left hE c.quantum.le
    have hb' : 2*L < ‖k 1‖ + ‖k 0‖ := by rwa [add_comm]
    rw [hk]
    funext s
    rcases h₀ : s 0 with ⟨i, j⟩ | a <;> rcases h₁ : s 1 with ⟨m, n⟩ | b
    all_goals simp only [rareReturn_openingPairSector, tensorScalarSector, tensorScalarValue,
      h₀, h₁, Pi.zero_apply]
    · rw [openingGap_kernel_zero c cut D hL f (k 0,k 1) hb, zero_div]
    · rw [show (k 0, k 1).swap = (k 1, k 0) from rfl,
        openingGap_kernel_zero c cut D hL f (k 1,k 0) hb', zero_div]
  · exact (hv₀ n hn).mono fun _ hk _ => hk

private theorem openingGap_sector_mul (K : GapKernel) (m : Space3 × Space3 → ℂ)
    (hm : ∀ q, m q.swap = m q) (k : Shell 2) :
    tensorScalarSector (fun q i j => m q * K q i j) k = m (k 0,k 1) • tensorScalarSector K k := by
  funext s
  have hSwap : m (k 1, k 0) = m (k 0, k 1) := hm (k 0,k 1)
  rcases h₀ : s 0 with ⟨i,j⟩ | a <;> rcases h₁ : s 1 with ⟨p,q⟩ | b <;>
    simp [tensorScalarSector, tensorScalarValue, h₀, h₁, Pi.smul_apply, smul_eq_mul,
      hSwap, mul_div_assoc]

private theorem openingGap_symm (q : Space3 × Space3) : rareSplitGap q.swap = rareSplitGap q := by
  simp only [rareSplitGap, Prod.fst_swap, Prod.snd_swap]
  rw [add_comm ‖q.2‖, add_comm q.2]

private theorem openingGap_flight (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (L T : ℝ) (f : Amp) (q : Space3 × Space3) (i j : Axis) :
    rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) (freeFlight T f) q i j =
      cis (-T*‖q.1+q.2‖) * rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) f q i j := by
  simp only [rareReturn_openingPairKernel, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
    zero_add, freeFlight_cis]
  ring

private theorem openingGap_cis_add (a b : ℝ) : cis a * cis b = cis (a+b) := by
  rw [cis, cis, cis, ← Complex.exp_add, Complex.ofReal_add, mul_add]

private theorem openingGap_phase (T σ : ℝ) (q : Space3 × Space3) :
    cis (-T*(‖q.1‖+‖q.2‖))*cis (T*σ*rareSplitGap q) =
      cis (-(T-T*σ)*(‖q.1‖+‖q.2‖))*cis (-(T*σ)*‖q.1+q.2‖) := by
  rw [openingGap_cis_add, openingGap_cis_add, rareSplitGap]
  congr 1
  ring

private def gapClip (B e : ℝ) : ℝ := min B (max 0 e)

private theorem gapClip_eq {B e : ℝ} (h₀ : 0 ≤ e) (hB : e ≤ B) : gapClip B e = e := by
  simp [gapClip, max_eq_right h₀, min_eq_right hB]

private theorem openingGap_clip_borel {B : ℝ} (hB : 0 ≤ B) :
    IsBoundedBorel (fun e => (gapClip B e : ℂ)) := by
  refine ⟨by unfold gapClip; fun_prop, B, fun e => ?_⟩
  unfold gapClip
  rw [Complex.norm_real, Real.norm_of_nonneg (le_min hB (le_max_left 0 e))]
  exact min_le_left _ _

private theorem openingGap_power_borel {B p : ℝ} (hB : 0 ≤ B) (hp : 0 ≤ p) :
    IsBoundedBorel (fun e => powerSymbol p (gapClip B e)) := by
  refine ⟨(powerMeas p).comp (by unfold gapClip; fun_prop), (1+B)^p, fun e => ?_⟩
  have hClip : 0 ≤ gapClip B e := le_min hB (le_max_left 0 e)
  unfold QG.Spectral.powerSymbol
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact Real.rpow_le_rpow (by positivity) (add_le_add_right (min_le_left _ _) _) hp

private theorem openingGap_power_on_support {H : Hilbert} (S : Sectors H) (c : Constants)
    {B p : ℝ} (hB : 0 ≤ B) (hp : 0 ≤ p) (v : H.E)
    (hv : ∀ n, ∀ᵐ k ∂volume, B < (freeTotal c.hbar k).1 → S.wave n v k = 0) :
    Graph ((S.fock c.hbar).energy.power p) v
      ((S.fock c.hbar).energy.bounded (fun e => powerSymbol p (gapClip B e)) v) := by
  change Graph ((S.fock c.hbar).energy.mult (QG.Spectral.powerSymbol p)) _ _
  rw [S.energy_graph (QG.Spectral.powerMeas p)]
  intro n
  have hw := (S.energy_graph (openingGap_power_borel hB hp).1 _ _).mp
    (graphBounded (S.fock c.hbar).energy (openingGap_power_borel hB hp) v)
  filter_upwards [hw n, hv n] with k hk hz
  rw [hk]
  by_cases hE : (freeTotal c.hbar k).1 ≤ B
  · have h₀ : 0 ≤ (freeTotal c.hbar k).1 := by
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun _ _ => mul_nonneg c.quantum.le (norm_nonneg _)
    rw [gapClip_eq h₀ hE]
  · rw [hz (lt_of_not_ge hE), smul_zero, smul_zero]

/-- The physical scalar-to-mixed vertex on the signed carried opening orbit. -/
def rareReturn_hilbertOpeningSourceKernel (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (L T : ℝ) (f : Amp) (σ : ℝ) : GapKernel := fun q i j =>
  cis (-(T-T*σ)*(‖q.1‖+‖q.2‖)) * ((rareGapFilter cut D L q : ℂ) *
    relativeEntry_wickShell_physicalVertex c (tt i j) sc sc (wickVertexPlane q) *
    freeFlight (T*σ) f (q.1+q.2) sc / (L : ℂ))

private theorem openingSourceKernel_eq (c : Constants) (cut : ShearCut) (D : RareGapCut)
    {L : ℝ} (hL : 0 < L) (T : ℝ) (f : Amp) (σ : ℝ) (q : Space3 × Space3) (i j : Axis) :
    rareReturn_hilbertOpeningSourceKernel c cut D L T f σ q i j =
      (((c.hbar / L : ℝ) : ℂ) * cis (-T*(‖q.1‖+‖q.2‖)) *
        cis (T*σ*rareSplitGap q) * (rareSplitGap q : ℂ)) *
          rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) f q i j := by
  by_cases hq : q.1 = 0
  · have hδ : rareSplitGap q = 0 := by simp [rareSplitGap, hq]
    have hG := rareReturn_gapFilter_zero cut D hL hδ
    simp only [rareReturn_hilbertOpeningSourceKernel, hG, Complex.ofReal_zero, zero_mul, zero_div, mul_zero, hδ]
  · rw [rareReturn_hilbertOpeningSourceKernel, relativeEntry_wickShell_physicalScalarIncident_plane c q i j hq,
      ← rareReturn_openingGap_energyKernel c cut D hL,
      openingGap_flight]
    calc
      _ = (cis (-(T-T*σ)*(‖q.1‖+‖q.2‖)) * cis (-(T*σ)*‖q.1+q.2‖)) *
          (((c.hbar / L : ℝ) : ℂ) * (rareSplitGap q : ℂ) *
            rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) f q i j) := by
        push_cast
        ring
      _ = _ := by rw [← openingGap_phase]; ring

/-- The literal physical source of the scalar opening correction has a
continuous lift on the original comoving Fock carrier. Its normalized
signed Duhamel integral is the canonical pure gap vector, and at every
fixed scale the source and endpoint have all nonnegative outgoing energy
orders on the same carrier. -/
theorem rareReturn_exists_hilbert_opening_source {H : Hilbert} (S : Sectors H)
    (c : Constants) (cut : ShearCut) (D : RareGapCut) {L : ℝ} (hL : 0 < L)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)) :
    let E := (S.fock c.hbar).energy
    ∃ source : ℝ → H.E, Continuous source ∧
      (∀ σ, S.wave 2 (source σ) =ᵐ[volume]
        tensorScalarSector (rareReturn_hilbertOpeningSourceKernel c cut D L T (amplitude c.hbar z) σ)) ∧
      (∀ σ n, n ≠ 2 → S.wave n (source σ) =ᵐ[volume] 0) ∧
      let G := ∫ σ in (0 : ℝ)..1, (-(L*T)/c.hbar) • (Complex.I • source σ)
      (S.wave 2 G =ᵐ[volume] filteredRarePairSector c (closingPulse c T z hz) 0 (rareGapFilter cut D L)) ∧
      (∀ n, n ≠ 2 → S.wave n G =ᵐ[volume] 0) ∧
      ∀ p : ℝ, 0 ≤ p → ∃ y : ℝ → H.E, Continuous y ∧
        (∀ σ, Graph (E.power p) (source σ) (y σ)) ∧
        Graph (E.power p) G (∫ σ in (0 : ℝ)..1, (-(L*T)/c.hbar) • (Complex.I • y σ)) := by
  let f := amplitude c.hbar z
  let K := rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) f
  let B := 2*c.hbar*L
  have hB : 0 ≤ B := by dsimp only [B]; positivity [c.quantum.le]
  obtain ⟨r, R, hr, hR, hAnn⟩ := hz.2.2
  obtain ⟨v, hv, hv₀⟩ := rareReturn_exists_gap_opening S c cut D hL hr (hr.trans hR) hz.1
    (f := f) (ae_of_all _ (fun k hk => not_not.mp (fun h => hk (congrFun (hAnn k h) sc))))
  have hCap := openingGap_sector_zero S c cut D hL f hv hv₀
  let Eδ : Spectrum H := openingGapObservable.spectral S
  let V (s : ℝ) := unitaryPhase Eδ (waveBB s)
    (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hV : Stone Eδ V := stoneOfGroup _ fun _ _ => rfl
  let b := Eδ.bounded (fun e => (gapClip (2*L) e : ℂ)) v
  have hb : Graph Eδ.operator v b := by
    change Graph (Eδ.mult fun e => (e : ℂ)) v b
    rw [openingGapObservable.spectral_graph S Complex.continuous_ofReal.measurable]
    intro n
    have hh := openingGapObservable.spectral_bounded S (openingGap_clip_borel (by positivity : 0 ≤ 2*L)) n v
    by_cases hn : n = 2
    · subst n
      filter_upwards [hh, hCap 2] with k hk hcap
      change S.wave 2 b k = _ at hk
      rw [hk, openingGapObservable_two]
      have hδ : 0 ≤ rareSplitGap (k 0,k 1) := sub_nonneg.mpr (norm_add_le _ _)
      by_cases hle : rareSplitGap (k 0,k 1) ≤ 2*L
      · rw [gapClip_eq hδ hle]
      · have ht : 2*L < ‖k 0‖ + ‖k 1‖ :=
          (lt_of_not_ge hle).trans_le (sub_le_self _ (norm_nonneg _))
        have he : 2*c.hbar*L < (freeTotal c.hbar k).1 := by
          rw [freeTotal_time, Fin.sum_univ_two, ← mul_add,
            show 2*c.hbar*L = c.hbar*(2*L) by ring]
          exact mul_lt_mul_of_pos_left ht c.quantum
        rw [hcap he, smul_zero, smul_zero]
    · filter_upwards [hh, hv₀ n hn] with k hk hz
      change S.wave n b k = _ at hk
      rw [hk, hz, Pi.zero_apply, smul_zero, smul_zero]
  have hbWave := (openingGapObservable.spectral_graph S Complex.continuous_ofReal.measurable v b).mp hb
  let F := (S.fock c.hbar).free T
  let move (σ : ℝ) (w : H.E) := F (V (T*σ) w)
  let src (σ : ℝ) := (c.hbar/L) • move σ b
  let prim (σ : ℝ) := -move σ v
  let dPrim (σ : ℝ) := (-(L*T)/c.hbar) • (Complex.I • src σ)
  let G := ∫ σ in (0 : ℝ)..1, dPrim σ
  have hCont : Continuous src := by
    exact ((F.continuous.comp ((stoneOrbit_continuous hV b).comp (by fun_prop))).const_smul _)
  have hDeriv (σ : ℝ) : HasDerivAt prim (dPrim σ) σ := by
    have hTime : HasDerivAt (fun s : ℝ => T*s) T σ := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id σ).const_mul T
    have h := ((F.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt σ
      ((stoneAlong hV hb (T*σ)).2.scomp σ hTime)).neg
    change HasDerivAt prim (-(F (T • (Complex.I • V (T*σ) b)))) σ at h
    convert h using 1
    rw [map_real_smul F F.continuous, map_smul, ← neg_smul]
    dsimp only [dPrim, src, move]
    rw [smul_comm Complex.I (c.hbar/L), smul_smul]
    congr 1
    field_simp [c.quantum.ne', hL.ne']
  have hG : G = move 0 v - move 1 v := by
    dsimp only [G]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hDeriv σ)
      (((hCont.const_smul Complex.I).const_smul (-(L*T)/c.hbar)).intervalIntegrable _ _)]
    dsimp only [prim]
    abel
  have hMove (σ : ℝ) (w : H.E) (n : ℕ) : ∀ᵐ k ∂volume,
      S.wave n (move σ w) k =
        (character c.hbar (-T,0) (freeTotal c.hbar k) *
          wave (T*σ) (openingGapObservable.value n k)) • S.wave n w k := by
    filter_upwards [free_wave S c.hbar T n (V (T*σ) w),
      openingGapObservable.spectral_bounded S (waveBB (T*σ)) n w] with k hk hvw
    change S.wave n (V (T*σ) w) k = _ at hvw
    rw [show S.wave n (move σ w) k = _ from hk, hvw, smul_smul]
  let m (σ : ℝ) (q : Space3 × Space3) :=
    cis (-T*(‖q.1‖+‖q.2‖))*cis (T*σ*rareSplitGap q)
  have hm (σ : ℝ) (q : Space3 × Space3) : m σ q.swap = m σ q := by
    dsimp only [m]
    rw [openingGap_symm, Prod.fst_swap, Prod.snd_swap, add_comm ‖q.2‖]
  have hMove₂ (σ : ℝ) : S.wave 2 (move σ v) =ᵐ[volume]
      tensorScalarSector (fun q i j => m σ q * K q i j) := by
    filter_upwards [hMove σ v 2, hv] with k hk hvk
    rw [hk, hvk, pair_character, openingGapObservable_two]
    exact (openingGap_sector_mul K (m σ) (hm σ) k).symm
  have hSource₂ (σ : ℝ) : S.wave 2 (src σ) =ᵐ[volume]
      tensorScalarSector (rareReturn_hilbertOpeningSourceKernel c cut D L T f σ) := by
    let M (q : Space3 × Space3) :=
      ((c.hbar/L : ℝ) : ℂ) * (m σ q * (rareSplitGap q : ℂ))
    have hM (q : Space3 × Space3) : M q.swap = M q := by
      dsimp only [M]
      rw [hm, openingGap_symm]
    have hMk : (fun q i j => M q * K q i j) = rareReturn_hilbertOpeningSourceKernel c cut D L T f σ := by
      funext q i j
      simpa only [M, m, mul_assoc] using (openingSourceKernel_eq c cut D hL T f σ q i j).symm
    rw [← hMk]
    filter_upwards [S.wave_smul 2 ((c.hbar/L : ℝ) : ℂ) (move σ b),
      hMove σ b 2, hbWave 2, hv] with k hs hk hb' hv'
    rw [show S.wave 2 (src σ) k = _ from hs, Pi.smul_apply, hk, hb', hv', pair_character,
      openingGapObservable_two]
    simp only [smul_smul, mul_assoc]
    simpa only [M, m, K, Recognition.wave, cis, mul_assoc, rareReturn_openingPairSector]
      using (openingGap_sector_mul K M hM k).symm
  have hSource₀ (σ : ℝ) (n : ℕ) (hn : n ≠ 2) : S.wave n (src σ) =ᵐ[volume] 0 := by
    filter_upwards [S.wave_smul n ((c.hbar/L : ℝ) : ℂ) (move σ b),
      hMove σ b n, hbWave n, hv₀ n hn] with k hs hk hb' hv'
    rw [show S.wave n (src σ) k = _ from hs, Pi.smul_apply, hk, hb', hv', Pi.zero_apply,
      smul_zero, smul_zero, smul_zero]
  have hEndpointKernel (q : Space3 × Space3) (i j : Axis) :
      m 0 q * K q i j - m 1 q * K q i j =
        filteredRarePair c (closingPulse c T z hz) 0 (rareGapFilter cut D L) q i j := by
    have hM₀ : m 0 q = cis (-T*(‖q.1‖+‖q.2‖)) := by simp [m, cis]
    have hM₁ : m 1 q = cis (-T*‖q.1+q.2‖) := by
      dsimp only [m]
      rw [openingGap_phase]
      simp [cis]
    have hNeg : rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) (-freeFlight T f) q i j =
        -(cis (-T*‖q.1+q.2‖) * K q i j) := by
      rw [← openingGap_flight]
      simp only [rareReturn_openingPairKernel, Pi.zero_apply, Complex.ofReal_zero,
        zero_mul, zero_add, Pi.neg_apply, mul_neg]
    have h := rareReturn_openingPairKernel_close c T z hz 0 (rareGapFilter cut D L) q i j
    rw [hM₀, hM₁, sub_eq_add_neg, ← hNeg]
    exact h
  have hG₂ : S.wave 2 G =ᵐ[volume] filteredRarePairSector c (closingPulse c T z hz) 0
      (rareGapFilter cut D L) := by
    rw [hG]
    refine (wave_sub_ae S 2 ..).trans ?_
    have h := (hMove₂ 0).sub (hMove₂ 1)
    rw [tensorScalarSector_sub] at h
    convert h using 1
    exact congrArg tensorScalarSector (funext fun q => funext fun i => funext fun j =>
      (hEndpointKernel q i j).symm)
  have hG₀ (n : ℕ) (hn : n ≠ 2) : S.wave n G =ᵐ[volume] 0 := by
    rw [hG]
    refine (wave_sub_ae S n ..).trans ?_
    filter_upwards [hMove 0 v n, hMove 1 v n, hv₀ n hn] with k h₀ h₁ hk
    rw [Pi.sub_apply, h₀, h₁, hk, Pi.zero_apply, smul_zero, smul_zero, sub_zero]
  have hSourceCap (σ : ℝ) (n : ℕ) : ∀ᵐ k ∂volume,
      B < (freeTotal c.hbar k).1 → S.wave n (src σ) k = 0 := by
    filter_upwards [S.wave_smul n ((c.hbar/L : ℝ) : ℂ) (move σ b),
      hMove σ b n, hbWave n, hCap n] with k hs hk hb' hv' he
    rw [show S.wave n (src σ) k = _ from hs, Pi.smul_apply, hk, hb', hv' he,
      smul_zero, smul_zero, smul_zero]
  have hGCap (n : ℕ) : ∀ᵐ k ∂volume, B < (freeTotal c.hbar k).1 → S.wave n G k = 0 := by
    rw [hG]
    filter_upwards [wave_sub_ae S n (move 0 v) (move 1 v), hMove 0 v n, hMove 1 v n, hCap n]
      with k hg h₀ h₁ hv' he
    rw [hg, Pi.sub_apply, h₀, h₁, hv' he, smul_zero, smul_zero, sub_zero]
  refine ⟨src, hCont, hSource₂, hSource₀, hG₂, hG₀, fun p hp => ?_⟩
  let W := (S.fock c.hbar).energy.bounded (fun e => powerSymbol p (gapClip B e))
  let y (σ : ℝ) := W (src σ)
  refine ⟨y, W.continuous.comp hCont, fun σ => openingGap_power_on_support S c hB hp _ (hSourceCap σ), ?_⟩
  have hWG := openingGap_power_on_support S c hB hp G hGCap
  have hPrimInt : IntervalIntegrable dPrim volume 0 1 :=
    ((hCont.const_smul Complex.I).const_smul (-(L*T)/c.hbar)).intervalIntegrable 0 1
  have hInt : (∫ σ in (0 : ℝ)..1, W (dPrim σ)) = W G :=
    (W.restrictScalars ℝ).intervalIntegral_comp_comm hPrimInt
  simp only [dPrim, map_real_smul W W.continuous, map_smul] at hInt
  change Graph _ G (∫ σ in (0 : ℝ)..1, (-(L*T)/c.hbar) • (Complex.I • W (src σ)))
  rw [hInt]
  exact hWG

end QG.Scalar.Fields
