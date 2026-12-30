import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow

/-! Temporal windows and a common radius cutoff for the early switch and tile launches. -/

namespace QG.Scalar.Measurements.Stations

open Filter Set
open scoped ContDiff Topology

set_option autoImplicit false

def StationTimeCutoff (J : Set ℝ) (l : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo 0 l ∧
    (∀ t, |ψ t| ≤ 1) ∧ ∀ t ∈ J, ψ =ᶠ[𝓝 t] (fun _ => 1)

private theorem stationWaveRealCutoff {K O : Set ℝ} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ O ∧
      (∀ x, |f x| ≤ 1) ∧ (∀ x ∈ K, f =ᶠ[𝓝 x] (fun _ => 1)) := by
  obtain ⟨L,hL,hKL,hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨M,hM,hLM,hMO⟩ := exists_compact_between hL hO hLO
  obtain ⟨f,hf,hRange,hSupp,hOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior hL.isClosed hLM
  have hSub : tsupport f ⊆ M := by
    change closure (Function.support f) ⊆ M
    rw [hSupp]
    exact closure_minimal interior_subset hM.isClosed
  refine ⟨f,hf,hM.of_isClosed_subset (isClosed_tsupport f) hSub,hSub.trans hMO,?_,?_⟩
  · intro x
    have h := hRange (mem_range_self x)
    exact (abs_of_nonneg h.1).trans_le h.2
  · intro x hx
    exact (isOpen_interior.eventually_mem (hKL hx)).mono fun y hy =>
      (hOne y).mp (interior_subset hy)

/-- One compact set of times permits any temporal cutoff equal to one near
that set. The radius cutoff covers the physical cone for every such choice. -/
theorem stationWaveSeparatedWindow {b r d R₀ : ℝ} (hr : r ∈ Ico 0 b) (hd : 0 < d) (he : d < b-r)
    (hR₀ : 1 ≤ R₀) {g : ℝ → ℝ} (hc : HasCompactSupport g) (hs : tsupport g ⊆ Ioo 0 d) :
    ∃ J : Set ℝ, IsCompact J ∧ J ⊆ Ioo 0 b ∧
      (∃ l ∈ Ioo 0 b, ∃ ψ, StationTimeCutoff J l ψ) ∧
      ∃ d₀ ∈ Ioo 0 (b-r), ∃ d₁ > b-R₀⁻¹,
      ∃ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ ∧ tsupport ζ ⊆ Ioo (-b) b ∧ (∀ r, |ζ r| ≤ 1) ∧
      ∀ l ∈ Ioo 0 b, ∀ ψ, StationTimeCutoff J l ψ →
        d < l ∧ d₁ < l ∧
        let χ₀ := fun z : ℝ × ℝ => ψ z.1 * ζ z.2
        StationWaveWindow 0 l (2*b) χ₀ ∧
        (∀ z : ℝ × ℝ, z.1 ∈ tsupport g → 0 ≤ z.2 → z.1+z.2 ≤ b → χ₀ =ᶠ[𝓝 z] (fun _ => 1)) ∧
        (∀ z : ℝ × ℝ, z.1 ∈ Ioo d₀ d₁ → 0 ≤ z.2 → z.1+z.2 ≤ b → χ₀ z = 1) := by
  have hb : 0 < b := hr.1.trans_lt hr.2
  have hdb : d < b := he.trans_le (sub_le_self b hr.1)
  have hend : b - R₀⁻¹ < b := sub_lt_self b (inv_pos.mpr (zero_lt_one.trans_le hR₀))
  obtain ⟨l₀,hlo,hlb⟩ := exists_between (max_lt_iff.mpr ⟨hdb,hend⟩)
  have hdl : d < l₀ := (le_max_left _ _).trans_lt hlo
  obtain ⟨d₀,hd₀,hd₀d⟩ := exists_between hd
  obtain ⟨d₁,hd₁lo,hd₁l⟩ := exists_between hlo
  let J : Set ℝ := tsupport g ∪ Icc d₀ d₁
  have hJ : IsCompact J := hc.union isCompact_Icc
  have hJl : J ⊆ Ioo 0 l₀ := union_subset
    (fun _ hx => ⟨(hs hx).1,(hs hx).2.trans hdl⟩) (Icc_subset_Ioo hd₀ hd₁l)
  let K : Set (ℝ × ℝ) := {z | z.1 ∈ J ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ b}
  have hK : IsCompact K := by
    have hClosed : IsClosed K := (hJ.isClosed.preimage continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    refine (hJ.prod (isCompact_Icc (a := 0) (b := b))).of_isClosed_subset hClosed ?_
    rintro z ⟨ht,hrz,hcone⟩
    exact ⟨ht,hrz,by linarith only [(hJl ht).1,hcone]⟩
  have hRadius : Prod.snd '' K ⊆ Ioo (-b) b := by
    rintro x ⟨z,⟨ht,hrz,hcone⟩,rfl⟩
    exact ⟨by linarith only [hb,hrz],by linarith only [(hJl ht).1,hcone]⟩
  have hJb : J ⊆ Ioo 0 b := fun _ hz => ⟨(hJl hz).1,(hJl hz).2.trans hlb⟩
  have hExist : ∃ l ∈ Ioo 0 b, ∃ ψ, StationTimeCutoff J l ψ :=
    ⟨l₀,⟨hd.trans hdl,hlb⟩,stationWaveRealCutoff hJ isOpen_Ioo hJl⟩
  obtain ⟨ζ,hζ,hζc,hζs,hζb,hζ1⟩ := stationWaveRealCutoff
    (hK.image continuous_snd) isOpen_Ioo hRadius
  refine ⟨J,hJ,hJb,hExist,d₀,⟨hd₀,hd₀d.trans he⟩,d₁,
    (le_max_right _ _).trans_lt hd₁lo,ζ,hζ,hζs,hζb,?_⟩
  intro l hl ψ hCutoff
  obtain ⟨hψ,hψc,hψs,hψb,hψ1⟩ := hCutoff
  have hdd₁ : d < d₁ := (le_max_left _ _).trans_lt hd₁lo
  have hd₁J : d₁ ∈ J := Or.inr ⟨(hd₀d.trans hdd₁).le,le_rfl⟩
  have hAt : ψ d₁ = 1 := (hψ1 d₁ hd₁J).eq_of_nhds
  have hd₁l : d₁ < l := (hψs (subset_tsupport ψ (hAt.trans_ne one_ne_zero))).2
  let χ₀ := fun z : ℝ × ℝ => ψ z.1 * ζ z.2
  have hSupp : tsupport χ₀ ⊆ tsupport ψ ×ˢ tsupport ζ := by
    refine closure_minimal ?_ ((isClosed_tsupport ψ).prod (isClosed_tsupport ζ))
    intro z hz
    exact ⟨subset_tsupport ψ fun heq => hz (by simp [χ₀,heq]),
      subset_tsupport ζ fun heq => hz (by simp [χ₀,heq])⟩
  have hw : StationWaveWindow 0 l (2*b) χ₀ := by
    refine ⟨(hψ.comp contDiff_fst).mul (hζ.comp contDiff_snd),
      (hψc.prod hζc).of_isClosed_subset (isClosed_tsupport χ₀) hSupp,?_,?_⟩
    · intro z
      dsimp only [χ₀]
      rw [abs_mul]
      calc
        _ ≤ 1 * |ζ z.2| := mul_le_mul_of_nonneg_right (hψb z.1) (abs_nonneg _)
        _ ≤ 1 := by simpa only [one_mul] using hζb z.2
    · intro z hz
      obtain ⟨ht,hrz⟩ := hSupp hz
      exact ⟨(hψs ht).1,(hψs ht).2,by linarith only [(hψs ht).2,hl.2,(hζs hrz).2]⟩
  have hNear (z : ℝ × ℝ) (hz : z ∈ K) : χ₀ =ᶠ[𝓝 z] (fun _ => 1) := by
    have ht := (hψ1 z.1 hz.1).comp_tendsto continuous_fst.continuousAt
    have hrz := (hζ1 z.2 ⟨z,hz,rfl⟩).comp_tendsto continuous_snd.continuousAt
    filter_upwards [ht,hrz] with q hq₁ hq₂
    change ψ q.1 = 1 at hq₁
    change ζ q.2 = 1 at hq₂
    simp [χ₀,hq₁,hq₂]
  refine ⟨hdd₁.trans hd₁l,hd₁l,hw,?_,?_⟩
  · intro z ht hrz hcone
    exact hNear z ⟨Or.inl ht,hrz,hcone⟩
  · intro z ht hrz hcone
    exact (hNear z ⟨Or.inr (Ioo_subset_Icc_self ht),hrz,hcone⟩).eq_of_nhds

end QG.Scalar.Measurements.Stations
