import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkExchange

/-! Limits at displaced momenta. For any intermediate hard pair with
timelike total the two copies of the scaled coefficient differ by a
quantity tending to zero, uniformly over the active samples. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift Fields
open private softShiftShell_scaled from QG.Scalar.Scattering.SoftLimits.Packets.SoftSample
open private softMarkRate_shell_smul from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkRate
open private mark_daughters_vec from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkCross

namespace SoftMarkExchange

variable {ι : Type*} {L : Filter ι} {c : Constants} {A : SoftMarkExchange} {B : ℝ}
    {x : Shell 1 × Shell 2} {p : Space3} {a e : ι → ℝ} {z : ι → Sample}

theorem post_smul (A : SoftMarkExchange) (e : ℝ) (q : Shell 2) (p : Space3) :
    A.post (e • q) (e • p) = e • A.post q p := by
  have he : fastTreeDaughters (e • q) (e • p) = e • fastTreeDaughters q p := by
    rw [mark_daughters_vec,mark_daughters_vec]
    funext i
    fin_cases i
    · rfl
    · exact (smul_sub e (q 0) p).symm
    · rfl
  rw [post,he]
  rfl

theorem row_smul (A : SoftMarkExchange) (c : Constants) (a e : ℝ)
    (x : Shell 1 × Shell 2) (p : Space3) :
    A.row c a (e • x) (e • p) = e • A.row c a x p := by
  have hf (w : Shell 3) : firstTwo (e • w) = e • firstTwo w := by funext i; fin_cases i <;> rfl
  simp only [row,Prod.smul_snd,Prod.smul_fst,Pi.smul_apply,post_smul,hf,
    softMarkRate_shell_smul,smul_comm c.hbar e]

private theorem turn_smul (b : Bool) (e : ℝ) (q : Shell 2) (p : Space3) :
    softMarkTurn b (e • q) (e • p) = e • softMarkTurn b q p := by
  cases b <;> apply Prod.ext <;> simp [softMarkTurn,smul_sub]

theorem row_eventually (hB : 0 < B) (hb : B ≤ c.mass/2)
    (ha : Tendsto a L (𝓝[>] 0))
    (hp : total (c.hbar • firstTwo (A.post x.2 p)) ∈ futureCone)
    (hw : c.hbar • x.1 0 ≠ 0) :
    ∀ᶠ n in L, let k := A.row c (a n) x p
      markedShell k ∧ total k - nullVec (k 2) ∈ futureCone := by
  filter_upwards [softShiftShell_window c hB hb ha tendsto_const_nhds tendsto_const_nhds hp hw]
    with n hn
  exact ⟨hn.2.1,hardShiftMask_complement_cone c hB hb hn.2.1.1 (hn.1.trans_ne one_ne_zero)⟩

theorem source_limit (hB : 0 < B) (hb : B ≤ c.mass/2) (ha : Tendsto a L (𝓝[>] 0))
    (he : Tendsto e L (𝓝 1))
    (hp : total (c.hbar • firstTwo (A.post x.2 p)) ∈ futureCone)
    (hw : c.hbar • x.1 0 ≠ 0)
    (hz : ∀ᶠ n in L, activeSample (A.row c (a n) x p) (z n)) :
    Tendsto (fun n => A.source c (a n) (e n • x) (e n • p) (z n)) L
      (𝓝 (A.post x.2 p ∘ A.order)) := by
  let w := A.post x.2 p
  let q := c.hbar • firstTwo w
  let k n := A.row c (a n) x p
  have hk : Tendsto (fun n => (a n)⁻¹ • (e n • k n)) L (𝓝 (Fin.snoc q 0)) := by
    have h : Tendsto (fun n => (a n)⁻¹ • k n) L (𝓝 (Fin.snoc q 0)) :=
      softShiftShell_scaled ha tendsto_const_nhds tendsto_const_nhds
    simpa only [one_smul] using (he.smul h).congr fun n => smul_comm (e n) (a n)⁻¹ (k n)
  have hv : Tendsto (fun n => e n • w 2) L (𝓝 (w 2)) := by
    simpa only [one_smul] using he.smul (tendsto_const_nhds (x := w 2))
  have hq : Tendsto (fun n => e n • q) L (𝓝 q) := by
    simpa only [one_smul] using he.smul (tendsto_const_nhds (x := q))
  have hw' : Tendsto (fun n => e n • (c.hbar • x.1 0)) L (𝓝 (c.hbar • x.1 0)) := by
    simpa only [one_smul] using he.smul (tendsto_const_nhds (x := c.hbar • x.1 0))
  have hgood : ∀ᶠ n in L, markedShell (e n • k n) ∧ activeSample (e n • k n) (z n) ∧
      future (shifted c (e n • k n) A.emitter (z n).1) := by
    have h₂ := softShiftShell_window c hB hb ha hq hw' hp hw
    simp_rw [← softMarkRate_shell_smul] at h₂
    filter_upwards [row_eventually hB hb ha hp hw,he.eventually_const_lt zero_lt_one,h₂,hz]
      with n ⟨hm,hcone⟩ hn h₂n hzn
    exact ⟨h₂n.2.1,(softMark_row_smul hn (future_total_of_massShell hm.1) hcone).2 _ |>.mpr hzn,
      h₂n.2.2.2 A.emitter _ hzn.1⟩
  have h := softMark_return_limit c A.emitter (ha.eventually self_mem_nhdsWithin) hk hp hv hgood
  have h₀ : (Fin.snoc (c.hbar⁻¹ • q) (w 2) : Shell 3) = w := by
    rw [show c.hbar⁻¹ • q = firstTwo w from inv_smul_smul₀ c.quantum.ne' _]
    funext i
    fin_cases i <;> rfl
  rw [h₀] at h
  simp only [source,row_smul,Prod.smul_snd,post_smul,Pi.smul_apply]
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp h (A.order i)

private theorem rate_bounded (hB : 0 < B) (hb : B ≤ c.mass/2) (ha : Tendsto a L (𝓝[>] 0))
    (hp : total (c.hbar • firstTwo (A.post x.2 p)) ∈ futureCone)
    (hw : c.hbar • x.1 0 ≠ 0) (z : ι → Sample) :
    IsBoundedUnder (· ≤ ·) L (fun n =>
      ‖softMarkRate c B (a n) (A.row c (a n) x p) A.emitter A.output A.spin (z n)‖) := by
  let q := c.hbar • firstTwo (A.post x.2 p)
  let w := c.hbar • x.1 0
  obtain ⟨b,hb'⟩ := pair_has_restAngle q hp
  have hq (i : Fin 2) : 0 < ‖q i‖ := by
    rw [hb']
    exact norm_pos_iff.mpr ((massShell_boostedRestPair _ hp b).1 i)
  let δ := min ‖w‖ (min ‖q 0‖ ‖q 1‖)
  let R := max ‖w‖ (max ‖q 0‖ ‖q 1‖)
  have hδ : 0 < δ := lt_min (norm_pos_iff.mpr hw) (lt_min (hq _) (hq _))
  have hR : 0 < R := (norm_pos_iff.mpr hw).trans_le (le_max_left _ _)
  have hband (i : Fin 2) : ‖q i‖ ∈ Icc δ R := by
    fin_cases i
    · exact ⟨(min_le_right _ _).trans (min_le_left _ _),(le_max_left _ _).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (min_le_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨C,_,hC⟩ := softMarkRate_bound c hB hb hδ hR
  refine ⟨C,?_⟩
  change ∀ᶠ n in L, ‖softMarkRate c B (a n) (A.row c (a n) x p)
    A.emitter A.output A.spin (z n)‖ ≤ C
  filter_upwards [ha.eventually self_mem_nhdsWithin,
    (ha.mono_right nhdsWithin_le_nhds).eventually_le_const zero_lt_one] with n hn hn'
  exact hC _ ⟨hn,hn'⟩ q hband w ⟨min_le_left _ _,le_max_left _ _⟩ _ _ _ _

private theorem amplitude_product {f g v w u u' : ι → ℂ} {α : ℂ}
    (hf : Tendsto f L (𝓝 α)) (hg : Tendsto g L (𝓝 α))
    (hv : IsBoundedUnder (· ≤ ·) L (fun n => ‖v n‖))
    (hw : Tendsto (fun n => w n - v n) L (𝓝 0))
    (hu : IsBoundedUnder (· ≤ ·) L (fun n => ‖u' n‖))
    (hu₀ : IsBoundedUnder (· ≤ ·) L (fun n => ‖u n‖))
    (hu' : Tendsto (fun n => u' n - u n) L (𝓝 0)) :
    Tendsto (fun n => g n * w n * u' n - f n * v n * u n) L (𝓝 0) := by
  have hgf := hg.sub hf
  rw [sub_self] at hgf
  have h₂ := ((hgf.zero_mul_isBoundedUnder_le hv).zero_mul_isBoundedUnder_le hu₀)
  have h₃ := hg.mul (hw.zero_mul_isBoundedUnder_le hu)
  have h₄ := hg.mul (isBoundedUnder_le_mul_tendsto_zero hv hu')
  have h := (h₂.add h₃).add h₄
  simp only [mul_zero,add_zero] at h
  refine h.congr fun n => ?_
  ring

private theorem incident_continuous (A : SoftMarkExchange) :
    Continuous (fun v : Shell 3 => fastTreeIncident v ∘ A.pair) := by
  apply continuous_pi
  intro i
  simp only [Function.comp_apply]
  generalize A.pair i = k
  fin_cases k
  · exact (continuous_apply 0).add (continuous_apply 1)
  · exact continuous_apply 2

set_option maxHeartbeats 1150000 in
theorem amplitude_slow {D : RareGapCut} {P Q : Set (Shell 2)} {F : Set (Sector 2)}
    {u : ι → Sector 2} {χ : Shell 1 × Shell 2 → ℝ}
    (hB : 0 < B) (hb : B ≤ c.mass/2) (hard : Hard P Q)
    (hf : SmoothPackets c F P) (hu : ∀ᶠ l in L, u l ∈ F) (hχ : Continuous χ)
    {j : ℕ → ℕ} {b : ℕ → ℝ} {n : ι → ℕ} (hn : Tendsto n L atTop)
    (ha : Tendsto (b ∘ n) L (𝓝[>] 0)) (he : Tendsto e L (𝓝 1))
    (hp : total (c.hbar • firstTwo (A.post x.2 p)) ∈ futureCone)
    (hw : c.hbar • x.1 0 ≠ 0)
    (hv : ∀ i, fastTreeIncident (A.post x.2 p ∘ A.order) i ≠ 0)
    (hz : ∀ᶠ l in L, activeSample (A.row c (b (n l)) x p) (z l))
    {α β : ℂ}
    (hX : Tendsto (fun y : ℕ × (Space3 × Space3) =>
      A.split.scaled c D (j y.1) (b y.1) y.2)
      (atTop ×ˢ 𝓝 (A.post x.2 p (A.order 0),A.post x.2 p (A.order 1))) (𝓝 α))
    (hY : Tendsto (fun y : ℕ × (Space3 × Space3) =>
      A.join.scaled c D (j y.1) (b y.1) y.2)
      (atTop ×ˢ 𝓝 (softMarkTurn A.turn x.2 p)) (𝓝 β)) :
    Tendsto (fun l =>
      let f := A.amplitude c D B (j (n l)) (b (n l)) (u l) χ
      f (e l • x) (e l • p) (z l) - f x p (z l)) L (𝓝 0) := by
  let v l := A.source c (b (n l)) x p (z l)
  let v' l := A.source c (b (n l)) (e l • x) (e l • p) (z l)
  let w := A.post x.2 p ∘ A.order
  have hm : Tendsto v L (𝓝 w) := by
    simpa only [one_smul,Function.comp_apply] using
      (source_limit (A := A) (x := x) hB hb ha (tendsto_const_nhds (x := (1:ℝ))) hp hw hz)
  have hm' : Tendsto v' L (𝓝 w) := source_limit (A := A) (x := x) hB hb ha he hp hw hz
  let I (v : Shell 3) := fastTreeIncident v ∘ A.pair
  let V := fun l => cartesian c (u l) (I (v l)) A.input
  let V' := fun l => cartesian c (u l) (I (v' l)) A.input
  have hI := A.incident_continuous.tendsto w
  have hd : Tendsto (fun l => V' l - V l) L (𝓝 0) :=
    softMark_incident_close hf hu (hI.comp hm) (hI.comp hm') (fun i => hv (A.pair i)) A.input
  obtain ⟨C,_,hC⟩ := softMark_incident_bound hard hf
  have hbd (y : ι → Shell 3) : IsBoundedUnder (· ≤ ·) L
      (fun l => ‖cartesian c (u l) (I (y l)) A.input‖) :=
    ⟨C,hu.mono fun l hl => hC _ hl _ _⟩
  let J l := A.row c (b (n l)) x p
  let J' l := A.row c (b (n l)) (e l • x) (e l • p)
  let Z l k := softMarkRate c B (b (n l)) k A.emitter A.output A.spin (z l)
  have hZ : Tendsto (fun l => Z l (J' l) - Z l (J l)) L (𝓝 0) := by
    simp only [J',row_smul]
    exact softMarkRate_slow c hB hb ha he hp hw hz A.emitter A.output A.spin
  have hZb : IsBoundedUnder (· ≤ ·) L (fun l => ‖Z l (J l)‖) :=
    rate_bounded (A := A) (x := x) hB hb ha hp hw z
  have hsplit {u : ι → Shell 3} (hu : Tendsto u L (𝓝 w)) :
      Tendsto (fun l => A.split.scaled c D (j (n l)) (b (n l)) (u l 0,u l 1)) L (𝓝 α) :=
    hX.comp (hn.prodMk ((tendsto_pi_nhds.mp hu 0).prodMk_nhds (tendsto_pi_nhds.mp hu 1)))
  have hjoin := hY.comp (hn.prodMk (tendsto_const_nhds (x := softMarkTurn A.turn x.2 p)))
  have hturn : Tendsto (fun l => softMarkTurn A.turn (e l • x).2 (e l • p)) L
      (𝓝 (softMarkTurn A.turn x.2 p)) := by
    simp only [Prod.smul_snd,turn_smul]
    simpa only [one_smul] using he.smul (tendsto_const_nhds (x := softMarkTurn A.turn x.2 p))
  have hjoin' := hY.comp (hn.prodMk hturn)
  have hc : Tendsto (fun l => (χ (e l • x) : ℂ)) L (𝓝 (χ x : ℂ)) :=
    ((hχ.tendsto x).comp (by
      simpa only [one_smul] using he.smul (tendsto_const_nhds (x := x)))).ofReal
  exact amplitude_product
    (((tendsto_const_nhds (x := (χ x : ℂ))).mul (hsplit hm)).mul hjoin)
    ((hc.mul (hsplit hm')).mul hjoin') hZb hZ (hbd v') (hbd v) hd

end SoftMarkExchange

end QG.Scalar.Scattering
