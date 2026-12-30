import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkChannel
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkWord
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkFeedScale
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkLocal

/-! The two surviving orderings on the physical incident column.
Locality at the powers five, four and three precludes a low leg at either
hard vertex. No bound on the date of the incident raising is needed. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields
open private softMark_annulus_unscale softMarkArrow_norm from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkBound
open private softMarkLocal_parent_norm from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkLocal

variable {c : Constants} {D : RareGapCut} {U P Q : Set (Shell 2)} {F : Set (Sector 2)}
    {a s d : ℕ → ℝ} {u : ℕ → Sector 2} {w : ℕ → Shell 3 → ℂ} {B r R : ℝ}

private theorem word_channel {V : ℕ → Sector 3} (h : SoftMarkWord c D s V 2 w) :
    ∃ i, softMarkChannel c D s s (fun j k => V j k i) w := by
  cases h with
  | split h Y ρ =>
    cases h with
    | join h X τ =>
      cases h with
      | start i σ => exact ⟨i,softMark_channel_join_split c D X Y s s _ σ ρ τ⟩
    | split h X τ => cases h
  | join h Y ρ =>
    cases h with
    | split h X τ =>
      cases h with
      | start i σ => exact ⟨i,softMark_channel_split_join c D X Y s s _ σ ρ τ⟩
    | join h X τ => cases h

set_option maxHeartbeats 600000 in
theorem SoftMarkArrow.locality (c : Constants) (D : RareGapCut)
    (hstage : ∀ n : ℕ, (3 : ℝ) ≤ D.stage ((2 : ℝ) ^ (D.first + n)) ∧
      (D.stage ((2 : ℝ) ^ (D.first + n)) : ℝ) ≤ 1 + Real.log (1 + (2 : ℝ) ^ (D.first + n)))
    {p q : ℝ} (hq : 0 < q) (hqp : q < p) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ j (A : SoftMarkArrow) (x y : Space3) (i l : Fin 3),
      A.value c D j 1 (x,y) ≠ 0 → ‖![x,y,x+y] i‖ ≤ a^p → ‖![x,y,x+y] l‖ ≤ a^q := by
  filter_upwards [FastTreeVertex.locality c D hstage hq hqp] with a ha j A x y i l hn
  let z := if A.reverse then (y,x) else (x,y)
  have hK : A.vertex.kernel c (lateShear c).cut D j A.x A.y A.d z ≠ 0 := by
    rw [← norm_ne_zero_iff,softMarkArrow_norm] at hn
    exact norm_ne_zero_iff.mp hn
  have hleg (b : Fin 3) : ∃ m, ‖![x,y,x+y] b‖ = ‖planeTriple z m‖ := by
    dsimp only [z]
    split
    · fin_cases b
      · exact ⟨1,rfl⟩
      · exact ⟨0,rfl⟩
      · exact ⟨2,by rw [softMarkLocal_parent_norm,add_comm y x]; rfl⟩
    · fin_cases b
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,(softMarkLocal_parent_norm (x,y)).symm⟩
  obtain ⟨i',hi⟩ := hleg i
  obtain ⟨l',hl⟩ := hleg l
  rw [hi,hl]
  exact ha A.vertex j A.x A.y A.d z i' l' hK

set_option maxHeartbeats 850000 in
private theorem feed_channel (hard : Hard P Q) (ha : Tendsto a atTop (𝓝[>] 0))
    (hstage : ∀ n : ℕ, (3 : ℝ) ≤ D.stage ((2 : ℝ) ^ (D.first + n)) ∧
      (D.stage ((2 : ℝ) ^ (D.first + n)) : ℝ) ≤ 1 + Real.log (1 + (2 : ℝ) ^ (D.first + n)))
    (i : Spins 3)
    (hcut : ∀ᶠ j in atTop, ∀ y, softMarkFeed c B (a j) (d j) (u j) y i ≠ 0 →
      (a j)⁻¹ • firstTwo y ∈ softMarkPairCut c P)
    (h : softMarkChannel c D s s (fun j y => softMarkFeed c B (a j) (d j) (u j) y i) w)
    (r R : ℝ) :
    ∃ cross X Y σ, ∃ τ : Equiv.Perm (Fin 2), ∃ z, ∀ᶠ j in atTop, ∀ k : Shell 1, ‖c.hbar • k 0‖ ∈ Icc r R →
      ∀ q ∈ softMarkPairCut c Q, w j (Fin.append (a j • q) ((a j)^6 • k)) =
        z * softMarkFeedPair cross X Y c D σ i j B (a j) (s j) (s j) (d j) (u j) k
          ((a j • q) ∘ τ) := by
  obtain ⟨cross,X,Y,σ,τ,z,he⟩ := h
  refine ⟨cross,X,Y,σ,τ,z,?_⟩
  have hard' := hard_permutedShellSet hard
  obtain ⟨δ,hδ,M,_,hP,hQ⟩ := fastCubic_annulus c hard'
  have ha₀ := ha.mono_right nhdsWithin_le_nhds
  have hl : Tendsto (fun j => a j * (R/c.hbar)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ha₀.mul_const (R/c.hbar)
  have hh : Tendsto (fun j => a j^2) atTop (𝓝 0) := by simpa using ha₀.pow 2
  filter_upwards [ha.eventually self_mem_nhdsWithin,ha₀.eventually_le_const zero_lt_one,
    hl.eventually_le_const zero_lt_one,hh.eventually (gt_mem_nhds hδ),hcut,
    ha.eventually (SoftMarkArrow.locality c D hstage (p := 5) (q := 4) (by norm_num) (by norm_num)),
    ha.eventually (SoftMarkArrow.locality c D hstage (p := 4) (q := 3) (by norm_num) (by norm_num))]
    with j hj h₁ hR hδ' hc h₅ h₄ k hk q hq
  have hj' : 0 < a j := hj
  have hk' : ‖((a j)^6 • k) 0‖ ≤ a j^5 := by
    have h : ‖k 0‖ ≤ R/c.hbar := by
      rw [le_div_iff₀ c.quantum,mul_comm]
      simpa only [norm_smul,Real.norm_of_nonneg c.quantum.le] using hk.2
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (pow_nonneg hj'.le _),pow_succ,mul_assoc]
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_mul_of_nonneg_left h hj'.le).trans hR)
  have hhigh (y : Space3) (hy : δ ≤ ‖y‖) : a j ^ 3 < ‖a j • y‖ := by
    rw [norm_smul,Real.norm_of_nonneg hj'.le,pow_succ,mul_comm]
    exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hδ' hy) hj'
  have hhigh' (y : Shell 3) (hy : softMarkFeed c B (a j) (d j) (u j) y i ≠ 0) (b : Fin 2) :
      a j^3 < ‖y b.castSucc‖ := by
    have hh' := softMark_annulus_unscale c (hP _ (hc y hy)) b
    have hh'' := hhigh _ hh'.1
    rw [Pi.smul_apply,smul_inv_smul₀ hj'.ne'] at hh''
    exact (show firstTwo y b = y b.castSucc by fin_cases b <;> rfl) ▸ hh''
  have hoff (π : Equiv.Perm (Fin 2)) :
      softMarkFeed c B (a j) (d j) (u j)
        ![((a j • q) ∘ π) 0,((a j • q) ∘ π) 1,((a j)^6 • k) 0] i = 0 := by
    by_contra hne
    have hm := hc _ hne
    have he' : firstTwo ![((a j • q) ∘ π) 0,((a j • q) ∘ π) 1,((a j)^6 • k) 0] =
        a j • (q ∘ π) := by funext b; fin_cases b <;> rfl
    rw [he',inv_smul_smul₀ hj'.ne'] at hm
    exact (hard_no_shared_leg le_rfl le_rfl hard' ((softMarkPairCut_perm c P q π).mp hm)
      hq rfl 0 0) rfl
  have happ (q : Shell 2) (k : Shell 1) : Fin.append q k = ![q 0,q 1,k 0] := by
    funext b; fin_cases b <;> rfl
  rw [happ]
  unfold softMarkFeedPair
  simp_rw [happ]
  apply he j (a j • q) _ (a j^5) (a j^4) (a j^3)
    (pow_le_pow_of_le_one hj'.le h₁ (by decide)) (pow_le_pow_of_le_one hj'.le h₁ (by decide))
    hk' (fun b => hhigh _ (softMark_annulus_unscale c (hQ _ hq) b).1) hhigh' hoff
  intro A x y b l hn
  simpa only [Real.rpow_ofNat] using And.intro (h₅ j A x y b l hn) (h₄ j A x y b l hn)

set_option maxHeartbeats 750000 in
/-- Every stripped component from the ordered pre-shifted column
has vanishing normalized pairing against the moving ordered test. -/
theorem softMark_channel_test (hB : 0 < B) (hb : B ≤ c.mass/2) (hard : Hard U Q)
    (hf : SmoothPackets c F U) (hu : ∀ j, u j ∈ F)
    (hstage : ∀ n : ℕ, (3 : ℝ) ≤ D.stage ((2 : ℝ) ^ (D.first + n)) ∧
      (D.stage ((2 : ℝ) ^ (D.first + n)) : ℝ) ≤ 1 + Real.log (1 + (2 : ℝ) ^ (D.first + n)))
    (ha : Tendsto a atTop (𝓝[>] 0)) (ha' : ∀ j, 0 < a j)
    (hs : Tendsto (fun j => a j * s j) atTop atTop) (hr : 0 < r)
    {v : ℕ → Sector 3}
    (hv : ∀ j, supported {k : Shell 3 | firstTwo k ∈ Q ∧ ‖k 2‖ ∈ Icc r R} (v j))
    (ho : ∀ j, Ordered (cartesian c (v j))) (hn : ∀ j, normSector (cartesian c (v j)) ≤ 1)
    (l : Spins 3) (hw : SoftMarkWord c D s (fun j => softMarkFeed c B (a j) (d j) (u j)) 2 w)
    (hm : ∀ j, MemLp (w j) 2 volume) :
    Tendsto (fun j => (∫ k, conj (cartesian c (softPacket (a j) (v j)) k l) * w j k) /
      (a j : ℂ)^3) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,P,hPQ,hF,hP⟩ := softMark_enlarge hard hf
  obtain ⟨i,h⟩ := word_channel hw
  have hc := (ha.eventually (softMark_feed_cut hB hb hard hf hδ hP)).mono
    fun j hj y => hj (u j) (hu j) (d j) y i
  obtain ⟨cross,X,Y,σ,τ,z,he⟩ := feed_channel hPQ ha hstage i hc h r R
  let t j := a j * s j
  let f j := softMarkImage c B P (a j) (d j) (u j) σ i
  let K j := softMarkMasked cross X Y c D P Q j (a j)
  let E j k := ∫ q, ‖softMarkResponse cross (K j) (t j) (t j) (f j k) q‖^2
  have hE : ∀ᶠ j in atTop, ∀ k : Shell 1, ‖c.hbar • k 0‖ ∈ Icc r R →
      softMarkSliceEnergy c Q (a j) (w j) k = ‖z‖^2 * E j k := by
    filter_upwards [he,hc] with j hj hcut k hk
    exact softMark_feed_energy cross X Y D σ τ j (ha' j) hcut (s j) (s j) k z (w j) (hj k hk)
  obtain ⟨⟨C,hC⟩,hlim⟩ := softMark_image_response cross X Y D σ i hB hb hPQ hF hu hr R ha t t d
    (tendsto_atTop_mono (fun _ => le_abs_self _) hs)
  refine softMark_slice_dual hard.2.1 ha' hv ho hn l hm ⟨‖z‖^2*C,?_⟩ ?_
  · filter_upwards [hE,hC] with j hj hj'
    refine .of_forall fun k hk => ?_
    exact (hj k hk).trans_le (mul_le_mul_of_nonneg_left (hj' k hk) (sq_nonneg _))
  · filter_upwards [hlim] with k hk hband
    have ht := (hk hband).const_mul (‖z‖^2)
    rw [mul_zero] at ht
    exact ht.congr' (hE.mono fun _ hj => (hj k hband).symm)

end QG.Scalar.Scattering
