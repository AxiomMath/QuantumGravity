import QG.Scalar.Measurements.Area.LowBlock.Marked
import QG.Scalar.Measurements.Area.LowBlock.Window
import QG.Scalar.Measurements.Area.Modular.AreaWickFibreBound

/-! Uniform support, plateau and separated radii for the physical
low-frequency pairs. The marked bump has fixed relative width.
The actual step function will be approximated on the retained box. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Measurements.Area.LowBlock
open ScalarModel Boson Boson.Removal
open private radius scale radialTerm weightTerm weight_eq rho_mem radial_sum_plateau
  from QG.Boson.Dyadic

set_option maxHeartbeats 1000000

def lowRadius (R : ℝ) : ℝ := Real.exp (-R+2*Real.sqrt R)

structure BandScale (cut : ShearCut) (L R t : ℝ) : Prop where
  large : 100000 ≤ R
  first : (cut.first : ℝ) ≤ R/2
  one : 1 ≤ L
  size : Real.log L ≤ Real.sqrt R
  pos : 0 < t
  lo : -R - Real.sqrt R ≤ Real.log t
  hi : Real.log t ≤ -R

def bandCore (t : ℝ) (v : Space3) : Prop := t/4 ≤ ‖v‖ ∧ ‖v‖ ≤ 2*t

def bandBox (R t : ℝ) (v : Space3) : Prop := t/R ≤ ‖v‖ ∧ ‖v‖ ≤ R*t

variable {cut : ShearCut} {R L t : ℝ}

theorem BandScale.Rpos (b : BandScale cut L R t) : 0 < R := by linarith [b.large]
theorem BandScale.Lpos (b : BandScale cut L R t) : 0 < L := by linarith [b.one]

theorem BandScale.log_relative (b : BandScale cut L R t) :
    R ≤ Real.log (L/t) ∧ Real.log (L/t) ≤ 2*R := by
  rw [Real.log_div b.Lpos.ne' b.pos.ne']
  have hs := Real.sq_sqrt b.Rpos.le
  constructor
  · linarith [Real.log_nonneg b.one,b.hi]
  · nlinarith only [hs,sq_nonneg (Real.sqrt R-2),b.large,b.lo,b.size]

theorem BandScale.outer (b : BandScale cut L R t) : R * t ≤ lowRadius R := by
  apply (Real.log_le_log_iff (mul_pos b.Rpos b.pos) (Real.exp_pos _)).mp
  rw [Real.log_mul b.Rpos.ne' b.pos.ne',Real.log_exp]
  have hs := Real.sqrt_pos.mpr b.Rpos
  have h := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt b.Rpos.le] at h
  linarith [b.hi]

theorem BandScale.log_range (b : BandScale cut L R t) :
    Real.sqrt (Real.log (2 + 8 * (L/t))) ≤ R/8 := by
  have hL := b.Lpos
  have ht := b.pos
  have hr : 1 ≤ L/t := (Real.log_nonneg_iff (by positivity)).mp
    (b.Rpos.le.trans b.log_relative.1)
  have h := Real.log_le_log (show 0 < 2+8*(L/t) by positivity)
    (show 2 + 8*(L/t) ≤ 10*(L/t) by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at h
  have hs := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)
  have h₀ : 0 ≤ Real.log (2 + 8*(L/t)) := Real.log_nonneg (by linarith)
  apply (Real.sqrt_le_iff).mpr
  constructor
  · linarith [b.large]
  · nlinarith only [sq_nonneg (R-64), b.large, h, hs, b.log_relative.2]

private theorem BandScale.aperture (b : BandScale cut L R t) {q : ℝ} (h : t/(4*L) ≤ q) :
    QG.Scalar.Laboratory.areaWickFibreLog q ≤ R/8 := by
  have hL := b.Lpos
  have ht := b.pos
  have hq : 0 < q := lt_of_lt_of_le (by positivity) h
  apply max_le (by linarith [b.large])
  refine le_trans (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) ?_)) b.log_range
  apply add_le_add_right
  refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) h).trans_eq ?_
  field_simp
  norm_num

theorem BandScale.shell (b : BandScale cut L R t) (k : Shell 3)
    (hw : cut.weight (fun i => L⁻¹ • k i) ≠ 0)
    (i : Fin 3) (hi : bandCore t (k i)) (j : Fin 3) : bandBox R t (k j) := by
  have hL := b.Lpos
  have ht := b.pos
  have hR := b.Rpos
  obtain ⟨_,hu,hv⟩ := QG.Scalar.Laboratory.areaWick_fibre_shell cut _ hw i j
  simp only [norm_smul_of_nonneg (inv_nonneg.mpr hL.le),← div_eq_inv_mul] at hu hv
  have h := b.aperture (q := ‖k i‖ / L) (by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hi.1 hL.le)
  constructor
  · have h' : (t/4/L)/(2*(R/8)) ≤ ‖k j‖ / L := by
      refine le_trans ?_ hu
      exact div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hi.1 hL.le)
        (mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _)))
        (mul_le_mul_of_nonneg_left h (by norm_num))
    rw [show (t/4/L)/(2*(R/8)) = t/R/L by field_simp; norm_num] at h'
    exact (div_le_div_iff_of_pos_right hL).mp h'
  · have h' : ‖k j‖ / L ≤ 2*(2*t/L)*(R/8) := by
      refine hv.trans ?_
      exact mul_le_mul (by gcongr; exact hi.2) h (zero_le_one.trans (le_max_left _ _))
        (by positivity)
    rw [show 2*(2*t/L)*(R/8) = R*t/2/L by ring] at h'
    exact ((div_le_div_iff_of_pos_right hL).mp h').trans (by linarith [mul_pos hR ht])

theorem BandScale.placement_box (b : BandScale cut L R t) (p : MomentumPair)
    (hw : labWeight cut L p ≠ 0) (hi : bandCore t (-p.1-p.2)) :
    bandBox R t p.1 ∧ bandBox R t p.2 := by
  let k := planeTriple (p.1,-p.1-p.2)
  have h := b.shell k hw 1 hi
  have he : k 2 = p.2 := show -p.1 - (-p.1-p.2) = _ by abel
  exact ⟨h 0, he ▸ h 2⟩

private theorem BandScale.first_small (b : BandScale cut L R t) :
    4 * 2^cut.first ≤ L/t := by
  have hL := b.Lpos
  have ht := b.pos
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
    (Nat.cast_nonneg (α := ℝ) cut.first)
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4), b.first, b.large,
    b.log_relative.1]

private theorem BandScale.scale_aperture (b : BandScale cut L R t) {r : ℝ}
    (hr : L/t ≤ 8*r) : 64 ≤ Real.sqrt (Real.log (2+r)) := by
  have hq := div_pos b.Lpos b.pos
  have hr' : 0 < r := by linarith
  have h := Real.log_le_log hq hr
  rw [Real.log_mul (by norm_num) hr'.ne'] at h
  have ht : 64^2 ≤ Real.log (2+r) := by
    have h₈ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)
    linarith [Real.log_le_log hr' (show r ≤ 2+r by linarith), b.large, b.log_relative.1]
  exact (Real.le_sqrt (by norm_num) (by linarith)).mpr ht

/-- For comparable lengths the physical cutoff is exactly one. -/
theorem BandScale.plateau (b : BandScale cut L R t) (k : Shell 3) (hk : ∀ i, bandCore t (k i)) :
    cut.weight (fun i => L⁻¹ • k i) = 1 := by
  let l (i : Fin 3) := L⁻¹ • k i
  have hL := b.Lpos
  have ht := b.pos
  have hn (i : Fin 3) : ‖l i‖ = ‖k i‖ / L := by
    rw [show l i = L⁻¹ • k i from rfl,norm_smul_of_nonneg (by positivity),div_eq_inv_mul]
  have hl (i : Fin 3) : 0 < ‖l i‖ := by
    rw [hn]; exact div_pos (lt_of_lt_of_le (by positivity) (hk i).1) hL
  have h₀ : 0 < radius l := by
    apply Real.sqrt_pos.mpr
    exact Finset.sum_pos (fun i _ => pow_pos (hl i) _) Finset.univ_nonempty
  have hu : radius l ≤ 4*t/L := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h (i : Fin 3) : ‖l i‖^2 ≤ (2*t/L)^2 := by
      rw [hn]
      gcongr
      exact (hk i).2
    rw [Fin.sum_univ_three]
    refine (add_le_add (add_le_add (h 0) (h 1)) (h 2)).trans ?_
    rw [mul_div_assoc,mul_div_assoc]
    nlinarith only [sq_nonneg (t/L)]
  have hfirst : (2 : ℝ)^cut.first * radius l ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hL,one_mul,mul_left_comm,← mul_assoc]
    exact (le_div_iff₀ ht).mp b.first_small
  change cut.weight l = 1
  rw [weight_eq, ← radial_sum_plateau cut h₀ hfirst]
  congr 1
  funext j
  by_cases h : radialTerm cut (radius l) j = 0
  · simp only [weightTerm,h,zero_mul]
  have hr : 0 < scale cut j := by unfold scale; positivity
  have hd := (rho_mem cut h).1
  have hs : L/t ≤ 8 * scale cut j := by
    have hi := hd.trans_le (mul_le_mul_of_nonneg_left hu hr.le)
    rw [← mul_div_assoc,lt_div_iff₀ hL] at hi
    rw [div_le_iff₀ ht]
    linarith
  have hμ (i : Fin 3) :
      cut.mu (scale cut j * Real.sqrt (Real.log (2+scale cut j)) * ‖l i‖) = 1 := by
    apply cut.step.2.2
    have hi : radius l ≤ 16 * ‖l i‖ := by
      refine hu.trans ?_
      rw [hn,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [(hk i).1]) hL.le
    calc
      (2:ℝ) = 4*(1/2) := by norm_num
      _ ≤ 4*(scale cut j * radius l) := by gcongr
      _ ≤ 4*(scale cut j * (16 * ‖l i‖)) := by gcongr
      _ = (scale cut j * 64) * ‖l i‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b.scale_aperture hs)
        hr.le) (norm_nonneg _)
  simp only [weightTerm,hμ,Finset.prod_const_one,mul_one]

def firstWindow (x : Space3) : ℝ := radialWindow (‖x‖^2)

def secondWindow (x : Space3) : ℝ := radialWindow (4*‖x‖^2)

theorem firstWindow_ring {x : Space3} (h : firstWindow x ≠ 0) :
    6/7 < ‖x‖ ∧ ‖x‖ < 8/7 := by
  obtain ⟨hl,hu⟩ := radialWindow_support (Function.mem_support.mpr h)
  constructor <;> nlinarith [norm_nonneg x]

theorem secondWindow_ring {x : Space3} (h : secondWindow x ≠ 0) :
    3/7 < ‖x‖ ∧ ‖x‖ < 4/7 := by
  obtain ⟨hl,hu⟩ := radialWindow_support (Function.mem_support.mpr h)
  constructor <;> nlinarith [norm_nonneg x]

theorem windows_output_ring {x y : Space3} (hx : firstWindow x ≠ 0)
    (hy : secondWindow y ≠ 0) : 1/4 < ‖-x-y‖ ∧ ‖-x-y‖ < 2 := by
  have hx' := firstWindow_ring hx
  have hy' := secondWindow_ring hy
  rw [sub_eq_add_neg,← neg_add, norm_neg]
  constructor
  · linarith [norm_sub_le (x+y) y, show ‖x+y-y‖ = ‖x‖ by rw [add_sub_cancel_right]]
  · linarith [norm_add_le x y]

theorem bandCore_smul (ht : 0 < t) {x : Space3} (hx : bandCore 1 x) :
    bandCore t (t • x) := by
  unfold bandCore
  rw [norm_smul_of_nonneg ht.le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hx.1 ht.le]
  · linarith [mul_le_mul_of_nonneg_left hx.2 ht.le]

theorem BandScale.window_plateau (b : BandScale cut L R t) {x y : Space3}
    (hx : firstWindow x ≠ 0) (hy : secondWindow y ≠ 0) (k : Shell 3)
    (hk : ∀ i, k i = t • x ∨ k i = t • y ∨ k i = t • (-x-y)) :
    cut.weight (fun i => L⁻¹ • k i) = 1 := by
  apply b.plateau
  intro i
  rcases hk i with h|h|h
  · rw [h]; exact bandCore_smul b.pos (by constructor <;> linarith [firstWindow_ring hx])
  · rw [h]; exact bandCore_smul b.pos (by constructor <;> linarith [secondWindow_ring hy])
  · rw [h]; exact bandCore_smul b.pos (by constructor <;> linarith [windows_output_ring hx hy])

/-- A single family of bands can be indexed by all slots, rows and
copies. The box around each radius misses the cores of all the rest. -/
theorem exists_bands {ι : Type} [Fintype ι] (cut : ShearCut)
    (hR : 100000 ≤ R) (hf : (cut.first : ℝ) ≤ R/2) (hL : 1 ≤ L) (hsize : Real.log L ≤ Real.sqrt R)
    (hcount : (Fintype.card ι : ℝ) * (4 * Real.log R) ≤ Real.sqrt R) :
    ∃ t : ι → ℝ, (∀ i, BandScale cut L R (t i)) ∧
      (∀ i j, i ≠ j → ∀ v, bandBox R (t i) v → ¬bandCore (t j) v) := by
  let l (i : ι) : ℝ := ((Fintype.equivFin ι i).val : ℝ)
  let t (i : ι) := Real.exp (-R - l i * (4 * Real.log R))
  have h₀ : 1 < R := by linarith
  have hr := Real.log_pos h₀
  have hR' : 0 < R := by linarith
  have hsep (i j : ι) (h : Fintype.equivFin ι i < Fintype.equivFin ι j) :
      R^4 * t j ≤ t i := by
    apply (Real.log_le_log_iff (mul_pos (by positivity) (Real.exp_pos _)) (Real.exp_pos _)).mp
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_pow,Real.log_exp,Real.log_exp]
    have hl : l i + 1 ≤ l j := by
      unfold l
      exact_mod_cast (show (Fintype.equivFin ι i).val+1 ≤ (Fintype.equivFin ι j).val from h)
    push_cast
    linarith [mul_le_mul_of_nonneg_right hl hr.le]
  have hsep' (i j : ι) (h : Fintype.equivFin ι i < Fintype.equivFin ι j) :
      4 * R * t j < t i := by
    have h₄ : 4 * R < R^4 := by
      have h' : (4:ℝ) < R^3 := by linarith [le_self_pow₀ h₀.le (by decide : 3 ≠ 0)]
      rw [show R^4 = R^3*R from pow_succ R 3]
      exact mul_lt_mul_of_pos_right h' hR'
    exact (mul_lt_mul_of_pos_right h₄ (Real.exp_pos _)).trans_le (hsep i j h)
  refine ⟨t, fun i => ⟨hR,hf,hL,hsize,Real.exp_pos _,?_,?_⟩,?_⟩
  · unfold t
    rw [Real.log_exp]
    have hle : l i ≤ (Fintype.card ι : ℝ) := by
      unfold l
      exact_mod_cast (Fintype.equivFin ι i).isLt.le
    linarith [mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 4 * Real.log R)]
  · unfold t
    rw [Real.log_exp]
    have h : 0 ≤ l i := Nat.cast_nonneg _
    linarith [mul_nonneg h hr.le]
  intro i j hij v hv hc
  rcases lt_or_gt_of_ne ((Fintype.equivFin ι).injective.ne hij) with h|h
  · have hh := (div_le_iff₀ hR').mp hv.1
    linarith [hsep' i j h,mul_le_mul_of_nonneg_right hc.2 hR'.le,
      mul_pos hR' (show 0 < t j from Real.exp_pos _)]
  · linarith [hsep' j i h,hv.2,hc.1]

end QG.Scalar.Measurements.Area.LowBlock
