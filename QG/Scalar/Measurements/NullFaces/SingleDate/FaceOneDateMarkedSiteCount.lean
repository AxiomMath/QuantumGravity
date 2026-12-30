import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateTaggedPassiveSupport

/-! Count the original Fourier sites in `sp:V:split` and `sp:V:marked`. The spatial
localization and the omitted-site operator bounds are separate from this finite count. -/

noncomputable section

open Filter Set WithLp
open scoped Classical BigOperators

namespace QG.Scalar.Laboratory

open QG.ScalarModel
open private dyad sum_dyad_pow_le bose bose_nonneg bose_antitone dyad_pos sum_bose_full from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePassiveCount

private def integerBox (a : ℝ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-⌊a⌋) ⌊a⌋

private theorem mem_integerBox {a : ℝ} {n : Fin 3 → ℤ} :
    n ∈ integerBox a ↔ ∀ i, |(n i : ℝ)| ≤ a := by
  rw [integerBox, Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  rw [Finset.mem_Icc, abs_le]
  have hl : -⌊a⌋ ≤ n i ↔ -a ≤ (n i : ℝ) := by
    rw [neg_le, Int.le_floor, Int.cast_neg, neg_le]
  rw [hl, Int.le_floor]

private theorem integerBox_card {a : ℝ} (ha : 0 ≤ a) :
    ((integerBox a).card : ℝ) ≤ (1 + 2 * a) ^ 3 := by
  have hf : (0 : ℤ) ≤ ⌊a⌋ := Int.floor_nonneg.mpr ha
  have hi : (0 : ℤ) ≤ ⌊a⌋ + 1 - -⌊a⌋ := by omega
  have hcast : ((((⌊a⌋ + 1 - -⌊a⌋ : ℤ).toNat) : ℕ) : ℝ) = (⌊a⌋ : ℝ) + 1 - -(⌊a⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hi
  rw [integerBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, Int.card_Icc, hcast]
  apply pow_le_pow_left₀ (by linarith [show (0 : ℝ) ≤ (⌊a⌋ : ℤ) by exact_mod_cast hf])
  linarith [Int.floor_le a]

variable {ι : Type} (side : ι → ℝ)

/-- The fixed physical collar bounds each integer coordinate in the original
tagged lattice with spacing `2π/l_Q`. -/
theorem oneDateLatticeSite_index_le {l : OneDateSiteLabel ι} {R : ℝ}
    (hside : 0 < side l.1.1) (h : ‖(oneDateLatticeSite side l.1 l.2).position‖ ≤ R)
    (i : Fin 3) : |(l.2 i : ℝ)| ≤ R * side l.1.1 / (2 * Real.pi) := by
  have hcoord := (PiLp.norm_apply_le (oneDateLatticeSite side l.1 l.2).position i).trans h
  change ‖(2 * Real.pi / side l.1.1) * (l.2 i : ℝ)‖ ≤ R at hcoord
  have hp : 0 < 2 * Real.pi := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hp hside), div_mul_eq_mul_div] at hcoord
  apply (le_div_iff₀ hp).mpr
  simpa only [mul_comm] using (div_le_iff₀ hside).mp hcoord

/-- All literal lattice sites on the given tagged cubes whose original spatial
positions lie in the collar ball. The auxiliary ordinary coordinates do not
enter the definition. The supplied `L` bounds the enlarged side by `L*d`. -/
def oneDateCollarSites (cubes : Finset ι) (R L d : ℝ) : Finset (OneDateSiteLabel ι) :=
  (((cubes ×ˢ (Finset.univ : Finset (Fin 3))) ×ˢ integerBox (R * L * d / (2 * Real.pi))).filter
    fun l => ‖(oneDateLatticeSite side l.1 l.2).position‖ ≤ R)

theorem mem_oneDateCollarSites {cubes : Finset ι} {R L d : ℝ} (hR : 0 ≤ R)
    (hside : ∀ Q ∈ cubes, 0 < side Q) (hupper : ∀ Q ∈ cubes, side Q ≤ L * d)
    (l : OneDateSiteLabel ι) :
    l ∈ oneDateCollarSites side cubes R L d ↔
      l.1.1 ∈ cubes ∧ ‖(oneDateLatticeSite side l.1 l.2).position‖ ≤ R := by
  rw [oneDateCollarSites, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
    mem_integerBox]
  simp only [Finset.mem_univ, and_true]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨hQ, h⟩ => ⟨⟨hQ, ?_⟩, h⟩⟩
  intro i
  refine (oneDateLatticeSite_index_le side (hside _ hQ) h i).trans ?_
  rw [mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hupper _ hQ) hR) (by positivity)

/-- Exact envelope before using `d ≥ 1`. There are three polarizations and
each of the three integer coordinates contributes at most `1 + 2a`. -/
theorem oneDateCollarSites_card_le (cubes : Finset ι) {R L d : ℝ}
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hd : 0 ≤ d) :
    ((oneDateCollarSites side cubes R L d).card : ℝ) ≤
      3 * cubes.card * (1 + 2 * (R * L * d / (2 * Real.pi))) ^ 3 := by
  let a := R * L * d / (2 * Real.pi)
  have hc := Finset.card_filter_le
    ((cubes ×ˢ (Finset.univ : Finset (Fin 3))) ×ˢ integerBox a)
    (fun l => ‖(oneDateLatticeSite side l.1 l.2).position‖ ≤ R)
  calc
    _ ≤ ((cubes.card * 3 * (integerBox a).card : ℕ) : ℝ) := by
      unfold oneDateCollarSites
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hc
      exact_mod_cast hc
    _ ≤ _ := by
      push_cast
      rw [mul_comm (cubes.card : ℝ) 3]
      exact mul_le_mul_of_nonneg_left (integerBox_card (by dsimp [a]; positivity)) (by positivity)

/-- One constant for all dyadic levels and finite prefixes, depending only on
the cube count, fixed spatial collar radius and relative enlarged side bound. -/
def oneDateCollarCountConstant (M : ℕ) (R L : ℝ) : ℝ :=
  3 * M * (1 + 2 * (R * L / (2 * Real.pi))) ^ 3

theorem oneDateCollarCountConstant_nonneg (M : ℕ) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) :
    0 ≤ oneDateCollarCountConstant M R L := by
  unfold oneDateCollarCountConstant
  positivity

theorem oneDateCollarSites_card_cubic (cubes : Finset ι) {M : ℕ}
    (hcubes : cubes.card ≤ M) {R L d : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hd : 1 ≤ d) :
    ((oneDateCollarSites side cubes R L d).card : ℝ) ≤ oneDateCollarCountConstant M R L * d ^ 3 := by
  let a := R * L / (2 * Real.pi)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hm : (cubes.card : ℝ) ≤ M := by exact_mod_cast hcubes
  have hh : 1 + 2 * (R * L * d / (2 * Real.pi)) ≤ (1 + 2*a) * d := by
    rw [mul_div_assoc, show R * L * (d / (2 * Real.pi)) = a * d by dsimp [a]; ring]
    linarith
  refine (oneDateCollarSites_card_le side cubes hR hL (zero_le_one.trans hd)).trans ?_
  unfold oneDateCollarCountConstant
  rw [mul_assoc (3 * (M : ℝ)), ← mul_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num))
    (pow_le_pow_left₀ (by positivity) hh _) (by positivity) (by positivity)

/-- A fixed scaled Cartesian mesh needs only a fixed number of cube tags:
each cube has its distinct integer grid address inside this coordinate box. -/
theorem oneDateMeshCubeCount (cubes : Finset ι) (address : ι → Fin 3 → ℤ) {m : ℕ}
    (hinj : Set.InjOn address cubes) (haddress : ∀ Q ∈ cubes, ∀ j, |(address Q j : ℝ)| ≤ m) :
    cubes.card ≤ (2*m+1)^3 := by
  have h := Finset.card_le_card_of_injOn address
    (t := integerBox (m : ℝ)) (fun Q hQ => mem_integerBox.mpr (haddress Q hQ)) hinj
  have hr := integerBox_card (a := (m : ℝ)) (by positivity)
  have hc : (cubes.card : ℝ) ≤ (1 + 2 * (m : ℝ)) ^ 3 :=
    (show (cubes.card : ℝ) ≤ (integerBox (m : ℝ)).card by exact_mod_cast h).trans hr
  rw [add_comm 1] at hc
  exact_mod_cast hc

/-- If a cube with the stated mesh address meets the dyad box within a
fixed number of mesh widths, its address is uniformly bounded. The padding
allows the fixed enlargement of the original cubes. -/
theorem oneDateMeshCubeCount_of_meets (cubes : Finset ι) (address : ι → Fin 3 → ℤ)
    {meshDivisions padding : ℕ} (hdiv : 0 < meshDivisions) {d : ℝ} (hd : 0 < d)
    (hinj : Set.InjOn address cubes)
    (hmeets : ∀ Q ∈ cubes, ∃ k : Space3, (∀ j, |k j| ≤ 2*d) ∧
      ∀ j, |k j - (d / meshDivisions) * (address Q j : ℝ)| ≤ padding * (d / meshDivisions)) :
    cubes.card ≤ (2 * (2 * meshDivisions + padding) + 1) ^ 3 := by
  apply oneDateMeshCubeCount cubes address hinj
  intro Q hQ j
  obtain ⟨k, hk, ha⟩ := hmeets Q hQ
  let δ := d / (meshDivisions : ℝ)
  have hδ : 0 < δ := div_pos hd (by exact_mod_cast hdiv)
  have hδd : δ * (meshDivisions : ℝ) = d := div_mul_cancel₀ d (by positivity)
  have hk' := abs_le.mp (hk j)
  have ha' := abs_le.mp (ha j)
  apply abs_le.mpr
  push_cast
  constructor
  · apply (mul_le_mul_iff_of_pos_left hδ).mp
    change δ * -(2 * (meshDivisions : ℝ) + (padding : ℝ)) ≤ δ * (address Q j : ℝ)
    nlinarith [hk'.1, ha'.2, hδd]
  · apply (mul_le_mul_iff_of_pos_left hδ).mp
    change δ * (address Q j : ℝ) ≤ δ * (2 * (meshDivisions : ℝ) + (padding : ℝ))
    nlinarith [hk'.2, ha'.1, hδd]

section TaggedList

variable {N : ℕ} (cubes : Fin N → Finset ι) (R L : ℝ)

/-- The dependent finite list at one dyadic level. Cube families at
excluded levels can be empty, including below the marked lower cutoff. -/
abbrev OneDateCollarMode (j : Fin N) :=
  ↥(oneDateCollarSites side (cubes j) R L ((2 : ℝ) ^ (j : ℕ)))

theorem oneDateCollarMode_tag_mem {j : Fin N} (v : OneDateCollarMode side cubes R L j) :
    v.val.1.1 ∈ cubes j :=
  (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp v.property).1).1).1

theorem oneDateCollarMode_card {M : ℕ} (hcubes : ∀ j, (cubes j).card ≤ M)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (j : Fin N) :
    (Fintype.card (OneDateCollarMode side cubes R L j) : ℝ) ≤
      oneDateCollarCountConstant M R L * ((2 : ℝ) ^ (j : ℕ)) ^ 3 := by
  rw [Fintype.card_coe]
  exact oneDateCollarSites_card_cubic side (cubes j) (hcubes j) hR hL (one_le_pow₀ (by norm_num))

variable (level : ι → ℕ) (hlevel : ∀ j Q, Q ∈ cubes j → level Q = (j : ℕ))

/-- Recover the literal full selected label from its level and list entry. -/
def oneDateCollarLabelEmbedding : (Σ j, OneDateCollarMode side cubes R L j) ↪ OneDateSiteLabel ι := by
  refine ⟨fun i => i.2.val, ?_⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ (he : a.val = b.val)
  have hi : i = j := Fin.ext ((hlevel i _ (oneDateCollarMode_tag_mem side cubes R L a)).symm.trans
    ((congrArg (fun l : OneDateSiteLabel ι => level l.1.1) he).trans
      (hlevel j _ (oneDateCollarMode_tag_mem side cubes R L b))))
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext he)

def oneDateCollarLabels : Finset (OneDateSiteLabel ι) :=
  Finset.univ.map (oneDateCollarLabelEmbedding side cubes R L level hlevel)

def oneDateCollarLabelsEquiv :
    (Σ j, OneDateCollarMode side cubes R L j) ≃ ↥(oneDateCollarLabels side cubes R L level hlevel) := by
  let e := oneDateCollarLabelEmbedding side cubes R L level hlevel
  refine Equiv.ofBijective (fun i => ⟨e i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩) ⟨?_, ?_⟩
  · intro a b h
    exact e.injective (congrArg Subtype.val h)
  · intro t
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp t.property
    exact ⟨i, Subtype.ext hi⟩

/-- No spatial lattice point inside the collar is omitted from the labeled
list on any of the retained dyadic cubes. -/
theorem mem_oneDateCollarLabels (hR : 0 ≤ R) (hside : ∀ Q, 0 < side Q)
    (hupper : ∀ j Q, Q ∈ cubes j → side Q ≤ L * (2 : ℝ) ^ (j : ℕ)) (l : OneDateSiteLabel ι) :
    l ∈ oneDateCollarLabels side cubes R L level hlevel ↔
      (∃ j, l.1.1 ∈ cubes j) ∧ ‖(oneDateLatticeSite side l.1 l.2).position‖ ≤ R := by
  constructor
  · intro h
    obtain ⟨⟨j, i⟩, _, rfl⟩ := Finset.mem_map.mp h
    have hi := (mem_oneDateCollarSites side hR (fun Q _ => hside Q) (hupper j) i.val).mp i.property
    exact ⟨⟨j, hi.1⟩, hi.2⟩
  · rintro ⟨⟨j, hj⟩, hl⟩
    exact Finset.mem_map.mpr ⟨⟨j, ⟨l, (mem_oneDateCollarSites side hR
      (fun Q _ => hside Q) (hupper j) l).mpr ⟨hj, hl⟩⟩⟩, Finset.mem_univ _, rfl⟩

section Price

variable {C : TaggedCubes ι} {G : OneDateOrdinaryGuard} (W : OneDateDyadWindow G)
  (P : OneDateCubeFloor C W.price)

/-- Pricing the selected entries by the original tagged chart supplies the
same dyadic floor used by both the rank and Bose sums. -/
theorem oneDateCollarLabels_price_floor
    (hfloor : ∀ j Q, Q ∈ cubes j → P.floor Q = (2 : ℝ) ^ (j : ℕ))
    (i : Σ j, OneDateCollarMode side cubes R L j) :
    (2 : ℝ) ^ (i.1 : ℕ) ≤ oneDateTaggedSitePrice (Function.Embedding.subtype _)
      W P (oneDateCollarLabelsEquiv side cubes R L level hlevel) i := by
  change (2 : ℝ) ^ (i.1 : ℕ) ≤ P.price i.2.val.1.1
  exact (hfloor i.1 _ (oneDateCollarMode_tag_mem side cubes R L i.2)).ge.trans
    (P.floor_le_price i.2.val.1.1)

end Price
end TaggedList

section MarkedCutoff

variable {N : ℕ} (cubes : Fin N → Finset ι) (Z α R L : ℝ)

/-- The marked cutoff keeps cube dyads from `Z^(α/2)` upward, within the
given finite prefix of original tagged cubes. -/
def oneDateMarkedCubes (j : Fin N) : Finset ι :=
  (cubes j).filter (fun _ => Z ^ (α / 2) ≤ (2 : ℝ) ^ (j : ℕ))

theorem oneDateMarkedCubes_card_le (j : Fin N) :
    (oneDateMarkedCubes cubes Z α j).card ≤ (cubes j).card :=
  Finset.card_filter_le ..

variable (level : ι → ℕ) (hlevel : ∀ j Q, Q ∈ cubes j → level Q = (j : ℕ))

/-- The finite `Xplus` prefix consists of the original tagged sites in the
larger fixed spatial collar and on the marked upper dyads. -/
def oneDateMarkedLabels : Finset (OneDateSiteLabel ι) :=
  oneDateCollarLabels side (oneDateMarkedCubes cubes Z α) R L level
    (fun j Q h => hlevel j Q (Finset.mem_filter.mp h).1)

theorem mem_oneDateMarkedLabels (hR : 0 ≤ R) (hside : ∀ Q, 0 < side Q)
    (hupper : ∀ j Q, Q ∈ cubes j → side Q ≤ L * (2 : ℝ) ^ (j : ℕ)) (l : OneDateSiteLabel ι) :
    l ∈ oneDateMarkedLabels side cubes Z α R L level hlevel ↔
      (∃ j, l.1.1 ∈ cubes j ∧ Z ^ (α / 2) ≤ (2 : ℝ) ^ (j : ℕ)) ∧
      ‖(oneDateLatticeSite side l.1 l.2).position‖ ≤ R := by
  unfold oneDateMarkedLabels
  simpa only [oneDateMarkedCubes, Finset.mem_filter] using
    (mem_oneDateCollarLabels side (oneDateMarkedCubes cubes Z α) R L level
      (fun j Q h => hlevel j Q (Finset.mem_filter.mp h).1) hR hside
      (fun j Q h => hupper j Q (Finset.mem_filter.mp h).1) l)

end MarkedCutoff

/-- Sum through a finite dyadic prefix. This supplies the original low list
count and the polynomial high-prefix count without a factor for the number
of levels. -/
theorem oneDateCollarMode_card_prefix {n M : ℕ} (cubes : Fin (n+1) → Finset ι)
    (hcubes : ∀ j, (cubes j).card ≤ M) {R L T : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hT : (2 : ℝ) ^ n ≤ T) :
    (Fintype.card (Σ j, OneDateCollarMode side cubes R L j) : ℝ) ≤
      (2 * oneDateCollarCountConstant M R L) * T ^ 3 := by
  let K := oneDateCollarCountConstant M R L
  have hK : 0 ≤ K := oneDateCollarCountConstant_nonneg M hR hL
  rw [Fintype.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ j : Fin (n+1), K * ((2 : ℝ) ^ (j : ℕ)) ^ 3 :=
      Finset.sum_le_sum fun j _ => oneDateCollarMode_card side cubes R L hcubes hR hL j
    _ = K * ∑ j ∈ Finset.range (n+1), (dyad j) ^ 3 := by
      rw [← Finset.mul_sum]
      exact congrArg (K * ·) (Fin.sum_univ_eq_sum_range (fun j => dyad j ^ 3) (n+1))
    _ ≤ K * (2 * (dyad n) ^ 3) :=
      mul_le_mul_of_nonneg_left (sum_dyad_pow_le n 3 (by norm_num)) hK
    _ ≤ _ := by
      rw [← mul_assoc, mul_comm K 2]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hT _) (by positivity)


/-- Uniform polynomial size for every finite prefix contained in the
frequency bound `Z^p`. The same estimate at exponent `α` bounds the low list. -/
theorem oneDateCollarMode_card_polynomial {n M : ℕ} (cubes : Fin (n+1) → Finset ι)
    (hcubes : ∀ j, (cubes j).card ≤ M) {R L Z p : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hZ : 0 ≤ Z) (hT : (2 : ℝ) ^ n ≤ Z ^ p) :
    (Fintype.card (Σ j, OneDateCollarMode side cubes R L j) : ℝ) ≤
      (2 * oneDateCollarCountConstant M R L) * Z ^ (3 * p) := by
  refine (oneDateCollarMode_card_prefix side cubes hcubes hR hL hT).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hZ]
  rw [Nat.cast_ofNat, mul_comm p 3]

/-- The logarithm of the Bose partition product on this physical prefix,
uniformly in the number of levels and the original cube prices. -/
theorem oneDateCollar_bose_sum {N M : ℕ} (cubes : Fin N → Finset ι)
    (hcubes : ∀ j, (cubes j).card ≤ M) {R L β : ℝ}
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (price : ι → ℝ) (hprice : ∀ j Q, Q ∈ cubes j → (2 : ℝ) ^ (j : ℕ) ≤ price Q) :
    (∑ i : Σ j, OneDateCollarMode side cubes R L j,
      -Real.log (1 - Real.exp (- (β * price i.2.val.1.1)))) ≤
      50 * oneDateCollarCountConstant M R L * β⁻¹ ^ 3 := by
  let K := oneDateCollarCountConstant M R L
  have hK : 0 ≤ K := oneDateCollarCountConstant_nonneg M hR hL
  change (∑ i : Σ j, OneDateCollarMode side cubes R L j, bose (β * price i.2.val.1.1)) ≤ _
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ j : Fin N, K * (dyad j ^ 3 * bose (β * dyad j)) := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ ∑ _ : OneDateCollarMode side cubes R L j, bose (β * dyad j) := by
          apply Finset.sum_le_sum
          intro i _
          exact bose_antitone (mul_pos hβ (dyad_pos _)) (mul_le_mul_of_nonneg_left
            (hprice j _ (oneDateCollarMode_tag_mem side cubes R L i)) hβ.le)
        _ = (Fintype.card (OneDateCollarMode side cubes R L j) : ℝ) * bose (β * dyad j) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (oneDateCollarMode_card side cubes R L hcubes hR hL j)
            (bose_nonneg (mul_pos hβ (dyad_pos _)))
    _ ≤ K * (50 * β⁻¹ ^ 3) := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => dyad j ^ 3 * bose (β * dyad j))]
      exact mul_le_mul_of_nonneg_left (sum_bose_full hβ hβ₁ N) hK
    _ = _ := by change _ = 50 * K * β⁻¹ ^ 3; ring

end QG.Scalar.Laboratory
