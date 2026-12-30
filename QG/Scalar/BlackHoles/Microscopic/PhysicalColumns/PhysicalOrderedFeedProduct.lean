import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreEmbedding
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry
import QG.Scalar.Scattering.Shifts.HardShiftSymmetricPairing
import QG.Scalar.Scattering.PhaseSpace.Spectator
import QG.Canonical.BlackHoles.BodyPlacement
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.TwoWaves
import QG.Scalar.Fields.Occupation.FockSector

/-! Number, energy and per-leg support under the literal exponential-vector product. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Microscopic.PhysicalOrderedFeedProduct

open private product_memLp from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreEmbedding
open private exists_singleOccupation from QG.Scalar.Scattering.Radial.Injections
open private vacancyFock_coherent_single_pairing from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry
open private exponential_total from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.TwoWaves

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c}

def Bounds (c : Constants) (N E : ℝ) (ok : Component → ℝ → Prop)
    (n : ℕ) (k : Shell n) (σ : Spins n) : Prop :=
  (n : ℝ) ≤ N ∧ Body.energy c k ≤ E ∧ ∀ i, ok (σ i) (frequency c (k i))

abbrev Supported (x : Realized c) (N E : ℝ) (ok : Component → ℝ → Prop) (u : x.H.E) :=
  QG.Canonical.BodyPlacement.Supported x u (Bounds c N E ok)

private def parts {V : Type*} (a b : ℕ) (k : Fin (a+b) → V) : (Fin a → V) × (Fin b → V) :=
  (fun i => k (Fin.castAdd b i), fun j => k (Fin.natAdd a j))

private theorem parts_append {V : Type*} (a b : ℕ) (k : (Fin a → V) × (Fin b → V)) :
    parts a b (Fin.append k.1 k.2) = k := by
  ext <;> simp [parts]

private def appendEquiv {V : Type*} (a b : ℕ) :
    ((Fin a → V) × (Fin b → V)) ≃ (Fin (a+b) → V) where
  toFun p := Fin.append p.1 p.2
  invFun := parts a b
  left_inv := parts_append a b
  right_inv k := by
    funext i
    exact Fin.addCases (fun j => by simp [parts]) (fun j => by simp [parts]) i

private theorem parts_preserving (a b : ℕ) :
    MeasurePreserving (parts (V := Space3) a b) volume ((volume : Measure (Shell a)).prod volume) := by
  let A := QG.Scalar.Scattering.fin_append_volume_preserving (V := Space3) a b
  have hm : Measurable (parts (V := Space3) a b) := by unfold parts; fun_prop
  refine ⟨hm, ?_⟩
  rw [← A.map_eq, Measure.map_map hm A.measurable]
  exact (Measure.map_congr (ae_of_all _ (parts_append a b))).trans Measure.map_id

private def ordered {a b : ℕ} (u : Sector a) (v : Sector b) : Sector (a+b) :=
  fun k σ => u (parts a b k).1 (fun i => σ (Fin.castAdd b i)) *
    v (parts a b k).2 (fun j => σ (Fin.natAdd a j))

private theorem ordered_memLp {a b : ℕ} {u : Sector a} {v : Sector b}
    (hu : SymmetricSector u) (hv : SymmetricSector v) (σ : Spins (a+b)) :
    MemLp (fun k => ordered u v k σ) 2 volume := by
  let f (k : Shell a) := u k (fun i => σ (Fin.castAdd b i))
  let g (k : Shell b) := v k (fun j => σ (Fin.natAdd a j))
  have hf : MemLp f 2 volume := hu.1 _
  have hg : MemLp g 2 volume := hv.1 _
  have h :
      MemLp (fun k : Shell a × Shell b => f k.1 * g k.2) 2 (volume.prod volume) :=
    (product_memLp (hf.toLp f) (hg.toLp g)).ae_eq (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.coeFn_toLp,
        Measure.quasiMeasurePreserving_snd.ae hg.coeFn_toLp] with k hk hl
      exact congrArg₂ (· * ·) hk hl)
  exact h.comp_measurePreserving (parts_preserving a b)

private theorem ordered_valid {a b : ℕ} {u : Sector a} {v : Sector b}
    (hu : SymmetricSector u) (hv : SymmetricSector v) :
    QG.ScalarModel.Ordered (ordered u v) := by
  refine ⟨ordered_memLp hu hv, ?_⟩
  have hp := (parts_preserving a b).quasiMeasurePreserving
  filter_upwards [hp.ae (Measure.quasiMeasurePreserving_fst.ae hu.2.2),
    hp.ae (Measure.quasiMeasurePreserving_snd.ae hv.2.2)] with k hku hkv σ i
  refine Fin.addCases (fun l => ?_) (fun r => ?_) i
  · have hs (d : Component) :
        (fun j => Function.update σ (Fin.castAdd b l) d (Fin.castAdd b j)) =
        Function.update (fun j => σ (Fin.castAdd b j)) l d := by
      funext j
      by_cases h : j = l
      · subst j
        simp
      · rw [Function.update_of_ne h]
        exact Function.update_of_ne (show Fin.castAdd b j ≠ Fin.castAdd b l from
          fun he => h (Fin.ext (congrArg (fun i : Fin (a+b) => i.val) he))) _ _
    have ht (d : Component) :
        (fun j => Function.update σ (Fin.castAdd b l) d (Fin.natAdd a j)) =
        fun j => σ (Fin.natAdd a j) := by
      funext j
      exact Function.update_of_ne (by intro h; have hv := congrArg Fin.val h; simp at hv; omega) _ _
    simp only [ordered, hs, ht]
    have h := QG.Boson.screen_smul (v (parts a b k).2 (fun j => σ (Fin.natAdd a j)))
      (hku (fun j => σ (Fin.castAdd b j)) l)
    convert h using 1 <;> first | rfl | (funext d; exact mul_comm _ _)
  · have hs (d : Component) :
        (fun j => Function.update σ (Fin.natAdd a r) d (Fin.natAdd a j)) =
        Function.update (fun j => σ (Fin.natAdd a j)) r d := by
      funext j
      by_cases h : j = r
      · subst j
        simp
      · rw [Function.update_of_ne h, Function.update_of_ne (fun he => h (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))))]
    have ht (d : Component) :
        (fun j => Function.update σ (Fin.natAdd a r) d (Fin.castAdd b j)) =
        fun j => σ (Fin.castAdd b j) := by
      funext j
      exact Function.update_of_ne (by intro h; have hv := congrArg Fin.val h; simp at hv; omega) _ _
    simp only [ordered, hs, ht]
    exact QG.Boson.screen_smul (u (parts a b k).1 (fun j => σ (Fin.castAdd b j))) (hkv _ r)

private def factorialRoot (n : ℕ) : ℂ := (Real.sqrt n.factorial : ℝ)

private theorem factorialRoot_ne (n : ℕ) : factorialRoot n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos n)).ne'

private def joined {a b : ℕ} (u : Sector a) (v : Sector b) : Sector (a+b) :=
  (factorialRoot (a+b) / (factorialRoot a * factorialRoot b)) • symmetrize (ordered u v)

private theorem valid_smul {n : ℕ} {u : Sector n} (hu : SymmetricSector u) (z : ℂ) :
    SymmetricSector (z • u) := by
  refine ⟨fun i => (hu.1 i).const_mul z, fun π => ?_, ?_⟩
  · filter_upwards [hu.2.1 π] with k hk i
    exact congrArg (z * ·) (hk i)
  · filter_upwards [hu.2.2] with k hk i j
    exact QG.Boson.screen_smul z (hk i j)

private theorem join_pairing {a b : ℕ} {u : Sector a} {v : Sector b}
    (hu : SymmetricSector u) (hv : SymmetricSector v)
    {f : Amp} (hf : Amplitude f) :
    sectorInner (exponentialSector f (a+b)) (joined u v) =
      sectorInner (exponentialSector f a) u * sectorInner (exponentialSector f b) v := by
  rw [joined, sector_smul_right, QG.Scalar.Scattering.sectorInner_symmetrize_right
    (exponential_valid hf _) (ordered_memLp hu hv)]
  let J := QG.Scalar.Scattering.fin_append_volume_preserving (V := Space3) a b
  let E := factorialRoot (a+b) / (factorialRoot a * factorialRoot b)
  change E * sectorInner (exponentialSector f (a+b)) (ordered u v) = _
  unfold sectorInner
  let e : Shell a × Shell b ≃ᵐ Shell (a+b) :=
    ⟨appendEquiv a b, J.measurable, (parts_preserving a b).measurable⟩
  rw [← integral_const_mul, ← J.integral_comp e.measurableEmbedding (fun k =>
    E * ∑ σ, conj (exponentialSector f (a+b) k σ) * ordered u v k σ), ← integral_prod_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  dsimp only
  rw [Finset.mul_sum]
  let split : (Spins a × Spins b) ≃ Spins (a+b) := appendEquiv a b
  rw [← Equiv.sum_comp split, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change E * (conj (exponentialSector f (a+b) (Fin.append k.1 k.2) (Fin.append i j)) *
      ordered u v (Fin.append k.1 k.2) (Fin.append i j)) = _
  simp only [ordered, parts_append, Fin.append_left, Fin.append_right, exponentialSector,
    Fin.prod_univ_add, map_div₀, map_mul, Complex.conj_ofReal]
  change E * ((conj (∏ l, f (k.1 l) (i l)) * conj (∏ l, f (k.2 l) (j l)) /
    factorialRoot (a+b)) * (u k.1 i * v k.2 j)) = _
  change _ = (conj (∏ l, f (k.1 l) (i l)) / factorialRoot a * u k.1 i) *
    (conj (∏ l, f (k.2 l) (j l)) / factorialRoot b * v k.2 j)
  dsimp only [E]
  field_simp [factorialRoot_ne]

private theorem ordered_bounds {a b : ℕ} {u : Sector a} {v : Sector b}
    {N M E F : ℝ} {ok : Component → ℝ → Prop}
    (hu : ∀ᵐ k ∂volume, ∀ σ, u k σ ≠ 0 → Bounds c N E ok a k σ)
    (hv : ∀ᵐ k ∂volume, ∀ σ, v k σ ≠ 0 → Bounds c M F ok b k σ) :
    ∀ᵐ k ∂volume, ∀ σ, ordered u v k σ ≠ 0 → Bounds c (N+M) (E+F) ok (a+b) k σ := by
  have hp := (parts_preserving a b).quasiMeasurePreserving
  filter_upwards [hp.ae (Measure.quasiMeasurePreserving_fst.ae hu),
    hp.ae (Measure.quasiMeasurePreserving_snd.ae hv)] with k hku hkv σ hn
  have h := hku (fun i => σ (Fin.castAdd b i)) (fun h => hn (by rw [ordered, h, zero_mul]))
  have h' := hkv (fun j => σ (Fin.natAdd a j)) (fun h => hn (by rw [ordered, h, mul_zero]))
  refine ⟨by simpa only [Nat.cast_add] using add_le_add h.1 h'.1, ?_, ?_⟩
  · unfold Body.energy
    rw [Fin.sum_univ_add]
    exact add_le_add h.2.1 h'.2.1
  · exact Fin.addCases (fun j => h.2.2 j) (fun j => h'.2.2 j)

private theorem joined_bounds {a b : ℕ} {u : Sector a} {v : Sector b}
    {N M E F : ℝ} {ok : Component → ℝ → Prop}
    (hu : ∀ᵐ k ∂volume, ∀ σ, u k σ ≠ 0 → Bounds c N E ok a k σ)
    (hv : ∀ᵐ k ∂volume, ∀ σ, v k σ ≠ 0 → Bounds c M F ok b k σ) :
    ∀ᵐ k ∂volume, ∀ σ, joined u v k σ ≠ 0 → Bounds c (N+M) (E+F) ok (a+b) k σ := by
  have ho := ordered_bounds hu hv
  filter_upwards [ae_all_iff.mpr (fun π : Equiv.Perm (Fin (a+b)) =>
    (shell_perm_preserving π).quasiMeasurePreserving.ae ho)] with k hk σ hn
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin (a+b)), ordered u v (k ∘ π) (σ ∘ π) ≠ 0 := by
    by_contra! hzero
    exact hn (by simp [joined, symmetrize, hzero])
  obtain ⟨hN, hE, hLeg⟩ := hk π (σ ∘ π) hπ
  refine ⟨hN, ?_, ?_⟩
  · unfold Body.energy at *
    rwa [show (∑ j, frequency c ((k ∘ π) j)) = ∑ j, frequency c (k j) from
      Equiv.sum_comp π (fun j => frequency c (k j))] at hE
  · intro i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hLeg (π.symm i)

private theorem sector_product {a b : ℕ} {u : Sector a} {v : Sector b}
    {N M E F : ℝ} {ok : Component → ℝ → Prop}
    (hU : SymmetricSector u) (hV : SymmetricSector v)
    (hu : ∀ᵐ k ∂volume, ∀ σ, u k σ ≠ 0 → Bounds c N E ok a k σ)
    (hv : ∀ᵐ k ∂volume, ∀ σ, v k σ ≠ 0 → Bounds c M F ok b k σ) :
    ∃ y : x.H.E, Supported x (N+M) (E+F) ok y ∧
      ∀ f, Amplitude f → ⟪x.F.expVec f,y⟫_ℂ =
        sectorInner (exponentialSector f a) u * sectorInner (exponentialSector f b) v := by
  have h := valid_smul (QG.Scalar.Scattering.ordered_symmetrize (ordered_valid hU hV))
    (factorialRoot (a+b) / (factorialRoot a * factorialRoot b))
  obtain ⟨y, hy, hz⟩ := exists_singleOccupation x h
  refine ⟨y, ?_, fun f hf => ?_⟩
  · intro n
    by_cases hn : a+b=n
    · subst n
      filter_upwards [hy, joined_bounds hu hv] with k hk hs σ hne
      exact hs σ (fun he => hne ((congrFun hk σ).trans he))
    · filter_upwards [hz n hn] with k hk σ hne
      exact (hne (congrFun hk σ)).elim
  · rw [vacancyFock_coherent_single_pairing x.F hy (fun n hn => hz n (Ne.symm hn)) f hf]
    exact join_pairing hU hV hf

private def sectors (x : Realized c) : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

/-- A finite coherent sum keeps any common almost-everywhere spectral support. -/
theorem supported_sum {ι : Type} {I : Finset ι} {u : ι → x.H.E}
    {test : ∀ n, Shell n → Spins n → Prop}
    (h : ∀ i ∈ I, QG.Canonical.BodyPlacement.Supported x (u i) test) :
    QG.Canonical.BodyPlacement.Supported x (∑ i ∈ I, u i) test := by
  intro n
  have hs (i : ι) : ∀ᵐ k ∂volume, i ∈ I → ∀ σ,
      x.F.wave n (u i) k σ ≠ 0 → test n k σ := by
    by_cases hi : i ∈ I
    · exact (h i hi n).mono fun _ hk _ => hk
    · simp [hi]
  have he : ∀ᵐ k ∂volume, ∀ i ∈ I, ∀ σ, x.F.wave n (u i) k σ ≠ 0 → test n k σ :=
    (ae_all_iff.mpr fun i : I => (hs i).mono fun _ hk => hk i.property).mono
      fun _ hk i hi => hk ⟨i,hi⟩
  filter_upwards [QG.Scalar.Fields.wave_sum (sectors x) I u n, he] with k hk hK σ hn
  by_contra ht
  apply hn
  rw [show x.F.wave n (∑ i ∈ I, u i) k σ = ∑ i ∈ I, x.F.wave n (u i) k σ by
    simpa only [sectors, Finset.sum_apply] using congrFun hk σ]
  exact Finset.sum_eq_zero fun i hi => not_ne_iff.mp fun hne => ht (hK i hi σ hne)

private theorem finite_pairing {u : x.H.E} {N E : ℝ} {ok : Component → ℝ → Prop}
    (hu : Supported x N E ok u) {p : ℕ} (hp : N ≤ p) {f : Amp} (hf : Amplitude f) :
    ⟪x.F.expVec f,u⟫_ℂ =
      ∑ n ∈ Finset.range (p+1), sectorInner (exponentialSector f n) (x.F.wave n u) := by
  apply (x.F.inner (x.F.expVec f) u).unique
  refine (hasSum_sum_of_ne_finset_zero ?_).congr_fun (fun n =>
    sectorInner_congr (x.F.exponential f hf n) EventuallyEq.rfl)
  intro n hn
  have hz : x.F.wave n u =ᵐ[volume] 0 := by
    filter_upwards [hu n] with k hk
    funext σ
    exact not_ne_iff.mp fun hne => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.cast_le.mp ((hk σ hne).1.trans hp))))
  rw [sectorInner_congr EventuallyEq.rfl hz]
  simp [sectorInner]

/-- The literal Fock product of two number-bounded columns exists and adds
their number and energy caps. A common per-leg test is preserved. -/
theorem exists_product {u v : x.H.E} {N M E F : ℝ} {ok : Component → ℝ → Prop}
    (hu : Supported x N E ok u) (hv : Supported x M F ok v) :
    ∃ y : x.H.E, Supported x (N+M) (E+F) ok y ∧
      ∀ f, Amplitude f → ⟪x.F.expVec f,y⟫_ℂ = ⟪x.F.expVec f,u⟫_ℂ * ⟪x.F.expVec f,v⟫_ℂ := by
  obtain ⟨p, hp⟩ := exists_nat_ge N
  obtain ⟨q, hq⟩ := exists_nat_ge M
  choose z hZ using fun a b => sector_product (x.F.valid a u) (x.F.valid b v) (hu a) (hv b)
  refine ⟨∑ a ∈ Finset.range (p+1), ∑ b ∈ Finset.range (q+1), z a b, ?_, ?_⟩
  · exact supported_sum (fun a _ => supported_sum (fun b _ => (hZ a b).1))
  · intro f hf
    rw [finite_pairing hu hp hf, finite_pairing hv hq hf, Finset.sum_mul]
    simp only [inner_sum, Finset.mul_sum, (hZ _ _).2 _ hf]

/-- Any column with the literal exponential-vector product pairing has the
support of the product, including its additive energy and number caps. -/
theorem product_support {u v y : x.H.E} {N M E F : ℝ} {ok : Component → ℝ → Prop}
    (hu : Supported x N E ok u) (hv : Supported x M F ok v)
    (h : ∀ f, Amplitude f → ⟪x.F.expVec f,y⟫_ℂ = ⟪x.F.expVec f,u⟫_ℂ * ⟪x.F.expVec f,v⟫_ℂ) :
    Supported x (N+M) (E+F) ok y := by
  obtain ⟨z, hz, he⟩ := exists_product hu hv
  have hzy : z = y := QG.Recognition.eqByTotal (exponential_total x.F)
    (fun f => (he f f.property).trans (h f f.property).symm)
  exact hzy ▸ hz

end QG.Scalar.Microscopic.PhysicalOrderedFeedProduct
