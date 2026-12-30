import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPortLayout

/-! Recovery and support of the actual positive occupations used by the
canonical angular and sign encoding. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.PartnerPorts
open scoped Classical BigOperators

namespace QG.Scalar.Microscopic

open private PortRole portRoles allFixedRoles digitRoles portRoles_nodup roleLine
  roleLine_injective lineList_roles fixedBand from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPortLayout

private def roleMode {pairs : ℕ} (l : ℕ) (x y : Fin (2 * l + 1)) (odd : Bool)
    (σ : Equiv.Perm (Fin 3)) : PortRole pairs → QG.ScalarModel.Null.ModeIndex
  | .inr _ => monopole
  | .inl i =>
    if i.val = 0 then PartnerPorts.scalarMode l x
    else if i.val = 1 then PartnerPorts.scalarMode l y
    else if h : i.val < 5 then
      if odd then PartnerPorts.scalarMode 1 (σ ⟨i.val - 2, by omega⟩) else monopole
    else monopole

private def singletRole {pairs : ℕ} (q : Fin 3) : PortRole pairs := .inl ⟨q.val + 2, by omega⟩

private theorem roleMode_singlet {pairs : ℕ} (l : ℕ) (x y : Fin (2 * l + 1))
    (odd : Bool) (σ : Equiv.Perm (Fin 3)) (q : Fin 3) :
    roleMode l x y odd σ (singletRole (pairs := pairs) q) =
      if odd then PartnerPorts.scalarMode 1 (σ q) else monopole := by
  have h₁ : q.val + 2 ≠ 1 := by omega
  have h₅ : q.val + 2 < 5 := by omega
  simp [roleMode, singletRole, h₁, h₅]

variable {s : IdleLaw.Setting}
variable (g : PartnerPortIntegers s) {pairs code : ℕ} (hp : 0 < pairs)
  (hc : code < (codeBase s) ^ pairs)

local notation "L" => partnerPortLayout g hp hc

private def angularOccupation (l : ℕ) (x y : Fin (2 * l + 1)) : IdleLaw.Word :=
  Finsupp.single (PartnerPorts.scalarMode l x, (L).angularLines 0) 1 +
    Finsupp.single (PartnerPorts.scalarMode l y, (L).angularLines 1) 1

private def roleBin (l : ℕ) (x y : Fin (2 * l + 1)) (odd : Bool) (σ : Equiv.Perm (Fin 3))
    (r : PortRole pairs) : IdleLaw.Bin :=
  (roleMode l x y odd σ r, roleLine g hp hc r)

private theorem encode_role_sum (a : PartnerFrame.Signs) (l : ℕ) (x y : Fin (2 * l + 1))
    (σ : Equiv.Perm (Fin 3)) :
    (L).encode a (angularOccupation g hp hc l x y) σ =
      ∑ r ∈ (portRoles pairs a.2).toFinset, Finsupp.single (roleBin g hp hc l x y a.1 σ r) 1 := by
  let atom (r : PortRole pairs) : IdleLaw.Word := Finsupp.single (roleBin g hp hc l x y a.1 σ r) 1
  change _ = ∑ r ∈ (portRoles pairs a.2).toFinset, atom r
  rw [List.sum_toFinset _ (portRoles_nodup pairs a.2), portRoles, List.map_append, List.sum_append]
  have hd : ((digitRoles pairs).map atom).sum = (L).codeWord := by
    rw [digitRoles, List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map]
    rw [← List.ofFn_eq_map, List.sum_ofFn, Layout.codeWord]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [atom, roleBin, roleMode, roleLine, mono]
  rw [hd]
  have hfixed :
      (((allFixedRoles a.2).map Sum.inl).map atom).sum =
        angularOccupation g hp hc l x y + (L).singletWord a.1 σ + (L).signWord a.2 := by
    rcases a with ⟨b, d⟩
    cases b <;> cases d <;>
      simp [allFixedRoles, atom, roleBin, roleMode, roleLine, fixedBand, Layout.singletWord,
        Layout.signWord, partnerPortLayout, angularOccupation, mono, Fin.sum_univ_succ] <;> abel
  rw [hfixed]
  rfl

private theorem encode_role_read (a : PartnerFrame.Signs) (l : ℕ) (x y : Fin (2 * l + 1))
    (σ : Equiv.Perm (Fin 3)) (r : PortRole pairs) (m : QG.ScalarModel.Null.ModeIndex) :
    (L).encode a (angularOccupation g hp hc l x y) σ (m, roleLine g hp hc r) =
      if r ∈ portRoles pairs a.2 ∧ m = roleMode l x y a.1 σ r then 1 else 0 := by
  rw [encode_role_sum, Finsupp.finsetSum_apply]
  have hzero (q : PortRole pairs) (hqr : q ≠ r) :
      Finsupp.single (roleBin g hp hc l x y a.1 σ q) 1 (m, roleLine g hp hc r) = 0 := by
    rw [Finsupp.single_apply, ite_eq_right]
    intro he
    have hl := congrArg Prod.snd he
    change roleLine g hp hc q = roleLine g hp hc r at hl
    exact hqr (roleLine_injective g hp hc hl)
  by_cases hr : r ∈ portRoles pairs a.2
  · rw [Finset.sum_eq_single_of_mem r (List.mem_toFinset.mpr hr)]
    · simp [hr, roleBin, Finsupp.single_apply, eq_comm]
    · exact fun q _ hqr => hzero q hqr
  · rw [ite_eq_right (fun h => hr h.1)]
    refine Finset.sum_eq_zero fun q hq => hzero q ?_
    intro he
    subst q
    exact hr (List.mem_toFinset.mp hq)

private theorem fixedRole_mem {i : Fin 8} (hi : i.val < 5) (d : Bool) :
    (.inl i : PortRole pairs) ∈ portRoles pairs d := by
  rw [portRoles, List.mem_append]
  refine Or.inl (List.mem_map.mpr ⟨i, ?_, rfl⟩)
  fin_cases i <;> cases d <;> simp [allFixedRoles] at hi ⊢

private theorem unsplitRole_mem_iff (d : Bool) :
    (.inl (7 : Fin 8) : PortRole pairs) ∈ portRoles pairs d ↔ d = false := by
  cases d <;> simp [portRoles, allFixedRoles, digitRoles, List.mem_flatMap]

private theorem digitRole_mem (j : Fin pairs) (b d : Bool) :
    (.inr (j, b) : PortRole pairs) ∈ portRoles pairs d := by
  rw [portRoles, List.mem_append, digitRoles]
  exact Or.inr (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by cases b <;> simp⟩)

/-- At every occupied line, exactly one mode has occupation one. All
other modes at that same line have occupation zero. -/
theorem partnerEncodedWord_present (a : PartnerFrame.Signs) {ν : IdleLaw.Word}
    (hν : (L).angularWord ν) (σ : Equiv.Perm (Fin 3)) {k : ℕ} (hk : k ∈ (L).lineList a) :
    ∃ m : QG.ScalarModel.Null.ModeIndex, ∀ i,
      (L).encode a ν σ (i, k) = if i = m then 1 else 0 := by
  obtain ⟨l, _, x, y, hν⟩ := hν
  change ν = angularOccupation g hp hc l x y at hν
  subst ν
  rw [lineList_roles] at hk
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk
  exact ⟨roleMode l x y a.1 σ r, fun i => by simp [encode_role_read, hr]⟩

theorem partnerEncodedWord_absent (a : PartnerFrame.Signs) {ν : IdleLaw.Word}
    (hν : (L).angularWord ν) (σ : Equiv.Perm (Fin 3)) {k : ℕ} (hk : k ∉ (L).lineList a)
    (i : QG.ScalarModel.Null.ModeIndex) : (L).encode a ν σ (i, k) = 0 := by
  obtain ⟨l, _, x, y, hν⟩ := hν
  change ν = angularOccupation g hp hc l x y at hν
  subst ν
  rw [encode_role_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [Finsupp.single_apply, ite_eq_right]
  intro he
  apply hk
  rw [lineList_roles]
  exact List.mem_map.mpr ⟨r, List.mem_toFinset.mp hr, congrArg Prod.snd he⟩

/-- The frequency projection of the actual occupation support is the
canonical sign-specific line list. -/
theorem partnerEncodedWord_frequency_support (a : PartnerFrame.Signs) {ν : IdleLaw.Word}
    (hν : (L).angularWord ν) (σ : Equiv.Perm (Fin 3)) :
    ((L).encode a ν σ).support.image Prod.snd = ((L).lineList a).toFinset := by
  ext k
  rw [Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨⟨i, j⟩, hi, rfl⟩
    by_contra hk
    exact Finsupp.mem_support_iff.mp hi (partnerEncodedWord_absent g hp hc a hν σ hk i)
  · intro hk
    obtain ⟨m, hm⟩ := partnerEncodedWord_present g hp hc a hν σ hk
    exact ⟨(m, k), Finsupp.mem_support_iff.mpr (by simp [hm]), rfl⟩

theorem partnerEncodedWord_occupation_le_one (a : PartnerFrame.Signs) {ν : IdleLaw.Word}
    (hν : (L).angularWord ν) (σ : Equiv.Perm (Fin 3)) (i : IdleLaw.Bin) :
    (L).encode a ν σ i ≤ 1 := by
  rcases i with ⟨m, k⟩
  by_cases hk : k ∈ (L).lineList a
  · obtain ⟨j, hj⟩ := partnerEncodedWord_present g hp hc a hν σ hk
    rw [hj]
    split <;> simp
  · rw [partnerEncodedWord_absent g hp hc a hν σ hk]
    exact Nat.zero_le _

/-- Every encoded positive word has a monopole at the first line of the last code pair. -/
theorem partnerEncodedWord_top (a : PartnerFrame.Signs) {ν : IdleLaw.Word}
    (hν : (L).angularWord ν) (σ : Equiv.Perm (Fin 3)) :
    (L).encode a ν σ (monopole, (L).topLine) = 1 := by
  obtain ⟨l, _, x, y, hν⟩ := hν
  change ν = angularOccupation g hp hc l x y at hν
  subst ν
  let r : PortRole pairs := .inr ((L).topPair, true)
  change (L).encode a (angularOccupation g hp hc l x y) σ (monopole, roleLine g hp hc r) = 1
  rw [encode_role_read, ite_eq_left ⟨digitRole_mem _ _ _, rfl⟩]

theorem partnerEncodedWord_occupied_lines {μ : MeasureTheory.Measure Mat3}
    (D : PartnerFrame.Data s μ) (angle : Fin D.n → IdleLaw.Word →₀ ℂ)
    (hangle : ∀ j ν, ν ∈ (angle j).support → (L).angularWord ν)
    {ν : IdleLaw.Word} (hν : ν ∈ occupiedWords (L) D angle) {i : IdleLaw.Bin}
    (hi : i ∈ ν.support) : i.2 ∈ partnerPortLines g hp hc := by
  obtain ⟨j, _, hν⟩ := Finset.mem_biUnion.mp hν
  obtain ⟨u, hu, hν⟩ := Finset.mem_biUnion.mp hν
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hν
  apply partnerPortLayout_line_mem g hp hc j.2
  rw [← List.mem_toFinset, ← partnerEncodedWord_frequency_support g hp hc j.2 (hangle _ _ hu) σ]
  exact Finset.mem_image.mpr ⟨i, hi, rfl⟩

private theorem recover_role_mode {a b : PartnerFrame.Signs}
    {l l' : ℕ} {x y : Fin (2 * l + 1)} {x' y' : Fin (2 * l' + 1)}
    {σ τ : Equiv.Perm (Fin 3)}
    (he : (L).encode a (angularOccupation g hp hc l x y) σ =
      (L).encode b (angularOccupation g hp hc l' x' y') τ)
    (r : PortRole pairs) (ha : r ∈ portRoles pairs a.2) (hb : r ∈ portRoles pairs b.2) :
    roleMode l x y a.1 σ r = roleMode l' x' y' b.1 τ r := by
  have h := congrArg (fun w : IdleLaw.Word => w (roleMode l x y a.1 σ r, roleLine g hp hc r)) he
  rw [encode_role_read, encode_role_read, ite_eq_left ⟨ha, rfl⟩] at h
  by_contra hn
  simp [hb, hn] at h

/-- Equality of canonical positive occupations detects the angular word
and both signs. It also detects the permutation exactly in the odd
singlet sector. -/
theorem partnerEncodedWord_eq_iff (a b : PartnerFrame.Signs) {ν μ : IdleLaw.Word}
    (hν : (L).angularWord ν) (hμ : (L).angularWord μ) (σ τ : Equiv.Perm (Fin 3)) :
    (L).encode a ν σ = (L).encode b μ τ ↔ a = b ∧ ν = μ ∧ (a.1 = true → σ = τ) := by
  constructor
  · intro he
    obtain ⟨l, _, x, y, hν⟩ := hν
    obtain ⟨l', _, x', y', hμ⟩ := hμ
    change ν = angularOccupation g hp hc l x y at hν
    change μ = angularOccupation g hp hc l' x' y' at hμ
    subst ν
    subst μ
    have hleft := recover_role_mode g hp hc he (.inl 0)
      (fixedRole_mem (by decide) _) (fixedRole_mem (by decide) _)
    have hright := recover_role_mode g hp hc he (.inl 1)
      (fixedRole_mem (by decide) _) (fixedRole_mem (by decide) _)
    change PartnerPorts.scalarMode l x = PartnerPorts.scalarMode l' x' at hleft
    change PartnerPorts.scalarMode l y = PartnerPorts.scalarMode l' y' at hright
    have hang : angularOccupation g hp hc l x y = angularOccupation g hp hc l' x' y' := by
      unfold angularOccupation
      rw [hleft, hright]
    have hsinglet (q : Fin 3) := recover_role_mode g hp hc he (singletRole q)
      (fixedRole_mem (show q.val + 2 < 5 by omega) _)
      (fixedRole_mem (show q.val + 2 < 5 by omega) _)
    -- A singlet line is shared by both spatial signs. Its degree distinguishes them.
    have hdegree := congrArg QG.ScalarModel.Null.ModeIndex.degree (hsinglet 0)
    simp only [roleMode_singlet] at hdegree
    have hspatial : a.1 = b.1 := by
      cases ha : a.1 <;> cases hb : b.1 <;>
        simp [ha, hb, PartnerPorts.scalarMode, monopole] at hdegree ⊢
    -- The unsplit line is present exactly in the even particle sector.
    let r : PortRole pairs := .inl 7
    have hs := congrArg (fun w : IdleLaw.Word => w (monopole, roleLine g hp hc r)) he
    rw [encode_role_read, encode_role_read] at hs
    have hparticle : a.2 = b.2 := by
      cases ha : a.2 <;> cases hb : b.2 <;>
        simp [r, unsplitRole_mem_iff, roleMode, ha, hb] at hs ⊢
    refine ⟨Prod.ext hspatial hparticle, hang, ?_⟩
    intro hodd
    have hodd' : b.1 = true := hspatial.symm.trans hodd
    apply Equiv.ext
    intro q
    have hq := hsinglet q
    simp only [roleMode_singlet, hodd, hodd', ite_true] at hq
    exact Fin.ext (congrArg (fun m : QG.ScalarModel.Null.ModeIndex => m.component.val) hq)
  · rintro ⟨rfl, rfl, hperm⟩
    cases h : a.1
    · simp [Layout.encode, Layout.singletWord, h]
    · rw [hperm h]

end QG.Scalar.Microscopic
