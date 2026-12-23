import DiameterSLn.External.BoundedRankPrime.Escape

/-!
# [BDH21] Corollary 3.5: Ariadne's cookbook

BDH.

## Proof

BDH's construction. For every closed `S ⊆ 𝔸^ι` fix a tuple `c_S ∈ (A^k)^{m+1}` with: every `u`
whose orbit leaves `S` has `c_{S,i} · u ∉ S` for some `i` (`escTuple`; it exists by Cor 3.3 in its
uniform form `exists_escape_tuple` when `S` is a slot slice of `V`, see below). In every
`G^s`-orbit leaving `V` fix a point `x ∉ V` (BDH's "first element in the ordering"; here `pick`,
which depends on the orbit only). For `h ∈ {0, …, m}^s` and `z` set `y⁽⁰⁾ = x` and let `y⁽ʲ⁺¹⁾` be
`y⁽ʲ⁾` with slot `j` replaced by `c_{S_j, h_j} · z_j`, where `S_j` is the slice of `V` in slot `j`
through `y⁽ʲ⁾` (BDH's `V_{j}`: earlier slots are the new values, later ones those of `x`). Then
`w_h z = y⁽ˢ⁾`, and `w_h z = z` if the orbit of `z` lies in `V`.

* (2) Slot `j` of `y⁽ˢ⁾` is `c_{S_j, h_j} · z_j`, with `c_{S_j, h_j} ∈ A^k`.
* (Injectivity) `w_h z` determines the orbit of `z`, hence `x`; and `y⁽ʲ⁾` is `y⁽ˢ⁾` in the slots
  `< j` and `x` in the others, so `w_h z` and `h` determine all `S_j` and the group elements used.
  (BDH reconstruct `z₁, z₂, …` one at a time; here the slices `S_j` depend on the outputs, not on
  the `z_i`, which makes this direct.)
* (3) If `y⁽ʲ⁾ ∉ V` then the orbit of `z_j` leaves `S_j` (as `x_j = b_j z_j` and `x_j ∉ S_j`), so
  some `h_j` gives `y⁽ʲ⁺¹⁾ ∉ V`; choosing `h_0, h_1, …` in turn gives `w_h z ∉ V`.
* (Bounds) A slice `S_j` is closed with `dim S_j ≤ dim V` and `deg S_j ≤ deg V` (H2,
  `slotSlice_spec`); if `S_j ≠ 𝔸^ι` then also `dim S_j ≤ |ι| - 1`, and if `S_j = 𝔸^ι` there is
  nothing to escape from.

As in Cor 3.3 the group elements are taken from Prop 3.2 for `A⁻¹`.
-/

open scoped Pointwise

namespace BDH21

open BDH MvPolynomial

variable {L : Type} [Field L]

namespace AriadneAux

variable {ι G : Type} [Group G]

/-- `c` is an escape tuple for `S`: entries in `A^k`, and every point whose orbit leaves `S` is
moved out of `S` by some entry. -/
def IsEscTuple (ρ : LinAct G ι L) (A : Set G) (k : ℕ) (S : Set (ι → L)) (c : Fin (k + 1) → G) :
    Prop :=
  (∀ i, c i ∈ A ^ k) ∧ ∀ u : ι → L, (∃ y : G, ρ y u ∉ S) → ∃ i, ρ (c i) u ∉ S

open Classical in
/-- A chosen escape tuple for `S` (the constant `1` if there is none). -/
noncomputable def escTuple (ρ : LinAct G ι L) (A : Set G) (k : ℕ) (S : Set (ι → L)) :
    Fin (k + 1) → G :=
  if h : ∃ c, IsEscTuple ρ A k S c then h.choose else fun _ => 1

theorem escTuple_spec {ρ : LinAct G ι L} {A : Set G} {k : ℕ} {S : Set (ι → L)}
    (h : ∃ c, IsEscTuple ρ A k S c) : IsEscTuple ρ A k S (escTuple ρ A k S) := by
  rw [escTuple, dite_eq_left h]; exact h.choose_spec

theorem escTuple_mem {ρ : LinAct G ι L} {A : Set G} (hA1 : 1 ∈ A) (k : ℕ) (S : Set (ι → L))
    (i : Fin (k + 1)) : escTuple ρ A k S i ∈ A ^ k := by
  unfold escTuple
  split_ifs with h
  · exact h.choose_spec.1 i
  · exact Set.one_mem_pow hA1

variable {s : ℕ}

theorem slotAct_one (ρ : LinAct G ι L) (z : Fin s × ι → L) : slotAct ρ (fun _ => 1) z = z := by
  ext p; simp [slotAct]

theorem slotAct_slotAct (ρ : LinAct G ι L) (a b : Fin s → G) (z : Fin s × ι → L) :
    slotAct ρ b (slotAct ρ a z) = slotAct ρ (b * a) z := by
  ext p; simp [slotAct, map_mul, Module.End.mul_apply]

theorem slotAct_inv (ρ : LinAct G ι L) (a : Fin s → G) (z : Fin s × ι → L) :
    slotAct ρ a⁻¹ (slotAct ρ a z) = z := by
  rw [slotAct_slotAct, inv_mul_cancel]; exact slotAct_one ρ z

/-- The `G^s`-orbit of `z`. -/
def orb (ρ : LinAct G ι L) (z : Fin s × ι → L) : Set (Fin s × ι → L) :=
  Set.range fun a => slotAct ρ a z

theorem orb_slotAct (ρ : LinAct G ι L) (a : Fin s → G) (z : Fin s × ι → L) :
    orb ρ (slotAct ρ a z) = orb ρ z := by
  ext y
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨b * a, (slotAct_slotAct ρ a b z).symm⟩
  · rintro ⟨b, rfl⟩
    refine ⟨b * a⁻¹, ?_⟩
    simp only [slotAct_slotAct, inv_mul_cancel_right]

open Classical in
/-- A point of a set, chosen depending on the set only. -/
noncomputable def pick (T : Set (Fin s × ι → L)) : Fin s × ι → L :=
  if h : T.Nonempty then h.some else 0

/-- The intermediate points `y⁽ᵐ⁾` (see the module docstring), for the base point `x`. -/
noncomputable def pt (ρ : LinAct G ι L) (A : Set G) (k : ℕ) (V : Set (Fin s × ι → L))
    (x z : Fin s × ι → L) (h : Fin s → Fin (k + 1)) : ℕ → Fin s × ι → L
  | 0 => x
  | m + 1 => fun p => if p.1.val = m then
      ρ (escTuple ρ A k (slotSlice V p.1 (pt ρ A k V x z h m)) (h p.1)) (fun i => z (p.1, i)) p.2
      else pt ρ A k V x z h m p

variable (ρ : LinAct G ι L) (A : Set G) (k : ℕ) (V : Set (Fin s × ι → L))

/-- The group element used in slot `j`. -/
noncomputable def elt (x z : Fin s × ι → L) (h : Fin s → Fin (k + 1)) (j : Fin s) : G :=
  escTuple ρ A k (slotSlice V j (pt ρ A k V x z h j.val)) (h j)

theorem pt_apply (x z : Fin s × ι → L) (h : Fin s → Fin (k + 1)) (m : ℕ) (p : Fin s × ι) :
    pt ρ A k V x z h m p =
      if p.1.val < m then ρ (elt ρ A k V x z h p.1) (fun i => z (p.1, i)) p.2 else x p := by
  induction m with
  | zero => simp [pt]
  | succ m ih =>
    simp only [pt]
    by_cases hp : p.1.val = m
    · rw [ite_eq_left hp, ite_eq_left (by omega), elt, hp]
    · rw [ite_eq_right hp, ih]
      by_cases hlt : p.1.val < m
      · rw [ite_eq_left hlt, ite_eq_left (by omega)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega)]

theorem pt_s (x z : Fin s × ι → L) (h : Fin s → Fin (k + 1)) :
    pt ρ A k V x z h s = slotAct ρ (elt ρ A k V x z h) z := by
  ext p; rw [pt_apply, ite_eq_left p.1.2]; rfl

theorem pt_eq_pt_s (x z : Fin s × ι → L) (h : Fin s → Fin (k + 1)) (m : ℕ) :
    pt ρ A k V x z h m = fun p => if p.1.val < m then pt ρ A k V x z h s p else x p := by
  ext p
  rw [pt_apply]
  split_ifs with h1
  · rw [pt_apply, ite_eq_left (by omega)]
  · rfl

theorem pt_congr (x z : Fin s × ι → L) {h h' : Fin s → Fin (k + 1)} (m : ℕ)
    (hh : ∀ j : Fin s, j.val < m → h j = h' j) : pt ρ A k V x z h m = pt ρ A k V x z h' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext p
    simp only [pt]
    rw [ih fun j hj => hh j (by omega)]
    split_ifs with hp
    · rw [hh p.1 (by omega)]
    · rfl

/-- The cookbook. -/
noncomputable def cook (h : Fin s → Fin (k + 1)) (z : Fin s × ι → L) : Fin s × ι → L :=
  open Classical in
  if (orb ρ z \ V).Nonempty then pt ρ A k V (pick (orb ρ z \ V)) z h s else z

theorem cook_eq (h : Fin s → Fin (k + 1)) (z : Fin s × ι → L) :
    ∃ a : Fin s → G, (1 ∈ A → ∀ j, a j ∈ A ^ k) ∧ cook ρ A k V h z = slotAct ρ a z := by
  unfold cook
  split_ifs
  · exact ⟨_, fun hA1 j => escTuple_mem hA1 k _ _, pt_s ρ A k V _ z h⟩
  · exact ⟨fun _ => 1, fun hA1 _ => Set.one_mem_pow hA1, (slotAct_one ρ z).symm⟩

theorem cook_injective (h : Fin s → Fin (k + 1)) : Function.Injective (cook ρ A k V h) := by
  intro z z' hzz
  have horb : orb ρ z = orb ρ z' := by
    obtain ⟨a, -, ha⟩ := cook_eq ρ A k V h z
    obtain ⟨a', -, ha'⟩ := cook_eq ρ A k V h z'
    rw [← orb_slotAct ρ a z, ← ha, hzz, ha', orb_slotAct]
  unfold cook at hzz
  rw [← horb] at hzz
  split_ifs at hzz with hE
  · set x := pick (orb ρ z \ V)
    have hpt : ∀ m, pt ρ A k V x z h m = pt ρ A k V x z' h m := fun m => by
      rw [pt_eq_pt_s ρ A k V x z h m, pt_eq_pt_s ρ A k V x z' h m, hzz]
    have helt : elt ρ A k V x z h = elt ρ A k V x z' h := by
      funext j; simp only [elt]; rw [hpt j.val]
    rw [pt_s, pt_s, helt] at hzz
    rw [← slotAct_inv ρ (elt ρ A k V x z' h) z, hzz, slotAct_inv]
  · exact hzz

/-- Step (3): along a suitable `h` all intermediate points stay outside `V`. -/
theorem exists_pt_not_mem (hesc : ∀ (j : Fin s) (y : Fin s × ι → L),
      ∃ c, IsEscTuple ρ A k (slotSlice V j y) c)
    {x z : Fin s × ι → L} {b : Fin s → G} (hxb : x = slotAct ρ b z) (hxV : x ∉ V) :
    ∀ m ≤ s, ∃ h : Fin s → Fin (k + 1), pt ρ A k V x z h m ∉ V := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨fun _ => 0, hxV⟩
  | succ m ih =>
    intro hm
    obtain ⟨h, hh⟩ := ih (by omega)
    set j : Fin s := ⟨m, by omega⟩
    set y := pt ρ A k V x z h m
    set u : ι → L := fun i => z (j, i)
    have hyfix : (fun p : Fin s × ι => if p.1 = j then ρ (b j) u p.2 else y p) = y := by
      ext p
      split_ifs with hp
      · change _ = pt ρ A k V x z h m p
        rw [pt_apply, ite_eq_right (by rw [hp]; exact lt_irrefl m), hxb,
          show slotAct ρ b z p = ρ (b p.1) (fun i => z (p.1, i)) p.2 from rfl, hp]
      · rfl
    have hu : ρ (b j) u ∉ slotSlice V j y := by
      change (fun p : Fin s × ι => if p.1 = j then ρ (b j) u p.2 else y p) ∉ V
      rw [hyfix]; exact hh
    obtain ⟨i, hi⟩ := (escTuple_spec (hesc j y)).2 u ⟨b j, hu⟩
    refine ⟨Function.update h j i, ?_⟩
    have hcong : pt ρ A k V x z (Function.update h j i) m = y :=
      (pt_congr ρ A k V x z m fun j' hj' => by
        rw [Function.update_of_ne (fun e => by rw [e] at hj'; exact lt_irrefl m hj')]).symm
    have : pt ρ A k V x z (Function.update h j i) (m + 1) =
        fun p : Fin s × ι => if p.1 = j then
          ρ (escTuple ρ A k (slotSlice V j y) i) u p.2 else y p := by
      ext p
      simp only [pt, hcong]
      by_cases hp : p.1 = j
      · rw [ite_eq_left (by rw [hp]), ite_eq_left hp, hp, Function.update_self]
      · rw [ite_eq_right (fun e => hp (Fin.ext e)), ite_eq_right hp]
    rw [this]
    exact hi

end AriadneAux

open AriadneAux StrongEscapeAux in
/-- A proper closed subset of `𝔸^ι` has dimension `≤ |ι| - 1`. -/
theorem vdim_le_card_sub_one_of_ne_univ [IsAlgClosed L] {ι : Type} [Fintype ι]
    {S : Set (ι → L)} (hS : IsZariskiClosed S) (hne : S ≠ Set.univ) :
    vdim S ≤ ((Fintype.card ι - 1 : ℕ) : WithBot ℕ∞) := by
  rcases S.eq_empty_or_nonempty with rfl | hSn
  · rw [vdim_eq_bot_iff.2 rfl]; exact bot_le
  have hU : IsIrreducibleVariety (Set.univ : Set (ι → L)) := by
    refine ⟨isZariskiClosed_univ, ?_⟩
    have : vanishingIdeal L (Set.univ : Set (ι → L)) = ⊥ := by
      ext p
      simp only [mem_vanishingIdeal_iff, Set.mem_univ, true_implies, Submodule.mem_bot]
      constructor
      · intro h
        exact MvPolynomial.funext fun x => by simpa [aeval_eq_eval] using h x
      · rintro rfl x; simp
    rw [this]; exact Ideal.isPrime_bot
  have hlt := vdim_lt_of_ssubset hU hS (Set.subset_univ S) hne
  rw [vdim_univ] at hlt
  obtain ⟨e, -, he⟩ := exists_vdim_eq_nat hSn
  rw [he] at hlt ⊢
  have : e < Fintype.card ι := by exact_mod_cast hlt
  exact_mod_cast (by omega : e ≤ Fintype.card ι - 1)

/-- **Corollary 3.5** (BDH). Let `G` act linearly on `𝔸^ι`, `1 ∈ A`, `⟨A⟩ = G`, and `V ⊆ 𝔸^{s × ι}`
closed of degree `≤ D` with `min (dim V, |ι| - 1) ≤ d`; `m = k = escM d D`. There are `(m + 1)^s`
injective maps `w_h` (BDH's "invertible") such that (2) `w_h z ∈ (A^k)^{×s} · z` and (3) if `G^s · z
⊄ V` then `w_h z ∉ V` for some `h`. -/
theorem ariadne (hT : TextbookFacts) [IsAlgClosed L] {ι G : Type} [Fintype ι] [Group G]
    (ρ : LinAct G ι L) {A : Set G} (hA1 : 1 ∈ A) (hgen : Subgroup.closure A = ⊤) {s : ℕ}
    {V : Set (Fin s × ι → L)} (hV : IsZariskiClosed V) {d D : ℕ} (hD : 1 ≤ D)
    (hd : min (vdim V) ((Fintype.card ι - 1 : ℕ) : WithBot ℕ∞) ≤ d)
    (hdeg : varietyDegree V ≤ D) :
    ∃ w : (Fin s → Fin (escM d D + 1)) → (Fin s × ι → L) → (Fin s × ι → L),
      (∀ h, Function.Injective (w h)) ∧
      (∀ h z, ∃ a : Fin s → G, (∀ j, a j ∈ A ^ escM d D) ∧ w h z = slotAct ρ a z) ∧
      ∀ z, (∃ a : Fin s → G, slotAct ρ a z ∉ V) → ∃ h, w h z ∉ V := by
  set k := escM d D
  -- every slot slice has an escape tuple
  have hesc : ∀ (j : Fin s) (y : Fin s × ι → L),
      ∃ c, AriadneAux.IsEscTuple ρ A k (slotSlice V j y) c := by
    intro j y
    by_cases hU : slotSlice V j y = Set.univ
    · refine ⟨fun _ => 1, fun _ => Set.one_mem_pow hA1, fun u ⟨g, hg⟩ => ?_⟩
      exact absurd (hU ▸ Set.mem_univ _) hg
    obtain ⟨hcl, hdim, hdg⟩ := slotSlice_spec hT hV j y
    have hd' : vdim (slotSlice V j y) ≤ d :=
      (le_min hdim (vdim_le_card_sub_one_of_ne_univ hcl hU)).trans hd
    obtain ⟨c, hcA, hc⟩ := exists_escape_tuple hT ρ hA1 hgen hcl hD hd' (hdg.trans hdeg)
    exact ⟨c, hcA, hc⟩
  refine ⟨AriadneAux.cook ρ A k V, AriadneAux.cook_injective ρ A k V, fun h z => ?_,
    fun z ⟨a, ha⟩ => ?_⟩
  · obtain ⟨a, haA, ha⟩ := AriadneAux.cook_eq ρ A k V h z
    exact ⟨a, haA hA1, ha⟩
  · have hE : (AriadneAux.orb ρ z \ V).Nonempty := ⟨_, ⟨a, rfl⟩, ha⟩
    have hx : AriadneAux.pick (AriadneAux.orb ρ z \ V) ∈ AriadneAux.orb ρ z \ V := by
      rw [AriadneAux.pick, dite_eq_left hE]; exact hE.some_mem
    obtain ⟨⟨b, hb⟩, hxV⟩ := hx
    obtain ⟨h, hh⟩ := AriadneAux.exists_pt_not_mem ρ A k V hesc hb.symm hxV s le_rfl
    refine ⟨h, ?_⟩
    rw [AriadneAux.cook, ite_eq_left hE]
    exact hh

end BDH21
