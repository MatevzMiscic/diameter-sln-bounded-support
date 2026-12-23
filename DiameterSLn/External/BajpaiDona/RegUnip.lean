import DiameterSLn.External.BajpaiDona.Tori
import DiameterSLn.External.BajpaiDona.CentLower

/-!
# Bajpai–Dona, type A: unipotents and a regular unipotent (LP 7.8–7.10)

`k` algebraically closed of characteristic `p`, `SL = SL_N(k)`, `N = |n| ≥ 2`, `δ = N² - 1`, `Γ ≤
SL` finite with `AdIrred Γ`, `q = qOf n Γ`. The input D3 (`TorD3Hyp` of `Tori.lean`) is discharged
by `card_centralizer_ge` of `CentLower.lean`, so no D3 hypothesis remains. The hypotheses are R2
(`(N! + 2) C_* C_tup < q`, for L7.2–L7.4) and, for L7.6, R3 (`C_*² < q`).

## Main results

* **Jordan decomposition** in a group (`ruIsP p g`: `g` is a `p`-element, `ruIsP' p g`: a
  `p'`-element): `ru_exists_jordan` (`g = g^a g^b`, `g^a` a `p'`-element, `g^b` a `p`-element) and
  `ru_jordan_unique` (uniqueness among commuting factorisations); hence
  `ru_card_eq_sum_jordan`: `|H| = ∑_{s ∈ H p'} #{u ∈ H ∩ C(s) : u a p-element}` for finite `H`.
* `ru_isNilpotent_iff`: in characteristic `p`, `u - 1` is nilpotent iff `u` is a `p`-element.
* `ru_eq_one_of_mem_torusSub`: a `p`-element of a torus `c T c⁻¹` is `1`; so the elements of a
  maximal toric subgroup are `p'`-elements (`ru_isP'_of_mem_torFinset`).
* **L7.5 (LP 7.8)** `card_unip_eq_card_torFinset`: for toric `Λ ⊆ Γ`,
  `#{u ∈ Γ_Λ : u unipotent} = #Tor_Λ`.
* **L7.6 (LP 7.9, 7.10)** `exists_regUnip_mem`: `Γ` contains a regular unipotent element,
  `(u - 1)^N = 0 ≠ (u - 1)^(N-1)`.
-/

open Matrix BDH

set_option linter.unusedSectionVars false

namespace Cited.BajpaiDona

/-! ### Jordan decomposition in a group -/

section RuJordan

variable {G : Type*} [Group G] (p : ℕ)

/-- `g` is a `p`-element: `g ^ (p ^ e) = 1` for some `e`. -/
def ruIsP (g : G) : Prop := ∃ e : ℕ, g ^ (p ^ e) = 1

/-- `g` is a `p'`-element: `g ^ m = 1` for some `m` coprime to `p`. -/
def ruIsP' (g : G) : Prop := ∃ m : ℕ, m.Coprime p ∧ g ^ m = 1

variable {p}

/-- **Jordan decomposition, existence.** An element of finite order is the product of a
`p'`-element and a `p`-element, both powers of it. -/
theorem ru_exists_jordan [hp : Fact p.Prime] {g : G} (hg : IsOfFinOrder g) :
    ∃ a b : ℕ, ruIsP' p (g ^ a) ∧ ruIsP p (g ^ b) ∧ g ^ a * g ^ b = g := by
  have hN : 0 < orderOf g := hg.orderOf_pos
  obtain ⟨e, m, hpm, hNm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' p hp.out.ne_one
  have hmp : m.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hpm).symm
  have hcop : Nat.Coprime (p ^ e) m := (hmp.symm).pow_left e
  obtain ⟨x, hx0, hx1⟩ := Nat.chineseRemainder hcop 0 1
  obtain ⟨y, hy1, hy0⟩ := Nat.chineseRemainder hcop 1 0
  refine ⟨x, y, ⟨m, hmp, ?_⟩, ⟨e, ?_⟩, ?_⟩
  · rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hNm]
    exact Nat.mul_dvd_mul_right ((Nat.modEq_zero_iff_dvd).1 hx0) m
  · rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hNm, mul_comm (p ^ e) m]
    exact Nat.mul_dvd_mul_right ((Nat.modEq_zero_iff_dvd).1 hy0) _
  · rw [← pow_add]
    conv_rhs => rw [← pow_one g]
    rw [pow_eq_pow_iff_modEq, hNm]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).1
      ⟨by simpa using hx0.add hy1, by simpa using hx1.add hy0⟩

/-- **Jordan decomposition, uniqueness (core).** -/
theorem ru_eq_of_commute {s u s' u' : G} (h : s * u = s' * u') (h1 : Commute s s')
    (h2 : Commute u u') (hs : ruIsP' p s) (hu : ruIsP p u) (hs' : ruIsP' p s')
    (hu' : ruIsP p u') : s = s' := by
  obtain ⟨m, hm, hsm⟩ := hs
  obtain ⟨m', hm', hsm'⟩ := hs'
  obtain ⟨e, hue⟩ := hu
  obtain ⟨e', hue'⟩ := hu'
  have hx : s'⁻¹ * s = u' * u⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, h, inv_mul_cancel_left]
  have a1 : s ^ (m * m') = 1 := by rw [pow_mul, hsm, one_pow]
  have a2 : s' ^ (m * m') = 1 := by rw [mul_comm, pow_mul, hsm', one_pow]
  have b1 : u ^ (p ^ (e + e')) = 1 := by rw [pow_add, pow_mul, hue, one_pow]
  have b2 : u' ^ (p ^ (e + e')) = 1 := by rw [pow_add, mul_comm, pow_mul, hue', one_pow]
  have c1 : (s'⁻¹ * s) ^ (m * m') = 1 := by
    rw [(h1.symm.inv_left).mul_pow, inv_pow, a1, a2, inv_one, one_mul]
  have c2 : (s'⁻¹ * s) ^ (p ^ (e + e')) = 1 := by
    rw [hx, (h2.symm.inv_right).mul_pow, inv_pow, b1, b2, inv_one, one_mul]
  have hcop : (m * m').Coprime (p ^ (e + e')) :=
    Nat.Coprime.pow_right _ (Nat.coprime_mul_iff_left.2 ⟨hm, hm'⟩)
  have := pow_gcd_eq_one.2 ⟨c1, c2⟩
  rw [Nat.Coprime.gcd_eq_one hcop, pow_one, inv_mul_eq_one] at this
  exact this.symm

/-- **Jordan decomposition, uniqueness.** Two commuting factorisations (`p'`-element times
`p`-element) of the same element of finite order coincide. -/
theorem ru_jordan_unique [Fact p.Prime] {s u s' u' : G} (hsu : Commute s u)
    (hsu' : Commute s' u') (h : s * u = s' * u') (hfin : IsOfFinOrder (s * u))
    (hs : ruIsP' p s) (hu : ruIsP p u) (hs' : ruIsP' p s') (hu' : ruIsP p u') :
    s = s' ∧ u = u' := by
  obtain ⟨a, b, ha, hb, hab⟩ := ru_exists_jordan (p := p) hfin
  set g := s * u with hg
  have hsg : Commute s g := (Commute.refl s).mul_right hsu
  have hug : Commute u g := hsu.symm.mul_right (Commute.refl u)
  have hsg' : Commute s' g := by rw [h]; exact (Commute.refl s').mul_right hsu'
  have hug' : Commute u' g := by rw [h]; exact hsu'.symm.mul_right (Commute.refl u')
  have e1 : s = g ^ a :=
    ru_eq_of_commute (hab.trans hg).symm (hsg.pow_right a) (hug.pow_right b) hs hu ha hb
  have e2 : s' = g ^ a :=
    ru_eq_of_commute (hab.trans (hg.trans h)).symm (hsg'.pow_right a) (hug'.pow_right b) hs' hu'
      ha hb
  have hss : s = s' := e1.trans e2.symm
  refine ⟨hss, mul_left_cancel (a := s) ?_⟩
  rw [← hg, h, hss]

theorem ru_isOfFinOrder {H : Subgroup G} (hH : (H : Set G).Finite) {x : G} (hx : x ∈ H) :
    IsOfFinOrder x := by
  have : Finite H := hH.to_subtype
  have h1 : (⟨x, hx⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card H, Nat.card_pos, ?_⟩
  have h2 := congrArg Subtype.val h1
  simp only [SubgroupClass.coe_pow, OneMemClass.coe_one] at h2
  exact h2

open Classical in
/-- **The Jordan count.** For a finite subgroup `H`:
`|H| = ∑_{s ∈ H, p'} #{u ∈ H : u a p-element commuting with s}`. -/
theorem ru_card_eq_sum_jordan [Fact p.Prime] (H : Subgroup G) (hH : (H : Set G).Finite) :
    hH.toFinset.card = ∑ s ∈ hH.toFinset.filter (ruIsP' p),
      (hH.toFinset.filter fun u => ruIsP p u ∧ Commute s u).card := by
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_nbij (fun x => x.1 * x.2) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_filter, Set.mem_ofPred_eq,
      Set.Finite.mem_toFinset, SetLike.mem_coe] at hx
    simp only [SetLike.mem_coe, Set.Finite.coe_toFinset]
    exact H.mul_mem hx.1.1 hx.2.1
  · intro x hx y hy hxy
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_filter, Set.mem_ofPred_eq,
      Set.Finite.mem_toFinset, SetLike.mem_coe] at hx hy
    have hfin : IsOfFinOrder (x.1 * x.2) := ru_isOfFinOrder hH (H.mul_mem hx.1.1 hx.2.1)
    obtain ⟨h1, h2⟩ := ru_jordan_unique hx.2.2.2 hy.2.2.2 hxy hfin hx.1.2 hx.2.2.1 hy.1.2
      hy.2.2.1
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro g hg
    simp only [SetLike.mem_coe, Set.Finite.coe_toFinset] at hg
    obtain ⟨a, b, ha, hb, hab⟩ := ru_exists_jordan (p := p) (ru_isOfFinOrder hH hg)
    refine ⟨⟨g ^ a, g ^ b⟩, ?_, hab⟩
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_filter, Set.mem_ofPred_eq,
      Set.Finite.mem_toFinset, SetLike.mem_coe]
    exact ⟨⟨H.pow_mem hg a, ha⟩, H.pow_mem hg b, hb, Commute.pow_pow_self g a b⟩

end RuJordan

/-! ### Unipotent = `p`-element; `p`-elements of a torus -/

section RuSL

variable {k : Type} [Field k] {n : Type} [Fintype n] [DecidableEq n]
  {p : ℕ} [hp : Fact p.Prime] [CharP k p]

local notation "SL" => Matrix.SpecialLinearGroup n k

/-- In characteristic `p`, `u ∈ SL_N(k)` is unipotent (`u - 1` nilpotent) iff it is a
`p`-element. -/
theorem ru_isNilpotent_iff [Nonempty n] {u : SL} :
    IsNilpotent ((u : Matrix n n k) - 1) ↔ ruIsP p u := by
  have key : ∀ e : ℕ, ((u ^ p ^ e : SL) : Matrix n n k) - 1 = ((u : Matrix n n k) - 1) ^ p ^ e := by
    intro e
    rw [sub_pow_char_pow_of_commute p e (Commute.one_right _), one_pow,
      Matrix.SpecialLinearGroup.coe_pow]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h1 : ((u ^ p ^ m : SL) : Matrix n n k) = 1 := by
      rw [← sub_eq_zero, key]
      exact pow_eq_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le hm
    exact Subtype.ext h1
  · rintro ⟨e, he⟩
    refine ⟨p ^ e, ?_⟩
    rw [← key, he]
    simp

theorem ru_conjM_pow (c : (Matrix n n k)ˣ) (x : Matrix n n k) (m : ℕ) :
    conjM c (x ^ m) = conjM c x ^ m := by
  induction m with
  | zero => simp [conjM_one]
  | succ m ih => rw [pow_succ, conjM_mul, ih, pow_succ]

/-- A `p`-element of a torus `c T c⁻¹` is `1`. -/
theorem ru_eq_one_of_mem_torusSub {c : (Matrix n n k)ˣ} {x : SL} (hx : x ∈ torusSub c)
    (hp' : ruIsP p x) : x = 1 := by
  obtain ⟨e, he⟩ := hp'
  have hd := (mem_torusSub_iff c x).1 hx
  set D := conjM c x.val with hD
  have h1 : D ^ p ^ e = 1 := by
    rw [hD, ← ru_conjM_pow, ← Matrix.SpecialLinearGroup.coe_pow, he]
    exact conjM_one c
  have hdiag : D = diagonal D.diag := hd.diagonal_diag.symm
  have hent : ∀ i, D.diag i = 1 := by
    intro i
    have h2 : (D ^ p ^ e) i i = 1 := by rw [h1]; exact one_apply_eq i
    rw [hdiag, diagonal_pow, diagonal_apply_eq] at h2
    have h3 : (D.diag i - 1) ^ p ^ e = 0 := by
      rw [sub_pow_char_pow, Pi.pow_apply] at *
      rw [h2, one_pow, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.1 h3)
  have hD1 : D = conjM c 1 := by
    rw [conjM_one, hdiag]
    ext i j
    rw [diagonal_apply, one_apply]
    split_ifs
    · exact hent i
    · rfl
  exact Subtype.ext (conjM_injective c hD1)

end RuSL

/-! ### L7.5 -/

section L75

variable {k : Type} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]

local notation "SL" => Matrix.SpecialLinearGroup n k

/-- D3 (`TorD3Hyp`) from `CentLower.lean`. -/
theorem ru_torD3 (hn : 2 ≤ Fintype.card n) (Γ : Subgroup SL) [Finite Γ]
    (hΓ : AdIrred (Γ : Set SL)) : TorD3Hyp k n Γ :=
  fun {_} hr1 hr xs hxs d hd => card_centralizer_ge hn Γ hΓ hr1 hr xs hxs d hd

/-- The elements of a maximal toric subgroup of `Γ_Λ` are `p'`-elements. -/
theorem ru_isP'_of_mem_torFinset {p : ℕ} [Fact p.Prime] [CharP k p] (Γ : Subgroup SL) [Finite Γ]
    {Λ : Set SL} {Θ : Subgroup SL}
    (hΘ : Θ ∈ torFinset Γ Λ) {x : SL} (hx : x ∈ Θ) : ruIsP' p x := by
  have hΘm := mem_torFinset.1 hΘ
  obtain ⟨c, hc⟩ := isToric_iff.1 hΘm.2.1
  have hfin : (Θ : Set SL).Finite :=
    (Set.toFinite (Γ : Set SL)).subset fun y hy => (hΘm.1 hy).1
  obtain ⟨a, b, ha, hb, hab⟩ := ru_exists_jordan (p := p) (ru_isOfFinOrder hfin hx)
  have h1 : x ^ b = 1 := ru_eq_one_of_mem_torusSub (hc (Θ.pow_mem hx b)) hb
  rw [h1, mul_one] at hab
  rwa [hab] at ha

theorem ru_mem_centralizer_insert {s g : SL} {Λ : Set SL} :
    g ∈ Subgroup.centralizer (insert s Λ) ↔ Commute s g ∧ g ∈ Subgroup.centralizer Λ := by
  simp only [Subgroup.mem_centralizer_iff, Set.forall_mem_insert]
  rfl

/-- **L7.5 (LP 7.8).** Under the hypotheses of L7.2 (`Γ` finite, `AdIrred`, R2), for every toric
`Λ ⊆ Γ`: the unipotent elements of `Γ_Λ = Γ ∩ C(Λ)` are as many as the maximal toric subgroups
of `Γ_Λ`. -/
theorem card_unip_eq_card_torFinset {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hn : 2 ≤ Fintype.card n) (Γ : Subgroup SL) [Finite Γ]
    (hΓ : AdIrred (Γ : Set SL))
    (hq : (((Fintype.card n).factorial + 2 : ℕ) : ℝ) * Cstar (Fintype.card n) *
      CtupN (Fintype.card n) < qOf n Γ)
    {Λ : Set SL} (hΛΓ : Λ ⊆ Γ) (hΛ : IsToric Λ) :
    {u : SL | u ∈ Γ ⊓ Subgroup.centralizer Λ ∧ IsNilpotent ((u : Matrix n n k) - 1)}.ncard =
      (torFinset Γ Λ).card := by
  classical
  have hne : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  have hD3 : TorD3Hyp k n Γ := ru_torD3 hn Γ hΓ
  induction hM : Nat.card ↥(Γ ⊓ Subgroup.centralizer Λ) using Nat.strong_induction_on
    generalizing Λ with
  | _ M ih =>
  set G := Γ ⊓ Subgroup.centralizer Λ with hGdef
  have hGfin : (G : Set SL).Finite := (Set.toFinite (Γ : Set SL)).subset fun x hx => hx.1
  have : Finite G := hGfin.to_subtype
  set Gs := hGfin.toFinset with hGs
  set Tor := torFinset Γ Λ with hTor
  set P' := Gs.filter (ruIsP' p) with hP'
  set cen : SL → Prop := fun z => ∀ g ∈ Gs, Commute z g with hcen
  set Zp := P'.filter cen with hZp
  set Q := P'.filter (fun s => ¬ cen s) with hQ
  set Un := Gs.filter (ruIsP p) with hUn
  have hcardG : Nat.card G = Gs.card := by
    rw [show Nat.card ↥G = (G : Set SL).ncard from Nat.card_coe_set_eq (G : Set SL),
      ← Set.ncard_coe_finset, hGs, Set.Finite.coe_toFinset]
  -- the unipotent count as a finset
  have hUnip : {u : SL | u ∈ G ∧ IsNilpotent ((u : Matrix n n k) - 1)}.ncard = Un.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp [Un, Gs, ru_isNilpotent_iff (p := p)]
  -- (1) the Jordan count
  have h1 := ru_card_eq_sum_jordan (p := p) G hGfin
  rw [← Finset.sum_filter_add_sum_filter_not P' cen] at h1
  -- (2) central `s`
  have h2 : ∑ s ∈ Zp, (Gs.filter fun u => ruIsP p u ∧ Commute s u).card = Zp.card * Un.card := by
    rw [Finset.sum_const_nat]
    intro s hs
    congr 1
    refine Finset.filter_congr fun u hu => ?_
    exact ⟨fun h => h.1, fun h => ⟨h, (Finset.mem_filter.1 hs).2 u hu⟩⟩
  -- (3) non-central `s`: induction hypothesis and `Tor_{Λ ∪ {s}}`
  have h3 : ∀ s ∈ Q, (Gs.filter fun u => ruIsP p u ∧ Commute s u).card =
      (Tor.filter fun Θ => s ∈ Θ).card := by
    intro s hs
    obtain ⟨hsP, hsc⟩ := Finset.mem_filter.1 hs
    obtain ⟨hsG, hsp⟩ := Finset.mem_filter.1 hsP
    have hsG' : s ∈ G := by simpa [Gs] using hsG
    obtain ⟨m, hm, hsm⟩ := hsp
    have hmk : (m : k) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff k p]
      exact (Nat.Prime.coprime_iff_not_dvd hp.out).1 (Nat.Coprime.symm hm)
    have hins : IsToric (insert s Λ) := by
      rw [Set.insert_eq]
      refine IsToric.union (isToric_of_pow (by simp) (by simpa using ⟨m, hmk, hsm⟩)) hΛ ?_
      intro x hx y hy
      rw [Set.mem_singleton_iff.1 hx]
      exact (Subgroup.mem_centralizer_iff.1 hsG'.2 y hy).symm
    have hinsΓ : insert s Λ ⊆ Γ := Set.insert_subset hsG'.1 hΛΓ
    have hlt : Nat.card ↥(Γ ⊓ Subgroup.centralizer (insert s Λ)) < M := by
      rw [← hM]
      refine Subgroup.card_lt_of_lt (lt_of_le_of_ne ?_ ?_)
      · exact inf_le_inf_left _ (Subgroup.centralizer_le (Set.subset_insert s Λ))
      · intro heq
        apply hsc
        intro g hg
        have hgG : g ∈ G := by simpa [Gs] using hg
        rw [← heq] at hgG
        exact (ru_mem_centralizer_insert.1 hgG.2).1
    have hih := ih _ hlt hinsΓ hins rfl
    have hL : (Gs.filter fun u => ruIsP p u ∧ Commute s u).card =
        {u : SL | u ∈ Γ ⊓ Subgroup.centralizer (insert s Λ) ∧
          IsNilpotent ((u : Matrix n n k) - 1)}.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext u
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Gs, Set.Finite.mem_toFinset,
        SetLike.mem_coe, Subgroup.mem_inf, ru_mem_centralizer_insert,
        ru_isNilpotent_iff (p := p), G]
      tauto
    have hR : torFinset Γ (insert s Λ) = Tor.filter fun Θ => s ∈ Θ := by
      ext Θ
      rw [Finset.mem_filter, mem_torFinset, mem_torFinset,
        isMaxToric_insert_iff hn Γ hΓ hD3 hq hΛΓ hsG'.1 hins]
    rw [hL, hih, hR]
  rw [h2, Finset.sum_congr rfl h3] at h1
  -- (4) swap the sum
  have h4 : ∑ s ∈ Q, (Tor.filter fun Θ => s ∈ Θ).card =
      ∑ Θ ∈ Tor, (Q.filter fun s => s ∈ Θ).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  -- (5) each `Θ`: `|Θ| = #(Q ∩ Θ) + |Z_{p'}|`
  have h5 : ∀ Θ ∈ Tor, (Q.filter fun s => s ∈ Θ).card + Zp.card = Nat.card Θ := by
    intro Θ hΘ
    have hΘm := mem_torFinset.1 hΘ
    obtain ⟨-, γ, hγ, -, -, hΘγ⟩ := hΘm.spec hn Γ hΓ hD3 hq hΛΓ hΛ
    have hZΘ : ∀ z ∈ Zp, z ∈ Θ := by
      intro z hz
      obtain ⟨hzP, hzc⟩ := Finset.mem_filter.1 hz
      have hzG : z ∈ G := by simpa [Gs] using (Finset.mem_filter.1 hzP).1
      have hγG : γ ∈ G := hΘm.1 hγ
      rw [hΘγ]
      exact ⟨hzG, Subgroup.mem_centralizer_singleton_iff.2
        (hzc γ (by simpa [Gs] using hγG))⟩
    have hΘcard : Nat.card Θ = (P'.filter fun s => s ∈ Θ).card := by
      rw [show Nat.card ↥Θ = (Θ : Set SL).ncard from Nat.card_coe_set_eq (Θ : Set SL),
        ← Set.ncard_coe_finset]
      congr 1
      ext x
      rw [Finset.mem_coe, Finset.mem_filter, hP', Finset.mem_filter, hGs,
        Set.Finite.mem_toFinset, SetLike.mem_coe]
      exact ⟨fun hx => ⟨⟨hΘm.1 hx, ru_isP'_of_mem_torFinset Γ hΘ hx⟩, hx⟩, fun hx => hx.2⟩
    rw [hΘcard, ← Finset.card_filter_add_card_filter_not (s := P'.filter fun s => s ∈ Θ) cen,
      add_comm]
    congr 1
    · congr 1
      ext x
      simp only [hZp, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, hZΘ x (Finset.mem_filter.2 ⟨h1, h2⟩)⟩, h2⟩
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, h2⟩
    · congr 1
      ext x
      simp only [hQ, Finset.mem_filter]
      tauto
  have h6 := sum_card_torFinset hn Γ hΓ hD3 hq hΛΓ hΛ
  rw [← Finset.sum_congr rfl h5, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    ← hGdef, hcardG] at h6
  rw [h4] at h1
  change Gs.card = _ at h1
  -- (6) cancel `|Z_{p'}| ≥ 1`
  have hZpos : 0 < Zp.card := by
    refine Finset.card_pos.2 ⟨1, ?_⟩
    simp only [Zp, P', Gs, Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe]
    exact ⟨⟨G.one_mem, 1, Nat.coprime_one_left p, one_pow 1⟩, fun g _ => Commute.one_left g⟩
  rw [hUnip]
  have : Zp.card * Un.card = Zp.card * Tor.card := by linarith
  exact Nat.eq_of_mul_eq_mul_left hZpos this

end L75

/-! ### L7.6 -/

section L76

variable {k : Type} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]

local notation "SL" => Matrix.SpecialLinearGroup n k

theorem ru_pow_card_eq_zero {M : Matrix n n k} (h : IsNilpotent M) : M ^ Fintype.card n = 0 := by
  have h1 : M.charpoly - Polynomial.X ^ Fintype.card n = 0 :=
    (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
  have h2 := Matrix.aeval_self_charpoly M
  rw [sub_eq_zero.1 h1] at h2
  simpa using h2

/-- **L7.6 (LP 7.9, 7.10).** Let `Γ ≤ SL_N(k)` be finite with `AdIrred`, `k` algebraically
closed of characteristic `p`, and assume R2 (`(N! + 2) C_* C_tup < q`) and R3 (`C_*² < q`). Then
`Γ` contains a regular unipotent element: `(u - 1)^N = 0` and `(u - 1)^(N-1) ≠ 0`. -/
theorem exists_regUnip_mem (hn : 2 ≤ Fintype.card n) {p : ℕ} [Fact p.Prime] [CharP k p]
    (Γ : Subgroup SL) [Finite Γ] (hΓ : AdIrred (Γ : Set SL))
    (hq2 : (((Fintype.card n).factorial + 2 : ℕ) : ℝ) * Cstar (Fintype.card n) *
      CtupN (Fintype.card n) < qOf n Γ)
    (hq3 : ((Cstar (Fintype.card n) ^ 2 : ℕ) : ℝ) < qOf n Γ) :
    ∃ u ∈ Γ, ((u : Matrix n n k) - 1) ^ Fintype.card n = 0 ∧
      ((u : Matrix n n k) - 1) ^ (Fintype.card n - 1) ≠ 0 := by
  classical
  set N := Fintype.card n with hNdef
  have hD3 : TorD3Hyp k n Γ := ru_torD3 hn Γ hΓ
  have hC0 : Γ ⊓ Subgroup.centralizer (∅ : Set SL) = Γ := by
    ext x; simp [Subgroup.mem_centralizer_iff]
  have hΛ : IsToric (∅ : Set SL) := ⟨by simp, by simp⟩
  have h75 := card_unip_eq_card_torFinset (p := p) hn Γ hΓ hq2 (Set.empty_subset _) hΛ
  have h77 := sum_card_torFinset hn Γ hΓ hD3 hq2 (Set.empty_subset _) hΛ
  rw [hC0] at h75 h77
  set Tor := torFinset Γ (∅ : Set SL)
  set q := qOf n Γ
  set C := (Cstar N : ℝ)
  have hq0 : 0 < q := lt_of_le_of_lt (by positivity) hq3
  -- lower bound: `q^δ ≤ #Tor · C_* q^(N-1)`
  have hlow : q ^ slDim n ≤ (Tor.card : ℝ) * (C * q ^ (N - 1)) := by
    rw [qOf_pow_slDim hn, ← h77]
    push_cast
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun Θ hΘ => ?_
    have hΘm := mem_torFinset.1 hΘ
    exact card_le_of_isToric hn Γ hΓ (hΘm.1.trans inf_le_left) hΘm.2.1
  by_contra hno
  push Not at hno
  -- every unipotent is non-regular
  set NR := ptsIn k (Γ : Set SL) (unipVar n k (N - 1))
  have hsub : {u : SL | u ∈ Γ ∧ IsNilpotent ((u : Matrix n n k) - 1)} ⊆ NR := by
    intro u hu
    refine ⟨hu.1, ?_⟩
    simp only [slPt, slMap_self_apply, unipVar, Set.mem_ofPred_eq, toMat_matPt]
    exact ⟨u.2, hno u hu.1 (ru_pow_card_eq_zero hu.2)⟩
  have hNRfin : NR.Finite := (Set.toFinite (Γ : Set SL)).subset fun g hg => hg.1
  have hle : (Tor.card : ℝ) ≤ NR.ncard := by
    rw [← h75]; exact_mod_cast Set.ncard_le_ncard hsub hNRfin
  have hup : (NR.ncard : ℝ) ≤ C * q ^ (slDim n - N) :=
    ncard_ptsIn_le_Cstar hn Γ hΓ (isZariskiClosed_unipVar _) (unipVar_subset_SLvar n k _)
      (vdim_unipVar_pred_le (by omega)) (Nat.sub_le _ _)
      (varietyDegree_unipVar_le_Dstar (by omega) (Nat.sub_le _ _))
  -- combine: `q^δ ≤ C_*² q^(δ-1) < q^δ`
  have hδ : slDim n = (slDim n - N) + (N - 1) + 1 := by
    have h4 : N + 1 ≤ N ^ 2 := by nlinarith
    have hsl : slDim n = N ^ 2 - 1 := rfl
    rw [hsl]; omega
  have hC : (0 : ℝ) ≤ C := by positivity
  have hqp : 0 < q ^ (slDim n - N) * q ^ (N - 1) := by positivity
  have hq3' : C ^ 2 < q := by simpa [C] using hq3
  have key : q ^ slDim n ≤ C ^ 2 * (q ^ (slDim n - N) * q ^ (N - 1)) := by
    calc q ^ slDim n ≤ (Tor.card : ℝ) * (C * q ^ (N - 1)) := hlow
      _ ≤ (C * q ^ (slDim n - N)) * (C * q ^ (N - 1)) := by
          gcongr
          exact hle.trans hup
      _ = C ^ 2 * (q ^ (slDim n - N) * q ^ (N - 1)) := by ring
  have hqA : q ^ slDim n = q ^ (slDim n - N) * q ^ (N - 1) * q := by
    rw [← pow_add, ← pow_succ, ← hδ]
  rw [hqA] at key
  nlinarith [mul_lt_mul_of_pos_right hq3' hqp]
end L76

end Cited.BajpaiDona
