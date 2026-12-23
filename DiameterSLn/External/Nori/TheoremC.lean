import DiameterSLn.External.Statements.Nori
import DiameterSLn.External.Nori.CoprimeLift
import Mathlib.GroupTheory.Sylow

/-!
# `NoriThmC`: Theorem C of Nori

Let `p > N`, `H ≤ GL_N(F_p)` and `P` a Sylow `p`-subgroup of `H`. Since `p > N`, every nontrivial
element of `P` has order `p`, so `P ≤ H⁺`, and `H = N_H(P) H⁺` by the Frattini argument. By
Schur–Zassenhaus `N_H(P) = P ⋊ K` with `K` of order prime to `p`, so `H = K H⁺`. Jordan's theorem
holds for `K` with the constant `J(N)`, because `K` lifts to characteristic zero
(`Cited.exists_normal_abelian_of_coprime`).
-/

open Matrix

namespace Cited

/-- Frattini and Schur–Zassenhaus: if a normal subgroup `N` contains a Sylow `p`-subgroup of `G`,
then `G = C N` for some `C` of order prime to `p`. -/
theorem exists_coprime_sup_eq_top {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (N : Subgroup G) [N.Normal] (P : Sylow p G) (hP : (P : Subgroup G) ≤ N) :
    ∃ C : Subgroup G, ¬ p ∣ Nat.card C ∧ C ⊔ N = ⊤ := by
  have hF := Sylow.normalizer_sup_eq_top' P hP
  set M : Subgroup G := Subgroup.normalizer (P : Subgroup G) with hM
  have hPM : (P : Subgroup G) ≤ M := Subgroup.le_normalizer
  let Q : Subgroup M := (P : Subgroup G).subgroupOf M
  have hQ : Q.Normal := Subgroup.normal_in_normalizer
  have hidx : ¬ p ∣ Q.index := fun h =>
    P.not_dvd_index (h.trans (Subgroup.relIndex_dvd_index_of_le hPM))
  have hcard : Nat.card Q = Nat.card P := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPM).toEquiv
  have hcop : (Nat.card Q).Coprime Q.index := by
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 P.2
    rw [hcard, hm]
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hidx).pow_left m
  obtain ⟨C, hC⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  refine ⟨C.map M.subtype, ?_, ?_⟩
  · rwa [Subgroup.card_map_of_injective M.subtype_injective, ← hC.symm.index_eq_card]
  · have h1 : M ≤ C.map M.subtype ⊔ N := by
      have h2 := congrArg (Subgroup.map M.subtype) hC.sup_eq_top
      rw [Subgroup.map_sup, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h2
      refine h2.ge.trans (sup_le (le_trans ?_ le_sup_right) le_sup_left)
      exact (Subgroup.map_subgroupOf_eq_of_le hPM).le.trans hP
    exact top_le_iff.1 (hF ▸ sup_le h1 le_sup_right)

/-- If `G = C N` with `N` normal and `Λ` is normal in `C`, then `Λ N` is normal in `G`, of index at
most `|C : Λ|`. -/
theorem normal_sup_and_index_le {G : Type*} [Group G] [Finite G] {C N : Subgroup G} [N.Normal]
    (h : C ⊔ N = ⊤) (Λ : Subgroup C) (hΛ : Λ.Normal) :
    (Λ.map C.subtype ⊔ N).Normal ∧ (Λ.map C.subtype ⊔ N).index ≤ Λ.index := by
  let q : C →* G ⧸ N := (QuotientGroup.mk' N).comp C.subtype
  have hmk := QuotientGroup.mk'_surjective N
  have hq : Function.Surjective q := by
    rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, Subgroup.range_subtype]
    have h1 := congrArg (Subgroup.map (QuotientGroup.mk' N)) h
    rwa [Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq,
      Subgroup.map_top_of_surjective _ hmk] at h1
  have heq : Λ.map C.subtype ⊔ N = (Λ.map q).comap (QuotientGroup.mk' N) := by
    rw [← Subgroup.map_map, QuotientGroup.comap_map_mk', sup_comm]
  rw [heq]
  refine ⟨(hΛ.map q hq).comap _, ?_⟩
  rw [Subgroup.index_comap_of_surjective _ hmk]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (Λ.index_map_dvd hq)

theorem plus_subgroupOf_normal {G : Type*} [Group G] (p : ℕ) (H : Subgroup G) :
    ((H.plus p).subgroupOf H).Normal := by
  refine ⟨fun x hx g => ?_⟩
  have h : H.plus p ≤ (H.plus p).comap (MulAut.conj (g : G)).toMonoidHom := by
    refine (Subgroup.closure_le _).2 fun y hy => Subgroup.subset_closure ⟨?_, ?_⟩
    · exact H.mul_mem (H.mul_mem g.2 hy.1) (H.inv_mem g.2)
    · exact ((MulAut.conj (g : G)).orderOf_eq y).trans hy.2
  exact h hx

/-- A nilpotent `N × N` matrix over a field satisfies `A ^ N = 0`. -/
theorem pow_card_eq_zero_of_isNilpotent {n : Type} [Fintype n] [DecidableEq n] {F : Type*} [Field F]
    {A : Matrix n n F} (hA : IsNilpotent A) : A ^ Fintype.card n = 0 := by
  have h := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA).eq_zero
  have h1 := Matrix.aeval_self_charpoly A
  rwa [sub_eq_zero.1 h, map_pow, Polynomial.aeval_X] at h1

/-- For `N < p`, elements of `p`-power order in `GL_N(F_p)` satisfy `u ^ p = 1`. -/
theorem pow_eq_one_of_pow_prime_pow {n : Type} [Fintype n] [DecidableEq n] {p : ℕ}
    [Fact p.Prime] (hn : Fintype.card n < p) {u : GL n (ZMod p)} {k : ℕ} (hu : u ^ p ^ k = 1) :
    u ^ p = 1 := by
  cases isEmpty_or_nonempty n
  · exact Subsingleton.elim _ _
  have hc : Commute u.val 1 := Commute.one_right _
  have hnil : IsNilpotent (u.val - 1) := by
    refine ⟨p ^ k, ?_⟩
    rw [sub_pow_char_pow_of_commute _ _ hc, one_pow, ← Units.val_pow_eq_pow_val, hu, Units.val_one,
      sub_self]
  have h0 : (u.val - 1) ^ p = 0 := pow_eq_zero_of_le hn.le (pow_card_eq_zero_of_isNilpotent hnil)
  rw [sub_pow_char_of_commute p hc, one_pow, sub_eq_zero] at h0
  exact Units.ext (by rwa [Units.val_pow_eq_pow_val])

/-- For `N < p`, a Sylow `p`-subgroup of `H ≤ GL_N(F_p)` lies in `H⁺`. -/
theorem sylow_le_plus {n : Type} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]
    (hn : Fintype.card n < p) (H : Subgroup (GL n (ZMod p))) (P : Sylow p H) :
    (P : Subgroup H) ≤ (H.plus p).subgroupOf H := by
  intro x hx
  obtain ⟨k, hk⟩ := P.2 ⟨x, hx⟩
  have hxp : (x : GL n (ZMod p)) ^ p = 1 :=
    pow_eq_one_of_pow_prime_pow hn (k := k) (congrArg (fun y : P => (y.1 : GL n (ZMod p))) hk)
  rw [Subgroup.mem_subgroupOf]
  by_cases h1 : (x : GL n (ZMod p)) = 1
  · exact h1 ▸ one_mem _
  · exact Subgroup.subset_closure ⟨x.2, orderOf_eq_prime hxp h1⟩

/-- **Theorem 5.1** (`thm:noriC`; Nori, Theorem C). -/
theorem noriThmC : NoriThmC := by
  intro n _ _ p _ hn H
  obtain ⟨P⟩ : Nonempty (Sylow p H) := inferInstance
  have := plus_subgroupOf_normal p H
  obtain ⟨C, hCp, hC⟩ := exists_coprime_sup_eq_top _ P (sylow_le_plus hn H P)
  let e : C ≃* C.map H.subtype := C.equivMapOfInjective _ H.subtype_injective
  obtain ⟨Λ, hΛ, hab, hidx⟩ := exists_normal_abelian_of_coprime (C.map H.subtype)
    (by rwa [Subgroup.card_map_of_injective H.subtype_injective])
  let Λ' : Subgroup C := Λ.comap e.toMonoidHom
  obtain ⟨h1, h2⟩ := normal_sup_and_index_le hC Λ' (hΛ.comap _)
  have hle : (Λ'.map C.subtype).map H.subtype ≤ H := Subgroup.map_subtype_le _
  have heq : ((Λ'.map C.subtype).map H.subtype ⊔ H.plus p).subgroupOf H =
      Λ'.map C.subtype ⊔ (H.plus p).subgroupOf H := by
    rw [Subgroup.subgroupOf_sup hle (H.plus_le p), Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective]
  refine ⟨_, hle, ?_, heq ▸ h1, ?_⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact congrArg Subtype.val (hab _ hx _ hy)
  · rw [Subgroup.relIndex, heq]
    refine h2.trans (le_trans (le_of_eq ?_) hidx)
    exact Subgroup.index_comap_of_surjective _ e.surjective

end Cited
