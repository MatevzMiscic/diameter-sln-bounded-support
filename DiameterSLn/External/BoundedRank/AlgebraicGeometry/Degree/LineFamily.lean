import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.NoetherLinear
import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.ProdParts

/-!
# Products and the line family (part b)

* (1) `pow_span_X_le_blockMat`: if `(x)^D₁ ⊆ in(I₁) + (M₁ x)`, `(y)^D₂ ⊆ in(I₂) + (M₂ y)` and
  `J ⊇ I₁, I₂`, then `(x, y)^(D₁ + D₂ - 1) ⊆ in(J) + (diag(M₁, M₂) (x, y))`.
* (2) `exists_rep_of_lead`, `forall_mem_of_monomial`: reduction of monomials of degree `≥ D`.
* (3) `exists_lineFamily_span`: for `M(λ) = (1 - λ) M₀ + λ M₁` there is `c ∈ K[λ]`, `c(0) ≠ 0`
  (`c = det (1 + λ B)` for a matrix `B` over `K`), such that the family
  `LineFamily c I M₀ M₁ b₀ b₁ = K[λ][1/c][z] / (I + (M(λ) z − b(λ)))` is spanned over `K[λ][1/c]`
  by the monomials of degree `< D` (Cramer's rule for `1 + λ B`).
* (4) `fibreEquiv`, `finrank_fibre_eq`: for `c(t) ≠ 0`, `N / m_t N ≅ K[z] / (I + (M(t) z − b(t)))`.
* (5) `exists_lineFamily`: summary.
-/

open MvPolynomial
open scoped Pointwise

namespace BDH

/-! ### (1) The leading-form condition for products -/

section Product

variable {K : Type*} [Field K]

theorem leadIdeal_mono {ι : Type*} {I J : Ideal (MvPolynomial ι K)} (h : I ≤ J) :
    leadIdeal I ≤ leadIdeal J :=
  Ideal.span_mono fun _ ⟨g, hg, e⟩ => ⟨g, h hg, e⟩

/-- `rename` maps `in(I)` into `in(J)` when it maps `I` into `J`. -/
theorem map_leadIdeal_rename_le {σ τ : Type*} (f : σ → τ) {I : Ideal (MvPolynomial σ K)}
    {J : Ideal (MvPolynomial τ K)} (h : I.map (rename f) ≤ J) :
    (leadIdeal I).map (rename f) ≤ leadIdeal J := by
  rw [leadIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  change rename f (homogeneousComponent _ g) ∈ _
  rw [rename_homogeneousComponent]
  exact homogeneousComponent_mem_leadIdeal (h (Ideal.mem_map_of_mem _ hg))
    (totalDegree_rename_le _ _)

/-- `(I + J)^(n + m - 1) ⊆ I^n + J^m`. -/
theorem sup_pow_le_pow_sup_pow {R : Type*} [CommRing R] (I J : Ideal R) :
    ∀ k n m : ℕ, n + m = k + 1 → (I ⊔ J) ^ k ≤ I ^ n ⊔ J ^ m := by
  intro k
  induction k with
  | zero =>
    intro n m h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · obtain rfl : m = 0 := by omega
      simp
  | succ k ih =>
    intro n m h
    rw [pow_succ, Ideal.mul_sup]
    refine sup_le ?_ ?_
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        refine (Ideal.mul_mono_left (ih n' m (by omega))).trans ?_
        rw [Ideal.sup_mul, ← pow_succ]
        exact sup_le_sup le_rfl Ideal.mul_le_left
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        refine (Ideal.mul_mono_left (ih n m' (by omega))).trans ?_
        rw [Ideal.sup_mul, ← pow_succ]
        exact sup_le_sup Ideal.mul_le_left le_rfl

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r₁ r₂ : ℕ}

theorem rename_inl_linForm (M₁ : Fin r₁ → ι → K) (M₂ : Fin r₂ → κ → K) (i : Fin r₁) :
    rename Sum.inl (linForm M₁ i) = linForm (blockMat M₁ M₂) (Fin.castAdd r₂ i) := by
  simp [linForm, blockMat, Fintype.sum_sum_type, map_sum]

theorem rename_inr_linForm (M₁ : Fin r₁ → ι → K) (M₂ : Fin r₂ → κ → K) (i : Fin r₂) :
    rename Sum.inr (linForm M₂ i) = linForm (blockMat M₁ M₂) (Fin.natAdd r₁ i) := by
  simp [linForm, blockMat, Fintype.sum_sum_type, map_sum]

/-- **The leading-form condition for products.** If `(x)^D₁ ⊆ in(I₁) + (M₁ x)`,
`(y)^D₂ ⊆ in(I₂) + (M₂ y)` and `J ⊆ K[x, y]` contains `I₁` and `I₂` (e.g. `J = I(X × Y)`), then
`(x, y)^(D₁ + D₂ - 1) ⊆ in(J) + (diag(M₁, M₂) (x, y))`. -/
theorem pow_span_X_le_blockMat {I₁ : Ideal (MvPolynomial ι K)} {I₂ : Ideal (MvPolynomial κ K)}
    {J : Ideal (MvPolynomial (ι ⊕ κ) K)} (h₁ : I₁.map (rename Sum.inl) ≤ J)
    (h₂ : I₂.map (rename Sum.inr) ≤ J) (M₁ : Fin r₁ → ι → K) (M₂ : Fin r₂ → κ → K) {D₁ D₂ : ℕ}
    (hD₁ : (Ideal.span (Set.range (X : ι → MvPolynomial ι K))) ^ D₁ ≤
      leadIdeal I₁ ⊔ Ideal.span (Set.range (linForm M₁)))
    (hD₂ : (Ideal.span (Set.range (X : κ → MvPolynomial κ K))) ^ D₂ ≤
      leadIdeal I₂ ⊔ Ideal.span (Set.range (linForm M₂))) :
    (Ideal.span (Set.range (X : ι ⊕ κ → MvPolynomial (ι ⊕ κ) K))) ^ (D₁ + D₂ - 1) ≤
      leadIdeal J ⊔ Ideal.span (Set.range (linForm (blockMat M₁ M₂))) := by
  set T := leadIdeal J ⊔ Ideal.span (Set.range (linForm (blockMat M₁ M₂)))
  have hX : Ideal.span (Set.range (X : ι ⊕ κ → MvPolynomial (ι ⊕ κ) K)) =
      (Ideal.span (Set.range (X : ι → MvPolynomial ι K))).map (rename Sum.inl) ⊔
        (Ideal.span (Set.range (X : κ → MvPolynomial κ K))).map (rename Sum.inr) := by
    rw [Ideal.map_span, Ideal.map_span, ← Ideal.span_union]
    congr 1
    ext p
    simp only [Set.mem_range, Set.mem_union, Set.mem_image, exists_exists_eq_and]
    constructor
    · rintro ⟨i | j, rfl⟩
      · exact Or.inl ⟨i, by simp⟩
      · exact Or.inr ⟨j, by simp⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl i, by simp⟩
      · exact ⟨Sum.inr j, by simp⟩
  have hA : ((Ideal.span (Set.range (X : ι → MvPolynomial ι K))).map (rename Sum.inl)) ^ D₁ ≤
      T := by
    rw [← Ideal.map_pow]
    refine (Ideal.map_mono hD₁).trans ?_
    rw [Ideal.map_sup]
    refine sup_le_sup (map_leadIdeal_rename_le _ h₁) ?_
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Ideal.subset_span ⟨Fin.castAdd r₂ i, (rename_inl_linForm M₁ M₂ i).symm⟩
  have hB : ((Ideal.span (Set.range (X : κ → MvPolynomial κ K))).map (rename Sum.inr)) ^ D₂ ≤
      T := by
    rw [← Ideal.map_pow]
    refine (Ideal.map_mono hD₂).trans ?_
    rw [Ideal.map_sup]
    refine sup_le_sup (map_leadIdeal_rename_le _ h₂) ?_
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Ideal.subset_span ⟨Fin.natAdd r₁ i, (rename_inr_linForm M₁ M₂ i).symm⟩
  rw [hX]
  rcases Nat.eq_zero_or_pos (D₁ + D₂) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : D₁ = 0 ∧ D₂ = 0 := ⟨by omega, by omega⟩
    simpa using hA
  · exact (sup_pow_le_pow_sup_pow _ _ _ D₁ D₂ (by omega)).trans (sup_le hA hB)

end Product

/-! ### (2) Reduction to low degree -/

section Reduction

variable {K : Type*} [Field K] {ι : Type*}

/-- The polynomials all of whose monomials have degree `< n`. -/
noncomputable abbrev lowSupp (R : Type*) [CommSemiring R] (ι : Type*) (n : ℕ) :
    Submodule R (MvPolynomial ι R) :=
  restrictSupport R {β : ι →₀ ℕ | β.degree < n}

theorem mem_lowSupp_of_totalDegree_lt {R : Type*} [CommSemiring R] {p : MvPolynomial ι R}
    {n : ℕ} (h : p.totalDegree < n) : p ∈ lowSupp R ι n := by
  rw [mem_restrictSupport_iff]
  intro s hs
  exact lt_of_le_of_lt (le_totalDegree hs) h

private theorem lf_hc_mul {σ : Type*} (a g : MvPolynomial σ K) {e : ℕ}
    (hg : g.IsHomogeneous e) (n : ℕ) :
    homogeneousComponent n (a * g) =
      if e ≤ n then homogeneousComponent (n - e) a * g else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent a]
  rw [Finset.sum_mul, map_sum]
  have h1 : ∀ i ∈ Finset.range (a.totalDegree + 1),
      homogeneousComponent n (homogeneousComponent i a * g) =
        if i = n - e ∧ e ≤ n then homogeneousComponent i a * g else 0 := by
    intro i _
    rw [homogeneousComponent_of_mem
      ((mem_homogeneousSubmodule _ _).2 ((homogeneousComponent_isHomogeneous i a).mul hg))]
    by_cases h : n = i + e
    · rw [ite_eq_left h, ite_eq_left ⟨by omega, by omega⟩]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl h1]
  split_ifs with he
  · simp only [he, and_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [homogeneousComponent_eq_zero, zero_mul]
      simp at hmem; omega
  · simp [he]

private theorem lf_totalDegree_sub_hc_lt {σ : Type*} {h : MvPolynomial σ K}
    (hpos : 0 < h.totalDegree) :
    (h - homogeneousComponent h.totalDegree h).totalDegree < h.totalDegree := by
  refine lt_of_le_of_lt (Finset.sup_le fun s hs => ?_) (Nat.sub_lt hpos one_pos)
  rw [mem_support_iff, coeff_sub, coeff_homogeneousComponent] at hs
  have hle : s.degree ≤ h.totalDegree := by
    by_cases h0 : h.coeff s = 0
    · split_ifs at hs with h1
      · exact h1.le
      · simp [h0] at hs
    · exact le_totalDegree (mem_support_iff.2 h0)
  split_ifs at hs with h1
  · simp at hs
  · change s.degree ≤ _; omega

/-- A degree-`n` component of an element of `in(I)` is, modulo `I`, of degree `< n`. -/
theorem homogeneousComponent_leadIdeal_mem {I : Ideal (MvPolynomial ι K)}
    {q : MvPolynomial ι K} (hq : q ∈ leadIdeal I) (n : ℕ) :
    homogeneousComponent n q ∈ I.restrictScalars K ⊔ lowSupp K ι n := by
  suffices key : ∀ a, homogeneousComponent n (a * q) ∈ I.restrictScalars K ⊔ lowSupp K ι n by
    simpa using key 1
  rw [leadIdeal] at hq
  induction hq using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨h, hh, rfl⟩ := hg
    intro a
    rw [lf_hc_mul a _ (homogeneousComponent_isHomogeneous _ h) n]
    split_ifs with he
    · have hsplit : homogeneousComponent (n - h.totalDegree) a *
            homogeneousComponent h.totalDegree h =
          homogeneousComponent (n - h.totalDegree) a * h +
            -(homogeneousComponent (n - h.totalDegree) a *
              (h - homogeneousComponent h.totalDegree h)) := by ring
      rw [hsplit]
      refine add_mem (Submodule.mem_sup_left
        (show _ ∈ I.restrictScalars K from I.mul_mem_left _ hh))
        (Submodule.mem_sup_right (neg_mem ?_))
      rcases Nat.eq_zero_or_pos h.totalDegree with h0 | hpos
      · have : homogeneousComponent h.totalDegree h = h := by
          rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
            (isHomogeneous_of_totalDegree_zero _ h0)), ite_eq_left h0]
        rw [this, sub_self, mul_zero]
        exact zero_mem _
      · apply mem_lowSupp_of_totalDegree_lt
        have h1 := lf_totalDegree_sub_hc_lt hpos
        have h2 := (homogeneousComponent_isHomogeneous (n - h.totalDegree) a).totalDegree_le
        have h3 := totalDegree_mul (homogeneousComponent (n - h.totalDegree) a)
          (h - homogeneousComponent h.totalDegree h)
        omega
    · exact zero_mem _
  | zero => intro a; simp
  | add x y _ _ hx hy => intro a; rw [mul_add, map_add]; exact add_mem (hx a) (hy a)
  | smul b x _ hx => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hx (a * b)

/-- A polynomial supported in a finite set `s` is `∑_{γ ∈ s} coeff γ p · x^γ`. -/
theorem eq_sum_monomial_of_mem_restrictSupport {R : Type*} [CommSemiring R]
    {s : Finset (ι →₀ ℕ)} {p : MvPolynomial ι R} (hp : p ∈ restrictSupport R (s : Set _)) :
    p = ∑ γ ∈ s, monomial γ (p.coeff γ) := by
  conv_lhs => rw [p.as_sum]
  refine Finset.sum_subset (fun x hx => (mem_restrictSupport_iff R).1 hp hx) fun x _ hx => ?_
  rw [notMem_support_iff.1 hx, monomial_zero]

variable [Fintype ι]

/-- **Representation at `λ = 0`.** If `(x)^D ⊆ in(I) + (M₀ x)`, every monomial of degree `D` is
`H + ∑ᵢ Qᵢ · (M₀ x)ᵢ` with `H ∈ I + (degree < D)`, `Qᵢ` of degree `< D`, and `∑ᵢ Qᵢ ℓᵢ` homogeneous
of degree `D` for any linear forms `ℓ`. -/
theorem exists_rep_of_lead {I : Ideal (MvPolynomial ι K)} {r : ℕ} {M₀ : Fin r → ι → K} {D : ℕ}
    (hD : (Ideal.span (Set.range (X : ι → MvPolynomial ι K))) ^ D ≤
      leadIdeal I ⊔ Ideal.span (Set.range (linForm M₀)))
    (α : ι →₀ ℕ) (hα : α.degree = D) :
    ∃ H ∈ I.restrictScalars K ⊔ lowSupp K ι D, ∃ Q : Fin r → MvPolynomial ι K,
      (∀ i, Q i ∈ lowSupp K ι D) ∧
      monomial α 1 = H + ∑ i, Q i * linForm M₀ i ∧
      ∀ M' : Fin r → ι → K, (∑ i, Q i * linForm M' i).IsHomogeneous D := by
  have hm : monomial α (1 : K) ∈ (Ideal.span (Set.range (X : ι → MvPolynomial ι K))) ^ D := by
    rw [← hα]; exact monomial_mem_pow_span_X α 1
  obtain ⟨h, hh, s, hs, hhs⟩ := Submodule.mem_sup.1 (hD hm)
  obtain ⟨p, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hs
  set Q : Fin r → MvPolynomial ι K :=
    fun i => if 1 ≤ D then homogeneousComponent (D - 1) (p i) else 0 with hQdef
  have hQ : ∀ (i : Fin r) (L : MvPolynomial ι K), L.IsHomogeneous 1 →
      homogeneousComponent D (p i * L) = Q i * L := by
    intro i L hL
    rw [lf_hc_mul _ _ hL]
    simp only [hQdef]
    split_ifs <;> simp
  refine ⟨homogeneousComponent D h, homogeneousComponent_leadIdeal_mem hh D, Q, ?_, ?_, ?_⟩
  · intro i
    simp only [hQdef]
    split_ifs with h1
    · apply mem_lowSupp_of_totalDegree_lt
      exact (homogeneousComponent_isHomogeneous _ _).totalDegree_le.trans_lt (by omega)
    · exact zero_mem _
  · have := congrArg (homogeneousComponent D) hhs
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      (isHomogeneous_monomial _ hα)), ite_eq_left rfl] at this
    rw [← this, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hQ i _ (linForm_isHomogeneous M₀ i)]
  · intro M'
    rw [← Finset.sum_congr rfl fun i _ => hQ i _ (linForm_isHomogeneous M' i), ← map_sum]
    exact homogeneousComponent_isHomogeneous _ _

omit [Fintype ι] in
/-- **Reduction of all degrees.** If every monomial of degree `D` lies in `J + (degree < D)`, then
every polynomial does. -/
theorem forall_mem_of_monomial {R : Type*} [CommRing R] {J : Ideal (MvPolynomial ι R)} {D : ℕ}
    (h : ∀ γ : ι →₀ ℕ, γ.degree = D → monomial γ (1 : R) ∈ J.restrictScalars R ⊔ lowSupp R ι D)
    (p : MvPolynomial ι R) : p ∈ J.restrictScalars R ⊔ lowSupp R ι D := by
  set P := J.restrictScalars R ⊔ lowSupp R ι D
  have hmon : ∀ n, ∀ β : ι →₀ ℕ, β.degree = n → monomial β (1 : R) ∈ P := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro β hβ
      by_cases hnD : n < D
      · exact Submodule.mem_sup_right (by simp [hβ, hnD])
      obtain ⟨α, hαβ, hα⟩ := Finsupp.exists_le_degree_eq β D (by omega)
      have hdeg : (β - α).degree + D = n := by
        rw [← hα, ← map_add, tsub_add_cancel_of_le hαβ, hβ]
      have hsplit : monomial β (1 : R) = monomial (β - α) 1 * monomial α 1 := by
        rw [monomial_mul_monomial, one_mul, tsub_add_cancel_of_le hαβ]
      obtain ⟨j, hj, l, hl, hjl⟩ := Submodule.mem_sup.1 (h α hα)
      rw [hsplit, ← hjl, mul_add]
      refine add_mem (Submodule.mem_sup_left
        (show _ ∈ J.restrictScalars R from J.mul_mem_left _ hj)) ?_
      have hlow : lowSupp R ι n ≤ P := by
        rw [lowSupp, restrictSupport_eq_span, Submodule.span_le]
        rintro _ ⟨m, hm, rfl⟩
        exact IH _ hm m rfl
      apply hlow
      have hmem : monomial (β - α) (1 : R) * l ∈
          restrictSupport R (({β - α} : Set (ι →₀ ℕ)) + {m : ι →₀ ℕ | m.degree < D}) := by
        rw [restrictSupport_add]
        exact Submodule.mul_mem_mul (by simp) hl
      refine restrictSupport_mono R ?_ hmem
      rintro _ ⟨a, ha, m, hm, rfl⟩
      rw [Set.mem_singleton_iff] at ha
      subst ha
      simp only [Set.mem_ofPred_eq, map_add] at hm ⊢
      omega
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  have : monomial s (p.coeff s) = p.coeff s • monomial s (1 : R) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (hmon _ s rfl)

end Reduction

/-! ### (3) The line family over `K[λ][1/c]` -/

section Line

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {r : ℕ}

theorem algebraMap_polynomial_C {R : Type*} [CommRing R] [Algebra K R]
    [Algebra (Polynomial K) R] [IsScalarTower K (Polynomial K) R] (a : K) :
    algebraMap (Polynomial K) R (Polynomial.C a) = algebraMap K R a := by
  rw [IsScalarTower.algebraMap_apply K (Polynomial K) R, Polynomial.algebraMap_eq]

/-- Inversion of the matrix `1 + λ B` over a ring in which its determinant is a unit. -/
private theorem key_R {R : Type*} [CommRing R] [Algebra K R] {I : Ideal (MvPolynomial ι K)}
    (M₀ M₁ : Fin r → ι → K) {D : ℕ} {s : Finset (ι →₀ ℕ)} [DecidableEq (ι →₀ ℕ)]
    (B : Matrix s s K)
    (hB : ∀ α : s, ∃ H ∈ I.restrictScalars K ⊔ lowSupp K ι D, ∃ Q : Fin r → MvPolynomial ι K,
      (∀ i, Q i ∈ lowSupp K ι D) ∧ monomial (α : ι →₀ ℕ) 1 = H + ∑ i, Q i * linForm M₀ i ∧
      ∑ i, Q i * linForm (M₁ - M₀) i = ∑ γ : s, monomial (γ : ι →₀ ℕ) (B α γ))
    (lam : R) (bR : Fin r → R) (J : Ideal (MvPolynomial ι R))
    (hJI : I.map (map (algebraMap K R)) ≤ J)
    (hJg : ∀ i, map (algebraMap K R) (linForm M₀ i) +
      C lam * map (algebraMap K R) (linForm (M₁ - M₀) i) - C (bR i) ∈ J)
    (hdet : IsUnit (1 + lam • (algebraMap K R).mapMatrix B).det) :
    ∀ γ : s, monomial (γ : ι →₀ ℕ) (1 : R) ∈ J.restrictScalars R ⊔ lowSupp R ι D := by
  set P := J.restrictScalars R ⊔ lowSupp R ι D
  set φ : MvPolynomial ι K →+* MvPolynomial ι R := map (algebraMap K R) with hφ
  set A := 1 + lam • (algebraMap K R).mapMatrix B with hA
  have hφlow : ∀ q ∈ lowSupp K ι D, φ q ∈ lowSupp R ι D := fun q hq =>
    (mem_restrictSupport_iff R).2 ((Finset.coe_subset.2 (support_map_subset _ q)).trans
      ((mem_restrictSupport_iff K).1 hq))
  have hw : ∀ α : s, ∑ γ : s, monomial (γ : ι →₀ ℕ) (A α γ) ∈ P := by
    intro α
    obtain ⟨H, hH, Q, hQ, h1, h2⟩ := hB α
    set gen : Fin r → MvPolynomial ι R := fun i =>
      φ (linForm M₀ i) + C lam * φ (linForm (M₁ - M₀) i) - C (bR i) with hgen
    have e1 : ∑ γ : s, monomial (γ : ι →₀ ℕ) (A α γ) =
        φ (monomial (α : ι →₀ ℕ) 1) + C lam * φ (∑ i, Q i * linForm (M₁ - M₀) i) := by
      rw [h2, map_sum, Finset.mul_sum]
      simp only [hA, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul, map_add,
        Finset.sum_add_distrib, hφ, map_monomial, C_mul_monomial, map_one]
      congr 1
      rw [Finset.sum_eq_single α (fun γ _ hγ => by rw [ite_eq_right (Ne.symm hγ), monomial_zero])
        (by simp)]
      simp
    have e2 : φ (monomial (α : ι →₀ ℕ) 1) + C lam * φ (∑ i, Q i * linForm (M₁ - M₀) i) =
        φ H + ∑ i, φ (Q i) * gen i + ∑ i, C (bR i) * φ (Q i) := by
      rw [h1]
      symm
      calc φ H + ∑ i, φ (Q i) * gen i + ∑ i, C (bR i) * φ (Q i)
          = φ H + ∑ i, (φ (Q i) * φ (linForm M₀ i) +
              C lam * (φ (Q i) * φ (linForm (M₁ - M₀) i))) := by
            rw [add_assoc, ← Finset.sum_add_distrib]
            congr 1
            exact Finset.sum_congr rfl fun i _ => by simp only [hgen]; ring
        _ = _ := by
            simp only [map_add, map_sum, map_mul, Finset.sum_add_distrib, Finset.mul_sum]
            ring
    rw [e1, e2]
    refine add_mem (add_mem ?_ ?_) ?_
    · obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := Submodule.mem_sup.1 hH
      rw [map_add]
      exact add_mem (Submodule.mem_sup_left (show _ ∈ J.restrictScalars R from
        hJI (Ideal.mem_map_of_mem _ hh₁))) (Submodule.mem_sup_right (hφlow _ hh₂))
    · exact Submodule.sum_mem _ fun i _ => Submodule.mem_sup_left
        (show _ ∈ J.restrictScalars R from J.mul_mem_left _ (hJg i))
    · refine Submodule.sum_mem _ fun i _ => ?_
      rw [C_mul']
      exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (hφlow _ (hQ i)))
  have hinv := Matrix.nonsing_inv_mul A hdet
  intro γ
  have : monomial (γ : ι →₀ ℕ) (1 : R) =
      ∑ α : s, A⁻¹ γ α • ∑ β : s, monomial (β : ι →₀ ℕ) (A α β) := by
    symm
    calc ∑ α : s, A⁻¹ γ α • ∑ β : s, monomial (β : ι →₀ ℕ) (A α β)
        = ∑ β : s, monomial (β : ι →₀ ℕ) ((A⁻¹ * A) γ β) := by
          simp only [Finset.smul_sum, smul_monomial, smul_eq_mul, Matrix.mul_apply, map_sum]
          exact Finset.sum_comm
      _ = monomial (γ : ι →₀ ℕ) 1 := by
          rw [hinv, Finset.sum_eq_single γ (fun β _ hβ => by
            rw [Matrix.one_apply, ite_eq_right (Ne.symm hβ), monomial_zero]) (by simp)]
          simp
  rw [this]
  exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (hw α)

/-- The line of matrices `M(λ) = (1 - λ) M₀ + λ M₁` over `K[λ]`. -/
noncomputable def lineMat (M₀ M₁ : Fin r → ι → K) : Fin r → ι → Polynomial K :=
  fun i j => Polynomial.C (M₀ i j) * (1 - Polynomial.X) + Polynomial.C (M₁ i j) * Polynomial.X

/-- The line of vectors `b(λ) = (1 - λ) b₀ + λ b₁` over `K[λ]`. -/
noncomputable def lineVec (b₀ b₁ : Fin r → K) : Fin r → Polynomial K :=
  fun i => Polynomial.C (b₀ i) * (1 - Polynomial.X) + Polynomial.C (b₁ i) * Polynomial.X

/-- The ideal `I + (M(λ) z − b(λ))` of `K[λ][1/c][z]`. -/
noncomputable def lineIdeal (c : Polynomial K) (I : Ideal (MvPolynomial ι K))
    (M₀ M₁ : Fin r → ι → K) (b₀ b₁ : Fin r → K) : Ideal (MvPolynomial ι (Localization.Away c)) :=
  I.map (map (algebraMap K (Localization.Away c))) ⊔
    Ideal.span (Set.range fun i =>
      ∑ j, C (algebraMap (Polynomial K) (Localization.Away c) (lineMat M₀ M₁ i j)) * X j -
        C (algebraMap (Polynomial K) (Localization.Away c) (lineVec b₀ b₁ i)))

/-- **The line family** `N = K[λ][1/c][z] / (I + (M(λ) z − b(λ)))`, a module over
`K[λ][1/c]`. -/
abbrev LineFamily (c : Polynomial K) (I : Ideal (MvPolynomial ι K)) (M₀ M₁ : Fin r → ι → K)
    (b₀ b₁ : Fin r → K) : Type _ :=
  MvPolynomial ι (Localization.Away c) ⧸ lineIdeal c I M₀ M₁ b₀ b₁

theorem lineIdeal_gen (c : Polynomial K) (M₀ M₁ : Fin r → ι → K) (b₀ b₁ : Fin r → K)
    (i : Fin r) :
    ∑ j, C (algebraMap (Polynomial K) (Localization.Away c) (lineMat M₀ M₁ i j)) * X j -
        C (algebraMap (Polynomial K) (Localization.Away c) (lineVec b₀ b₁ i)) =
      map (algebraMap K (Localization.Away c)) (linForm M₀ i) +
        C (algebraMap (Polynomial K) (Localization.Away c) Polynomial.X) *
          map (algebraMap K (Localization.Away c)) (linForm (M₁ - M₀) i) -
        C (algebraMap (Polynomial K) (Localization.Away c) (lineVec b₀ b₁ i)) := by
  congr 1
  simp only [linForm, map_sum, map_mul, map_C, map_X, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [lineMat, map_add, map_mul, map_sub, map_one, algebraMap_polynomial_C, Pi.sub_apply]
  ring

/-- **Uniform finiteness along a line**. If `(z)^D ⊆ in(I) + (M₀ z)`, there is `c ∈ K[λ]` with
`c(0) ≠ 0` such that for all `b₀, b₁` the family `K[λ][1/c][z] / (I + (M(λ) z − b(λ)))` is
spanned over `K[λ][1/c]` by the monomials of degree `< D`. -/
theorem exists_lineFamily_span (I : Ideal (MvPolynomial ι K)) (M₀ M₁ : Fin r → ι → K) {D : ℕ}
    (hD : (Ideal.span (Set.range (X : ι → MvPolynomial ι K))) ^ D ≤
      leadIdeal I ⊔ Ideal.span (Set.range (linForm M₀))) :
    ∃ c : Polynomial K, c.eval 0 ≠ 0 ∧ ∀ b₀ b₁ : Fin r → K,
      Submodule.span (Localization.Away c)
        ((fun α => Ideal.Quotient.mk (lineIdeal c I M₀ M₁ b₀ b₁) (monomial α 1)) ''
          (lowMon ι D : Set (ι →₀ ℕ))) = ⊤ := by
  classical
  set s : Finset (ι →₀ ℕ) := (lowMon ι (D + 1)).filter (fun α => α.degree = D) with hsdef
  have hs : ∀ α, α ∈ s ↔ α.degree = D := fun α => by
    simp only [hsdef, Finset.mem_filter, mem_lowMon]
    omega
  have hrep : ∀ α : s, ∃ H ∈ I.restrictScalars K ⊔ lowSupp K ι D,
      ∃ Q : Fin r → MvPolynomial ι K, (∀ i, Q i ∈ lowSupp K ι D) ∧
        monomial (α : ι →₀ ℕ) 1 = H + ∑ i, Q i * linForm M₀ i ∧
        (∑ i, Q i * linForm (M₁ - M₀) i).IsHomogeneous D := fun α => by
    obtain ⟨H, hH, Q, hQ, h1, h2⟩ := exists_rep_of_lead hD α ((hs α).1 α.2)
    exact ⟨H, hH, Q, hQ, h1, h2 _⟩
  choose H hH Q hQ h1 h2 using hrep
  set B : Matrix s s K := fun α γ => (∑ i, Q α i * linForm (M₁ - M₀) i).coeff γ
  have hB : ∀ α : s, ∃ H ∈ I.restrictScalars K ⊔ lowSupp K ι D,
      ∃ Q : Fin r → MvPolynomial ι K, (∀ i, Q i ∈ lowSupp K ι D) ∧
        monomial (α : ι →₀ ℕ) 1 = H + ∑ i, Q i * linForm M₀ i ∧
        ∑ i, Q i * linForm (M₁ - M₀) i = ∑ γ : s, monomial (γ : ι →₀ ℕ) (B α γ) := by
    intro α
    refine ⟨H α, hH α, Q α, hQ α, h1 α, ?_⟩
    have hsupp : (∑ i, Q α i * linForm (M₁ - M₀) i) ∈ restrictSupport K (s : Set _) := by
      rw [mem_restrictSupport_iff]
      intro x hx
      rw [Finset.mem_coe, hs]
      by_contra hne
      exact (mem_support_iff.1 hx) ((h2 α).coeff_eq_zero hne)
    rw [eq_sum_monomial_of_mem_restrictSupport hsupp]
    exact (Finset.sum_coe_sort s _).symm
  set c : Polynomial K := (1 + (Polynomial.X : Polynomial K) • B.map Polynomial.C).det with hc
  refine ⟨c, ?_, fun b₀ b₁ => ?_⟩
  · change Polynomial.evalRingHom 0 c ≠ 0
    rw [hc, RingHom.map_det]
    have : (Polynomial.evalRingHom (0 : K)).mapMatrix
        (1 + (Polynomial.X : Polynomial K) • B.map Polynomial.C) = 1 := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, map_add, Polynomial.coe_evalRingHom]
      split_ifs <;> simp
    rw [this, Matrix.det_one]
    exact one_ne_zero
  · set R := Localization.Away c
    set lam : R := algebraMap (Polynomial K) R Polynomial.X
    have hdet : IsUnit (1 + lam • (algebraMap K R).mapMatrix B).det := by
      have : (1 + lam • (algebraMap K R).mapMatrix B) = (algebraMap (Polynomial K) R).mapMatrix
          (1 + (Polynomial.X : Polynomial K) • B.map Polynomial.C) := by
        ext a b
        simp only [RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
          smul_eq_mul, map_add, map_mul, Matrix.one_apply, algebraMap_polynomial_C, lam]
        split_ifs <;> simp
      rw [this, ← RingHom.map_det]
      exact IsLocalization.Away.algebraMap_isUnit c
    set J := lineIdeal c I M₀ M₁ b₀ b₁
    have key := key_R M₀ M₁ B hB lam (fun i => algebraMap (Polynomial K) R (lineVec b₀ b₁ i)) J
      le_sup_left (fun i => by
        rw [← lineIdeal_gen]
        exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)) hdet
    have hall := forall_mem_of_monomial (J := J) (D := D) fun γ hγ => key ⟨γ, (hs γ).2 hγ⟩
    rw [eq_top_iff]
    rintro x -
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨j, hj, l, hl, rfl⟩ := Submodule.mem_sup.1 (hall p)
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hj, zero_add]
    rw [lowSupp, restrictSupport_eq_span] at hl
    have := Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ R J).toLinearMap) hl
    rw [Submodule.map_span, Set.image_image] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨β, hβ, rfl⟩
    exact ⟨β, mem_lowMon.2 hβ, rfl⟩

end Line

/-! ### (4) The fibres of the line family -/

section Fibre

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {r : ℕ}
  (c : Polynomial K) (I : Ideal (MvPolynomial ι K)) (M₀ M₁ : Fin r → ι → K) (b₀ b₁ : Fin r → K)
  (t : K) (ht : c.eval t ≠ 0)

/-- The ideal `I + (M(t) z − b(t))` of `K[z]`. -/
noncomputable abbrev fibreIdeal : Ideal (MvPolynomial ι K) :=
  I ⊔ esolIdeal ((1 - t) • M₀ + t • M₁) ((1 - t) • b₀ + t • b₁)

private theorem map_evalAway_gen (i : Fin r) :
    map (evalAway c t ht : Localization.Away c →+* K)
      (∑ j, C (algebraMap (Polynomial K) (Localization.Away c) (lineMat M₀ M₁ i j)) * X j -
        C (algebraMap (Polynomial K) (Localization.Away c) (lineVec b₀ b₁ i))) =
      ∑ j, C (((1 - t) • M₀ + t • M₁) i j) * X j - C (((1 - t) • b₀ + t • b₁) i) := by
  simp only [map_sub, map_sum, map_mul, map_C, map_X, RingHom.coe_coe, evalAway_algebraMap,
    lineMat, lineVec, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring_nf
  · ring_nf

omit [Fintype ι] in
private theorem map_evalAway_map (p : MvPolynomial ι K) :
    map (evalAway c t ht : Localization.Away c →+* K)
      (map (algebraMap K (Localization.Away c)) p) = p := by
  rw [map_map]
  have : (evalAway c t ht : Localization.Away c →+* K).comp (algebraMap K (Localization.Away c))
      = RingHom.id K := by
    ext a
    simp
  rw [this, map_id]

/-- The specialisation `N → K[z] / (I + (M(t) z − b(t)))` at `λ = t`. -/
noncomputable def fibreHom :
    LineFamily c I M₀ M₁ b₀ b₁ →ₐ[K] MvPolynomial ι K ⧸ fibreIdeal I M₀ M₁ b₀ b₁ t :=
  Ideal.Quotient.liftₐ (lineIdeal c I M₀ M₁ b₀ b₁)
    ((Ideal.Quotient.mkₐ K (fibreIdeal I M₀ M₁ b₀ b₁ t)).comp
      (mapAlgHom (evalAway c t ht))) (by
    intro a ha
    have hle : lineIdeal c I M₀ M₁ b₀ b₁ ≤ RingHom.ker ((Ideal.Quotient.mkₐ K
        (fibreIdeal I M₀ M₁ b₀ b₁ t)).comp (mapAlgHom (evalAway c t ht))).toRingHom := by
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro x hx
        simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.comp_apply,
          mapAlgHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        rw [map_evalAway_map]
        exact Ideal.mem_sup_left hx
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.comp_apply,
          mapAlgHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        rw [map_evalAway_gen]
        exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
    exact hle ha)

theorem fibreHom_mk (p : MvPolynomial ι (Localization.Away c)) :
    fibreHom c I M₀ M₁ b₀ b₁ t ht (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (map (evalAway c t ht : Localization.Away c →+* K) p) := rfl

theorem fibreHom_smul (a : Localization.Away c) (n : LineFamily c I M₀ M₁ b₀ b₁) :
    fibreHom c I M₀ M₁ b₀ b₁ t ht (a • n) =
      evalAway c t ht a • fibreHom c I M₀ M₁ b₀ b₁ t ht n := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective n
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1
  change fibreHom c I M₀ M₁ b₀ b₁ t ht (Ideal.Quotient.mk _ (C a)) = _
  rw [fibreHom_mk, map_C]
  rfl

theorem fibreHom_surjective : Function.Surjective (fibreHom c I M₀ M₁ b₀ b₁ t ht) := by
  intro y
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk _ (map (algebraMap K _) q), by rw [fibreHom_mk, map_evalAway_map]⟩

omit [Fintype ι] in
/-- `p − φ(p(t))` has all coefficients in the ideal of `t`. -/
private theorem sub_map_mem (p : MvPolynomial ι (Localization.Away c)) :
    p - map (algebraMap K _) (map (evalAway c t ht : Localization.Away c →+* K) p) ∈
      Ideal.map (C : Localization.Away c →+* MvPolynomial ι (Localization.Away c))
        (ptIdeal c t ht) := by
  rw [mem_map_C_iff]
  intro s
  rw [coeff_sub, coeff_map, coeff_map, ptIdeal, RingHom.mem_ker, map_sub]
  simp

theorem ker_fibreHom_le (n : LineFamily c I M₀ M₁ b₀ b₁)
    (hn : fibreHom c I M₀ M₁ b₀ b₁ t ht n = 0) :
    n ∈ ptIdeal c t ht • (⊤ : Submodule (Localization.Away c) (LineFamily c I M₀ M₁ b₀ b₁)) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective n
  rw [fibreHom_mk, Ideal.Quotient.eq_zero_iff_mem] at hn
  set R := Localization.Away c
  set N := LineFamily c I M₀ M₁ b₀ b₁
  set m := ptIdeal c t ht
  set e : R →+* K := (evalAway c t ht : R →+* K)
  set φ : MvPolynomial ι K →+* MvPolynomial ι R := map (algebraMap K R)
  set Cm : Ideal (MvPolynomial ι R) := Ideal.map (C : R →+* MvPolynomial ι R) m
  set J' := lineIdeal c I M₀ M₁ b₀ b₁ ⊔ Cm
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
  have hI' : (fibreIdeal I M₀ M₁ b₀ b₁ t).map φ ≤ J' := by
    rw [Ideal.map_sup]
    refine sup_le (le_sup_left.trans le_sup_left) ?_
    rw [esolIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    beta_reduce
    rw [← map_evalAway_gen c M₀ M₁ b₀ b₁ t ht i]
    set g := ∑ j, C (algebraMap (Polynomial K) R (lineMat M₀ M₁ i j)) * X j -
        C (algebraMap (Polynomial K) R (lineVec b₀ b₁ i))
    have h1 : g ∈ J' := Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
    have h2 : _ ∈ J' := Ideal.mem_sup_right (sub_map_mem c t ht g)
    have := sub_mem h1 h2
    rwa [sub_sub_cancel] at this
  have hp : p ∈ J' := by
    have h1 := hI' (Ideal.mem_map_of_mem φ hn)
    have h2 : _ ∈ J' := Ideal.mem_sup_right (sub_map_mem c t ht p)
    have := add_mem h1 h2
    rwa [add_sub_cancel] at this
  have hJ' : J' ≤ (m.map (algebraMap R N)).comap (Ideal.Quotient.mk _) := by
    refine sup_le ?_ ?_
    · intro x hx
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]
      exact zero_mem _
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      exact Ideal.mem_map_of_mem _ ha
  exact hJ' hp

theorem smul_top_le_ker_fibreHom (n : LineFamily c I M₀ M₁ b₀ b₁)
    (hn : n ∈ ptIdeal c t ht •
      (⊤ : Submodule (Localization.Away c) (LineFamily c I M₀ M₁ b₀ b₁))) :
    fibreHom c I M₀ M₁ b₀ b₁ t ht n = 0 := by
  refine Submodule.smul_induction_on hn (fun a ha x _ => ?_) (fun x y hx hy => ?_)
  · rw [fibreHom_smul]
    have : evalAway c t ht a = 0 := ha
    rw [this, zero_smul]
  · rw [map_add, hx, hy, add_zero]

/-- **The fibre of the line family at `t`** (`c(t) ≠ 0`): `N / m_t N ≅ K[z] / (I + (M(t) z − b(t)))`
as `K`-vector spaces. -/
noncomputable def fibreEquiv :
    (LineFamily c I M₀ M₁ b₀ b₁ ⧸ ptIdeal c t ht •
      (⊤ : Submodule (Localization.Away c) (LineFamily c I M₀ M₁ b₀ b₁))) ≃ₗ[K]
      MvPolynomial ι K ⧸ fibreIdeal I M₀ M₁ b₀ b₁ t := by
  set P := ptIdeal c t ht • (⊤ : Submodule (Localization.Away c) (LineFamily c I M₀ M₁ b₀ b₁))
  set G := (fibreHom c I M₀ M₁ b₀ b₁ t ht).toLinearMap
  have hle : P.restrictScalars K ≤ LinearMap.ker G := fun n hn =>
    smul_top_le_ker_fibreHom c I M₀ M₁ b₀ b₁ t ht n hn
  refine (Submodule.Quotient.restrictScalarsEquiv K P).symm.trans
    (LinearEquiv.ofBijective ((P.restrictScalars K).liftQ G hle) ⟨?_, ?_⟩)
  · rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ fun n hn =>
      ker_fibreHom_le c I M₀ M₁ b₀ b₁ t ht n hn
  · intro y
    obtain ⟨n, rfl⟩ := fibreHom_surjective c I M₀ M₁ b₀ b₁ t ht y
    exact ⟨Submodule.Quotient.mk n, rfl⟩

theorem finrank_fibre_eq :
    Module.finrank K (LineFamily c I M₀ M₁ b₀ b₁ ⧸ ptIdeal c t ht •
      (⊤ : Submodule (Localization.Away c) (LineFamily c I M₀ M₁ b₀ b₁))) =
      Module.finrank K (MvPolynomial ι K ⧸ fibreIdeal I M₀ M₁ b₀ b₁ t) :=
  (fibreEquiv c I M₀ M₁ b₀ b₁ t ht).finrank_eq

include ht in
/-- If the line family is spanned by finitely many elements, so is each fibre: then
`K[z] / (I + (M(t) z − b(t)))` is finite-dimensional. -/
theorem finite_fibreIdeal_of_span {S : Set (LineFamily c I M₀ M₁ b₀ b₁)} (hS : S.Finite)
    (hspan : Submodule.span (Localization.Away c) S = ⊤) :
    Module.Finite K (MvPolynomial ι K ⧸ fibreIdeal I M₀ M₁ b₀ b₁ t) := by
  set Ψ := fibreHom c I M₀ M₁ b₀ b₁ t ht
  have hall : ∀ n, Ψ n ∈ Submodule.span K (Ψ '' S) := by
    intro n
    have hn : n ∈ Submodule.span (Localization.Away c) S := hspan ▸ Submodule.mem_top
    induction hn using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [fibreHom_smul]; exact Submodule.smul_mem _ _ hx
  refine ⟨⟨(hS.image Ψ).toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset, eq_top_iff]
  rintro y -
  obtain ⟨n, rfl⟩ := fibreHom_surjective c I M₀ M₁ b₀ b₁ t ht y
  exact hall n

end Fibre

/-! ### (5) Summary -/

section Summary

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {r : ℕ}

/-- **The line family.** If `(z)^D ⊆ in(I) + (M₀ z)`, then for every `M₁` there is `c ∈ K[λ]` with
`c(0) ≠ 0` such that for all `b₀, b₁`:
* `N = K[λ][1/c][z] / (I + (M(λ) z − b(λ)))` is a finite `K[λ][1/c]`-module, spanned by the
  monomials of degree `< D`;
* for every `t` with `c(t) ≠ 0`, `K[z] / (I + (M(t) z − b(t)))` is finite-dimensional, of
  dimension `dim_K N / m_t N`. -/
theorem exists_lineFamily (I : Ideal (MvPolynomial ι K)) (M₀ M₁ : Fin r → ι → K) {D : ℕ}
    (hD : (Ideal.span (Set.range (X : ι → MvPolynomial ι K))) ^ D ≤
      leadIdeal I ⊔ Ideal.span (Set.range (linForm M₀))) :
    ∃ c : Polynomial K, c.eval 0 ≠ 0 ∧ ∀ b₀ b₁ : Fin r → K,
      Submodule.span (Localization.Away c)
        ((fun α => Ideal.Quotient.mk (lineIdeal c I M₀ M₁ b₀ b₁) (monomial α 1)) ''
          (lowMon ι D : Set (ι →₀ ℕ))) = ⊤ ∧
      Module.Finite (Localization.Away c) (LineFamily c I M₀ M₁ b₀ b₁) ∧
      ∀ (t : K) (ht : c.eval t ≠ 0),
        Module.Finite K (MvPolynomial ι K ⧸ fibreIdeal I M₀ M₁ b₀ b₁ t) ∧
        Module.finrank K (LineFamily c I M₀ M₁ b₀ b₁ ⧸ ptIdeal c t ht •
          (⊤ : Submodule (Localization.Away c) (LineFamily c I M₀ M₁ b₀ b₁))) =
          Module.finrank K (MvPolynomial ι K ⧸ fibreIdeal I M₀ M₁ b₀ b₁ t) := by
  obtain ⟨c, hc0, hspan⟩ := exists_lineFamily_span I M₀ M₁ hD
  refine ⟨c, hc0, fun b₀ b₁ =>
    ⟨hspan b₀ b₁, ?_, fun t ht => ⟨?_, finrank_fibre_eq c I M₀ M₁ b₀ b₁ t ht⟩⟩⟩
  · classical
    refine ⟨⟨(lowMon ι D).image
      (fun α => Ideal.Quotient.mk (lineIdeal c I M₀ M₁ b₀ b₁) (monomial α 1)), ?_⟩⟩
    rw [Finset.coe_image]
    exact hspan b₀ b₁
  · exact finite_fibreIdeal_of_span c I M₀ M₁ b₀ b₁ t ht
      ((lowMon ι D).finite_toSet.image _) (hspan b₀ b₁)

/-- Sanity check: D10a's PID count applies to the line family. -/
example (c : Polynomial K) (hc : c ≠ 0) (I : Ideal (MvPolynomial ι K)) (M₀ M₁ : Fin r → ι → K)
    (b₀ b₁ : Fin r → K) [Module.Finite (Localization.Away c) (LineFamily c I M₀ M₁ b₀ b₁)]
    (t : K) (ht : c.eval t ≠ 0) :
    Module.finrank (Localization.Away c) (LineFamily c I M₀ M₁ b₀ b₁ ⧸
      Submodule.torsion (Localization.Away c) (LineFamily c I M₀ M₁ b₀ b₁)) ≤
      Module.finrank K (MvPolynomial ι K ⧸ fibreIdeal I M₀ M₁ b₀ b₁ t) := by
  rw [← finrank_fibre_eq c I M₀ M₁ b₀ b₁ t ht]
  exact finrank_torsion_le_finrank_fibre c hc t ht

end Summary

end BDH
