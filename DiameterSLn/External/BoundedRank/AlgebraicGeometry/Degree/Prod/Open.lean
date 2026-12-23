import DiameterSLn.External.BoundedRank.AlgebraicGeometry.Degree.LineFamily

/-!
# Products: the leading-form condition is open

For a fixed ideal `I` and degree `D`, the set of matrices `M` with `(x)^D ⊆ in(I) + (M x)` contains
the non-vanishing set of a polynomial in the entries of `M` which does not vanish at a given `M₀` of
the set.

Proof: at `M₀` every monomial `x^α` of degree `D` is `v_α + ∑ᵢ Q_{α i} (M₀ x)ᵢ` with
`v_α ∈ in(I)` and `Q_{α i}` homogeneous of degree `D − 1`; for another `M`, this reads
`x^α − ∑_γ B(M)_{α γ} x^γ ∈ in(I) + (M x)` with `B(M)` linear in `M` and `B(M₀) = 0`; where
`det (1 − B(M)) ≠ 0` (Cramer) every monomial of degree `D` lies in `in(I) + (M x)`.
-/

open MvPolynomial

namespace BDH

section LeadOpen

variable {K : Type*} [Field K] {ι : Type*}

/-- `comp_n (a * g) = comp_{n-e}(a) * g` for `g` homogeneous of degree `e`. -/
theorem homogeneousComponent_mul_of_isHomogeneous (a g : MvPolynomial ι K) {e : ℕ}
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

/-- `in(I)` is a homogeneous ideal: the homogeneous components of its elements lie in it. -/
theorem homogeneousComponent_mem_leadIdeal_of_mem {I : Ideal (MvPolynomial ι K)}
    {q : MvPolynomial ι K} (hq : q ∈ leadIdeal I) (n : ℕ) :
    homogeneousComponent n q ∈ leadIdeal I := by
  suffices key : ∀ a, homogeneousComponent n (a * q) ∈ leadIdeal I by simpa using key 1
  rw [leadIdeal] at hq
  induction hq using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨h, hh, rfl⟩ := hg
    intro a
    rw [homogeneousComponent_mul_of_isHomogeneous a _ (homogeneousComponent_isHomogeneous _ h) n]
    split_ifs
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨h, hh, rfl⟩)
    · exact zero_mem _
  | zero => intro a; simp
  | add x y _ _ hx hy => intro a; rw [mul_add, map_add]; exact add_mem (hx a) (hy a)
  | smul b x _ hx => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hx (a * b)

/-- A homogeneous polynomial of degree `D` is the sum of its monomials of degree `D`. -/
theorem eq_sum_monomial_of_isHomogeneous {s : Finset (ι →₀ ℕ)}
    {D : ℕ} (hs : ∀ α, α ∈ s ↔ α.degree = D) {f : MvPolynomial ι K} (hf : f.IsHomogeneous D) :
    f = ∑ γ : s, monomial (γ : ι →₀ ℕ) (f.coeff γ) := by
  have hsupp : f ∈ restrictSupport K (s : Set _) := by
    rw [mem_restrictSupport_iff]
    intro x hx
    rw [Finset.mem_coe, hs]
    by_contra hne
    exact (mem_support_iff.1 hx) (hf.coeff_eq_zero hne)
  conv_lhs => rw [eq_sum_monomial_of_mem_restrictSupport hsupp]
  exact (Finset.sum_coe_sort s _).symm

variable [Fintype ι]

/-- **Homogeneous representation at `M₀`.** If `(x)^D ⊆ in(I) + (M₀ x)`, every monomial of degree
`D` is `v + ∑ᵢ Qᵢ · (M₀ x)ᵢ` with `v ∈ in(I)` and `∑ᵢ Qᵢ ℓᵢ` homogeneous of degree `D` for all
linear forms `ℓ`. -/
theorem exists_hom_rep_of_lead {I : Ideal (MvPolynomial ι K)} {r : ℕ} {M₀ : Fin r → ι → K}
    {D : ℕ} (hD : (Ideal.span (Set.range (X : ι → MvPolynomial ι K))) ^ D ≤
      leadIdeal I ⊔ Ideal.span (Set.range (linForm M₀)))
    (α : ι →₀ ℕ) (hα : α.degree = D) :
    ∃ v ∈ leadIdeal I, ∃ Q : Fin r → MvPolynomial ι K,
      monomial α 1 = v + ∑ i, Q i * linForm M₀ i ∧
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
    rw [homogeneousComponent_mul_of_isHomogeneous _ _ hL]
    simp only [hQdef]
    split_ifs <;> simp
  refine ⟨homogeneousComponent D h, homogeneousComponent_mem_leadIdeal_of_mem hh D, Q, ?_, ?_⟩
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

/-- **Openness of the leading-form condition** (used in step 7). If `(x)^D ⊆ in(I) + (M₀ x)`,
there is a polynomial `h` in the entries of `M`, nonzero at `M₀`, such that `(x)^D ⊆ in(I) +
(M x)` whenever `h(M) ≠ 0`. -/
theorem exists_ne_zero_lead_open (I : Ideal (MvPolynomial ι K)) {r : ℕ} {M₀ : Fin r → ι → K}
    {D : ℕ} (hD : (Ideal.span (Set.range (X : ι → MvPolynomial ι K))) ^ D ≤
      leadIdeal I ⊔ Ideal.span (Set.range (linForm M₀))) :
    ∃ h : MvPolynomial (Fin r × ι) K, eval (fun p => M₀ p.1 p.2) h ≠ 0 ∧
      ∀ M : Fin r → ι → K, eval (fun p => M p.1 p.2) h ≠ 0 →
        (Ideal.span (Set.range (X : ι → MvPolynomial ι K))) ^ D ≤
          leadIdeal I ⊔ Ideal.span (Set.range (linForm M)) := by
  classical
  set s : Finset (ι →₀ ℕ) := (lowMon ι (D + 1)).filter (fun α => α.degree = D) with hsdef
  have hs : ∀ α, α ∈ s ↔ α.degree = D := fun α => by
    simp only [hsdef, Finset.mem_filter, mem_lowMon]
    omega
  have hrep : ∀ α : s, ∃ v ∈ leadIdeal I, ∃ Q : Fin r → MvPolynomial ι K,
      monomial (α : ι →₀ ℕ) 1 = v + ∑ i, Q i * linForm M₀ i ∧
      ∀ M' : Fin r → ι → K, (∑ i, Q i * linForm M' i).IsHomogeneous D :=
    fun α => exists_hom_rep_of_lead hD α ((hs α).1 α.2)
  choose v hv Q h1 h2 using hrep
  set P : s → s → MvPolynomial (Fin r × ι) K := fun α γ =>
    ∑ i, ∑ j, C ((Q α i * X j).coeff (γ : ι →₀ ℕ)) * X (i, j) with hPdef
  have hP : ∀ (M : Fin r → ι → K) α γ, eval (fun p => M p.1 p.2) (P α γ) =
      (∑ i, Q α i * linForm M i).coeff (γ : ι →₀ ℕ) := by
    intro M α γ
    simp only [hPdef, map_sum, map_mul, eval_C, eval_X, linForm, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, coeff_C_mul, mul_comm]
  set e : (Fin r → ι → K) → Matrix s s K := fun M α γ =>
    (∑ i, Q α i * linForm M i).coeff (γ : ι →₀ ℕ) with hedef
  set A : Matrix s s (MvPolynomial (Fin r × ι) K) :=
    1 - ((e M₀).map C - Matrix.of P) with hAdef
  have hA : ∀ M : Fin r → ι → K,
      (eval (fun p => M p.1 p.2)).mapMatrix A = 1 - (e M₀ - e M) := by
    intro M
    ext α γ
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    simp only [hAdef, Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp [hP, hedef]
  have hdet : ∀ M : Fin r → ι → K, eval (fun p => M p.1 p.2) A.det = (1 - (e M₀ - e M)).det :=
    fun M => by rw [RingHom.map_det, hA]
  refine ⟨A.det, ?_, fun M hM => ?_⟩
  · rw [hdet, sub_self, sub_zero, Matrix.det_one]
    exact one_ne_zero
  set T := leadIdeal I ⊔ Ideal.span (Set.range (linForm M))
  set AM : Matrix s s K := 1 - (e M₀ - e M) with hAM
  have hw : ∀ α : s, ∑ γ : s, monomial (γ : ι →₀ ℕ) (AM α γ) ∈ T := by
    intro α
    have e1 : ∑ γ : s, monomial (γ : ι →₀ ℕ) (AM α γ) =
        monomial (α : ι →₀ ℕ) 1 - ∑ γ : s, monomial (γ : ι →₀ ℕ) (e M₀ α γ) +
          ∑ γ : s, monomial (γ : ι →₀ ℕ) (e M α γ) := by
      simp only [hAM, Matrix.sub_apply, Matrix.one_apply, map_sub, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single α (fun γ _ hγ => by rw [ite_eq_right (Ne.symm hγ), monomial_zero])
        (by simp)]
      rw [ite_eq_left rfl]
      ring
    have e2 : ∑ γ : s, monomial (γ : ι →₀ ℕ) (e M₀ α γ) = ∑ i, Q α i * linForm M₀ i :=
      (eq_sum_monomial_of_isHomogeneous hs (h2 α M₀)).symm
    have e3 : ∑ γ : s, monomial (γ : ι →₀ ℕ) (e M α γ) = ∑ i, Q α i * linForm M i :=
      (eq_sum_monomial_of_isHomogeneous hs (h2 α M)).symm
    rw [e1, e2, e3, h1 α, add_sub_cancel_right]
    refine add_mem (Ideal.mem_sup_left (hv α)) (Ideal.mem_sup_right ?_)
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hunit : IsUnit AM.det := by
    rw [isUnit_iff_ne_zero, hAM, ← hdet]
    exact hM
  have hinv := Matrix.nonsing_inv_mul AM hunit
  refine pow_span_X_le_of_monomial fun γ' hγ' => ?_
  set γ : s := ⟨γ', (hs γ').2 hγ'⟩
  have : monomial (γ : ι →₀ ℕ) (1 : K) =
      ∑ α : s, AM⁻¹ γ α • ∑ β : s, monomial (β : ι →₀ ℕ) (AM α β) := by
    symm
    calc ∑ α : s, AM⁻¹ γ α • ∑ β : s, monomial (β : ι →₀ ℕ) (AM α β)
        = ∑ β : s, monomial (β : ι →₀ ℕ) ((AM⁻¹ * AM) γ β) := by
          simp only [Finset.smul_sum, smul_monomial, smul_eq_mul, Matrix.mul_apply, map_sum]
          exact Finset.sum_comm
      _ = monomial (γ : ι →₀ ℕ) 1 := by
          rw [hinv, Finset.sum_eq_single γ (fun β _ hβ => by
            rw [Matrix.one_apply, ite_eq_right (Ne.symm hβ), monomial_zero]) (by simp)]
          simp
  change monomial (γ : ι →₀ ℕ) (1 : K) ∈ T
  rw [this]
  exact Ideal.sum_mem _ fun α _ => Submodule.smul_of_tower_mem _ _ (hw α)

end LeadOpen

end BDH
