import SynchronousBinary.Tsirelson.ArithmeticHilbert
import SynchronousBinary.Tsirelson.ArithmeticDirection

/-! Avoid the finitely many candidate factorizations at the base of a
multivariate specialization. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter Polynomial

variable {J ι : Type*}

abbrev Parameters (J : Type*) := J → ℕ
abbrev RationalParameters (J : Type*) := MvPolynomial J ℚ
def evalAt (b : Parameters J) : RationalParameters J →+* ℚ :=
  MvPolynomial.eval (fun j => (b j : ℚ))

def affinePoint (a d : Parameters J) (n : ℕ) : Parameters J := fun j => a j + n * d j

theorem coset_rational (P : RationalParameters J) (hP : P ≠ 0) (m : ℕ) (hm : 0 < m) :
    ∃ a : Parameters J, (∀ j, a j ≡ 1 [MOD m]) ∧ evalAt a P ≠ 0 := by
  let f (l : ℕ) := ((1 + l * m : ℕ) : ℚ)
  have hf : (Set.range f).Infinite := by
    apply Set.infinite_range_of_injective
    intro k l h
    exact Nat.eq_of_mul_eq_mul_right hm (Nat.add_left_cancel (Nat.cast_injective h))
  by_contra! he
  apply hP
  apply MvPolynomial.funext_set (fun _ => Set.range f) (fun _ => hf)
  intro x hx
  have ht (i : J) : ∃ u, f u = x i := hx i (Set.mem_univ _)
  choose u hu using ht
  have hmod (i : J) : 1 + u i * m ≡ 1 [MOD m] := by
    simp
  rw [← show (fun i => f (u i)) = x from _root_.funext hu,map_zero]
  exact he (fun i => 1 + u i * m) hmod

/-- A monic polynomial built from prescribed lower coefficients. -/
def monicFrom {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) : R[X] :=
  ∑ i ∈ Finset.range (d+1), C (if i = d then 1 else c i) * X^i

theorem monicFrom.coeff {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (j : ℕ) :
    (monicFrom d c).coeff j = if j ≤ d then (if j = d then 1 else c j) else 0 := by
  simp only [monicFrom,finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range,
    Nat.lt_succ_iff]

theorem monicFrom.spec {R : Type*} [CommRing R] [Nontrivial R] (d : ℕ) (c : ℕ → R) :
    (monicFrom d c).Monic ∧ (monicFrom d c).natDegree = d := by
  have hle : (monicFrom d c).natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [monicFrom.coeff,if_neg hj.not_ge]
  have he : (monicFrom d c).coeff d = 1 := by simp [monicFrom.coeff]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one d hle he,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [he]; exact one_ne_zero)⟩

theorem monicFrom.specialize {d : ℕ} (c : ℕ → RationalParameters J) (b : Parameters J)
    {p : ℚ[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (hc : ∀ j, evalAt b (c j) = p.coeff j) :
    (monicFrom d c).map (evalAt b) = p := by
  ext j
  rw [coeff_map,monicFrom.coeff]
  split
  · split
    · next hj =>
        rw [map_one,hj,← hd,hp.coeff_natDegree]
    · exact hc _
  next h =>
    rw [map_zero,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge h))]

theorem avoid_decompositions [Fintype ι] (P : Polynomial (RationalParameters J))
    (hP : P.Monic) (hi : Irreducible P) (Q : Finset ι → Polynomial (RationalParameters J))
    (hQ : ∀ s, (Q s).Monic ∧ (Q s).natDegree = s.card)
    (E : RationalParameters J) (hE : E ≠ 0) (m : ℕ) (hm : 0 < m) :
    ∃ a : Parameters J, (∀ j, a j ≡ 1 [MOD m]) ∧ evalAt a E ≠ 0 ∧
      ∀ s t : Finset ι, (Q s).map (evalAt a) * (Q t).map (evalAt a) = P.map (evalAt a) →
        s.card = 0 ∨ t.card = 0 := by
  classical
  let I := {p : Finset ι × Finset ι // p.1.card ≠ 0 ∧ p.2.card ≠ 0}
  have hne (i : I) : Q i.val.1 * Q i.val.2 ≠ P := by
    intro he
    have ht := (hP.irreducible_iff_natDegree.mp hi).2 _ _
      (hQ _).1 (hQ _).1 he
    rw [(hQ _).2,(hQ _).2] at ht
    exact ht.elim i.property.1 i.property.2
  have he (i : I) : ∃ j, (Q i.val.1 * Q i.val.2).coeff j - P.coeff j ≠ 0 := by
    by_contra! h
    exact hne i (Polynomial.ext (fun j => sub_eq_zero.mp (h j)))
  choose j hj using he
  let F (i : I) := (Q i.val.1 * Q i.val.2).coeff (j i) - P.coeff (j i)
  obtain ⟨a,ha,h⟩ := coset_rational (E * ∏ i, F i)
    (mul_ne_zero hE (Finset.prod_ne_zero_iff.mpr fun i _ => hj i)) m hm
  rw [_root_.map_mul,_root_.map_prod] at h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
  refine ⟨a,ha,h₁,?_⟩
  intro s t heq
  by_contra! hst
  let i : I := ⟨(s,t),hst⟩
  have h0 := Finset.prod_ne_zero_iff.mp h₂ i (Finset.mem_univ _)
  apply h0
  change evalAt a ((Q s * Q t).coeff (j i) - P.coeff (j i)) = 0
  rw [_root_.map_sub,← coeff_map,← coeff_map,Polynomial.map_mul,heq,sub_self]

end SynchronousBinary.Tsirelson.Word
