import SynchronousBinary.Six.Pencils.SixPencilAtoms

/-! Single and mixed corner moments of two disjoint labelled diagonals. The label
values may be chosen disjoint across the two copies. At a mixed pole we test the
sum of the two coordinate projections, not a putative product of commuting effects. -/
noncomputable section
namespace SynchronousBinary.Six
variable {I J A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]

/-- Scalar diagonal matrix unit at `i`. -/
def atom [DecidableEq J] (i : J) : J → ℝ := fun k => if k = i then 1 else 0

@[simp] theorem atom_sq [DecidableEq J] (i : J) : atom i * atom i = atom i := by
  funext k
  by_cases hk : k = i <;> simp [atom, hk]

@[simp] theorem atoms_sum [Fintype J] [DecidableEq J] : (∑ i : J, atom i) = 1 := by
  funext k
  simp [atom, Finset.sum_apply]

/-- Traces of the off-diagonal entries of a compression, in cyclic order. -/
def blockPair (τ : A →ₗ[ℝ] ℝ) (c e f : A) : ℝ := τ (e*c*f*c)

theorem blockPair_symm (τ : A →ₗ[ℝ] ℝ) (hτ : ∀ x y, τ (x*y) = τ (y*x))
    (c e f : A) : blockPair τ c e f = blockPair τ c f e := by
  simpa only [blockPair, mul_assoc] using hτ (e*c) (f*c)

/-- The same cyclic word can be read as a corner product. -/
theorem corner_pair (τ : A →ₗ[ℝ] ℝ) (hτ : ∀ x y, τ (x*y) = τ (y*x))
    (c e f : A) (hc : c*c = c) : τ ((c*e*c)*(c*f*c)) = blockPair τ c e f := by
  have h : (c*e*c)*(c*f*c) = c*(e*c*f*c) := by
    calc _ = c*e*(c*c)*f*c := by simp only [mul_assoc]
         _ = _ := by rw [hc]; simp only [mul_assoc]
  rw [h, hτ c, blockPair, mul_assoc (e*c*f), hc]

private theorem square_pair (τ : A →ₗ[ℝ] ℝ) (hτ : ∀ x y, τ (x*y) = τ (y*x))
    (c e : A) (he : e*e = e) : τ ((e*c*e)^2) = blockPair τ c e e := by
  rw [sq, corner_pair τ hτ _ _ _ he]
  simpa only [blockPair, mul_assoc] using hτ c (e*c*e)

def leftD (x : I ⊕ I → ℝ) : I ⊕ I → ℝ := Sum.elim (fun i => x (.inl i)) (fun _ => 0)
def rightD (x : I ⊕ I → ℝ) : I ⊕ I → ℝ := Sum.elim (fun _ => 0) (fun i => x (.inr i))

@[simp] theorem leftD_add_rightD (x : I ⊕ I → ℝ) : leftD x + rightD x = x := by
  funext k
  cases k <;> simp [leftD, rightD]

private theorem hit_left [DecidableEq I] (x : I ⊕ I → ℝ) (hx : Function.Injective x)
    (hn : ∀ k, x k ≠ 0) (i : I) :
    hit ((1 : ℝ) • leftD x + (0 : ℝ) • rightD x) (x (.inl i)) = atom (.inl i) := by
  funext k
  cases k <;> simp [leftD, hit, atom, hx.eq_iff, Ne.symm (hn (.inl i))]

private theorem hit_right [DecidableEq I] (x : I ⊕ I → ℝ) (hx : Function.Injective x)
    (hn : ∀ k, x k ≠ 0) (j : I) :
    hit ((0 : ℝ) • leftD x + (1 : ℝ) • rightD x) (x (.inr j)) = atom (.inr j) := by
  funext k
  cases k <;> simp [rightD, hit, atom, hx.eq_iff, Ne.symm (hn (.inr j))]

private theorem hit_both [DecidableEq I] (x : I ⊕ I → ℝ) (hx : Function.Injective x)
    (hn : ∀ k, x k ≠ 0) (i j : I) :
    hit ((x (.inl i))⁻¹ • leftD x + (x (.inr j))⁻¹ • rightD x) 1 = atom (.inl i) + atom (.inr j) := by
  funext k
  cases k <;> simp [leftD, rightD, hit, atom, inv_mul_eq_one₀ (hn _), hx.eq_iff, eq_comm]

/-- The two individual quadratic moments and the mixed trace are all recovered from
one realization of the real pencil. -/
theorem recover_two_atoms [Fintype I] [DecidableEq I]
    (F : (I ⊕ I → ℝ) →ₐ[ℝ] A) (G : (I ⊕ I → ℝ) →ₐ[ℝ] B) (x : I ⊕ I → ℝ)
    (hx : Function.Injective x) (hn : ∀ k, x k ≠ 0)
    {τ : A →ₗ[ℝ] ℝ} {σ : B →ₗ[ℝ] ℝ} (hτ : ∀ a b, τ (a*b) = τ (b*a))
    (hσ : ∀ a b, σ (a*b) = σ (b*a)) {c : A} {c' : B}
    (h : PencilLaws τ σ (F (leftD x)) (F (rightD x)) c (G (leftD x)) (G (rightD x)) c')
    (i j : I) :
    let L := atom (Sum.inl (β := I) i)
    let R := atom (Sum.inr (α := I) j)
    blockPair τ c (F L) (F L) = blockPair σ c' (G L) (G L) ∧
    blockPair τ c (F R) (F R) = blockPair σ c' (G R) (G R) ∧
    blockPair τ c (F L) (F R) = blockPair σ c' (G L) (G R) := by
  let L := atom (Sum.inl (β := I) i)
  let R := atom (Sum.inr (α := I) j)
  have extract (u v l : ℝ) (e : I ⊕ I → ℝ) (he : hit (u • leftD x + v • rightD x) l = e)
      (he2 : e*e = e) : blockPair τ c (F e) (F e) = blockPair σ c' (G e) (G e) := by
    have hs := pole_block_square F G _ _ h u v l
    dsimp only at hs
    rw [he, square_pair τ hτ _ _ (by rw [← map_mul, he2]),
      square_pair σ hσ _ _ (by rw [← map_mul, he2])] at hs
    exact hs
  have hL := extract 1 0 (x (.inl i)) L (hit_left x hx hn i) (atom_sq _)
  have hR := extract 0 1 (x (.inr j)) R (hit_right x hx hn j) (atom_sq _)
  have hLR : (L+R)*(L+R) = L+R := by
    funext k
    cases k with
    | inl t => by_cases ht : t = i <;> simp [L, R, atom, ht]
    | inr t => by_cases ht : t = j <;> simp [L, R, atom, ht]
  have he := extract _ _ _ (L+R) (hit_both x hx hn i j) hLR
  have symF := blockPair_symm τ hτ c (F R) (F L)
  have symG := blockPair_symm σ hσ c' (G R) (G L)
  refine ⟨hL, hR, ?_⟩
  change blockPair τ c (F L) (F R) = blockPair σ c' (G L) (G R)
  simp only [blockPair, map_add, mul_add, add_mul] at *
  linarith

end SynchronousBinary.Six
