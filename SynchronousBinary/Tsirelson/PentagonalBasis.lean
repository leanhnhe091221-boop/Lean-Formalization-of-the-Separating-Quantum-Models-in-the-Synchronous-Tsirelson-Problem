import SynchronousBinary.Tsirelson.PentagonalSimilarity

/-! Real orthogonal basis adapted simultaneously to the centered
multiplier and its ordered spectral projections. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.AppendixB


open Band Matrix
open scoped Matrix

theorem centeredK_symm (c : Edges) : (centeredK c)ᵀ = centeredK c := by
  have hd : (DPhys 2)ᵀ = DPhys 2 := Matrix.diagonal_transpose _
  simp only [centeredK,KPhys,Response.multiplier,Matrix.transpose_sub,Matrix.transpose_add,
    Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_one,hd,TPhys_symm,RPhys_symm]
  rw [add_comm (RPhys 2 * TPhys 2)]

private theorem unit_column (Y : Phys) (hy : Y ≠ 0) :
    ∃ (j : Fin 5) (a : ℝ), (∑ k, (a * Y k j) ^ 2) = 1 := by
  obtain ⟨i,j,hij⟩ : ∃ i j, Y i j ≠ 0 := by
    by_contra! h
    exact hy (Matrix.ext h)
  let z := ∑ k, Y k j ^ 2
  have hz : 0 < z :=
    Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hij⟩
  refine ⟨j,(Real.sqrt z)⁻¹,?_⟩
  simp only [mul_pow,←Finset.mul_sum,inv_pow,Real.sq_sqrt hz.le]
  exact inv_mul_cancel₀ hz.ne'

private theorem orthogonal_of_eigen (A U : Phys) (k : Fin 5 → ℝ) (hk : Function.Injective k)
    (ha : Aᵀ = A) (he : A * U = U * Matrix.diagonal k)
    (hn : ∀ i, (∑ l, U l i ^ 2) = 1) : Uᵀ * U = 1 := by
  have ht := congrArg Matrix.transpose he
  rw [Matrix.transpose_mul,ha,Matrix.transpose_mul,Matrix.diagonal_transpose] at ht
  have h : Matrix.diagonal k * (Uᵀ * U) = Uᵀ * U * Matrix.diagonal k := by
    rw [← Matrix.mul_assoc,← ht,Matrix.mul_assoc,he,←Matrix.mul_assoc]
  ext i j
  by_cases hne : i = j
  · subst j
    simpa [Matrix.mul_apply,sq] using hn i
  have h' := congrArg (fun X : Phys => X i j) h
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm _ (k j)] at h'
  rw [Matrix.one_apply_ne hne]
  exact (mul_eq_zero.mp (show (k i - k j) * (Uᵀ * U) i j = 0 by
    rw [sub_mul,h',sub_self])).resolve_left (sub_ne_zero.mpr (hk.ne hne))

theorem orthogonal_basis (A : Phys) (k : Fin 5 → ℝ) (P : Fin 5 → Phys)
    (hk : Function.Injective k) (ha : Aᵀ = A)
    (hp : ∀ i, P i ≠ 0) (he : ∀ i, A * P i = k i • P i)
    (ho : ∀ i j, P i * P j = if i = j then P i else 0) :
    ∃ U : Phys, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      Uᵀ * A * U = Matrix.diagonal k ∧
      ∀ i, U * Matrix.single i i 1 * Uᵀ = P i := by
  choose j a hn using fun i => unit_column (P i) (hp i)
  let U : Phys := Matrix.of fun l i => a i * P i l (j i)
  have mulU (M : Phys) (l i : Fin 5) : (M * U) l i = a i * (M * P i) l (j i) := by
    simp only [Matrix.mul_apply,U,Matrix.of_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  have hu : A * U = U * Matrix.diagonal k := by
    ext l i
    rw [mulU,he,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul]
    dsimp [U]
    ring
  have h := orthogonal_of_eigen A U k hk ha hu hn
  have h' := mul_eq_one_comm.mp h
  refine ⟨U,h,h',?_,?_⟩
  · rw [Matrix.mul_assoc,hu,← Matrix.mul_assoc,h,one_mul]
  · intro i
    have hmul : P i * U = U * Matrix.single i i 1 := by
      ext l r
      rw [mulU,ho]
      by_cases hir : i = r
      · subst r; simp [Matrix.mul_apply,Matrix.single_apply,U]
      simp [Matrix.mul_apply,hir]
    rw [← hmul,Matrix.mul_assoc,h',mul_one]

theorem ordered_basis {u : Inputs} {c : Edges} (hc : u.c = coeffs c)
    (hp : (realK u).charpoly.roots = Finset.univ.val.map u.t) :
    ∃ U : Phys, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      Uᵀ * centeredK c * U = Matrix.diagonal (fun i => u.t (order i)) ∧
      ∀ i, U * (Matrix.single i i 1 - (1/5:ℝ) • (1:Phys)) * Uᵀ =
        sim.symm (centerE u i) := by
  obtain ⟨_,_,ht,ho,he,_⟩ := spectral_resolution u hp
  let P (i : Fin 5) := sim.symm (spectral u (order i))
  have hP (i : Fin 5) : P i ≠ 0 := by
    intro h
    have hz := congrArg sim h
    simp [P] at hz
    have hh := ht (order i)
    simp [hz] at hh
  have hQ (i : Fin 5) : centeredK c * P i = u.t (order i) • P i := by
    apply sim.injective
    rw [map_mul,sim_centeredK hc,map_smul]
    simp only [P,AlgEquiv.apply_symm_apply,he]
  have hR (i j : Fin 5) : P i * P j = if i = j then P i else 0 := by
    unfold P
    rw [←map_mul,ho,apply_ite sim.symm,map_zero]
    simp only [order_bijective.injective.eq_iff]
  obtain ⟨U,hU,hU',hK,hE⟩ := orthogonal_basis (centeredK c) _ P
    (u.roots_strictMono.injective.comp order_bijective.injective) (centeredK_symm c) hP hQ hR
  refine ⟨U,hU,hU',hK,fun i => ?_⟩
  rw [mul_sub,sub_mul,hE,mul_smul_comm,mul_one,smul_mul_assoc,hU',centerE,
    map_sub,map_smul,map_one]

end SynchronousBinary.Tsirelson.AppendixB
