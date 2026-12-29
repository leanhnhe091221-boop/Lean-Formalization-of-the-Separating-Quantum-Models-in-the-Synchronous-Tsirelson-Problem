import SynchronousBinary.Tsirelson.EmbeddingPairs

/-! §17. Simultaneous transfer of all three families and all triangle tests. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000

namespace SynchronousBinary.Tsirelson.SpectralTest
open Filter MatrixAnalysis Corners
open scoped Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra

variable {A Γ : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [Monoid Γ] [Countable Γ]

def sym (a : A) := a + star a

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem sym_sa (a : A) : star (sym a) = sym a := by
  unfold sym
  rw [star_add,star_star,add_comm]

omit [StarRing A] [StarModule ℝ A] [Monoid Γ] in
theorem edge_countable (p q : A) (X : Γ → A) : (edge p q X).Countable :=
  (Set.countable_range _).union (Set.countable_range _)

omit [StarRing A] [StarModule ℝ A] in
theorem tests_mem {S : Set A} {p : A} (hp : p ∈ S) : p ∈ tests S :=
  Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inl hp)))

theorem transfer_triangle {p q r : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hr : IsStarProjection r) (hpq : p*q=0) (hpr : p*r=0) (hqr : q*r=0)
    (X Y Z : Γ → A) (hX : ∀ u, Arrow p q (X u)) (hY : ∀ u, Arrow q r (Y u))
    (hZ : ∀ u, Arrow p r (Z u))
    (hsq : ∀ u v, triangle (X u) (Y v) (Z (u*v)) * triangle (X u) (Y v) (Z (u*v)) =
      1 + 1 + triangle (X u) (Y v) (Z (u*v)))
    {τ : A →ₗ[ℝ] ℝ} (hτ : τ 1 = 1)
    (h : ∀ (n : ℕ) (P : Fin n → A), (∀ i, IsStarProjection (P i)) →
      MatrixApproximable (fun i j => τ (P i * P j))) :
    ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
      (P : MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ))
      (U : Γ → MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ)),
      IsStarProjection P ∧ realUltratrace d hd P = τ p ∧ U 1=P ∧
      (∀ u, Arrow P P (U u)) ∧ (∀ u v, U (u*v) = U u * U v) ∧
      ∀ u, 2 * realUltratrace d hd (U u) = τ (sym (X u) * sym (X 1)) := by
  let H (uv : Γ × Γ) := triangle (X uv.1) (Y uv.2) (Z (uv.1 * uv.2))
  let S := insert p (insert q (insert r (edge p q (sym ∘ X) ∪
    (edge q r (sym ∘ Y) ∪ (edge p r (sym ∘ Z) ∪ Set.range H)))))
  have hS : S.Countable := by
    exact ((((edge_countable p q (sym ∘ X)).union
      ((edge_countable q r (sym ∘ Y)).union
        ((edge_countable p r (sym ∘ Z)).union (Set.countable_range H)))).insert r).insert q).insert p
  obtain ⟨d,hd,⟨M⟩⟩ := match_exists hS hτ h
  obtain ⟨P,hpm,hP⟩ := M.proj (tests_mem (show p ∈ S from Set.mem_insert _ _)) hp
  obtain ⟨Q,hqm,hQ⟩ := M.proj (tests_mem (show q ∈ S from Or.inr (Or.inl rfl))) hq
  obtain ⟨R,hrm,hR⟩ := M.proj (tests_mem (show r ∈ S from Or.inr (Or.inr (Or.inl rfl)))) hr
  have hpq' := M.orthog hpm hqm hP hQ hpq
  have hpr' := M.orthog hpm hrm hP hR hpr
  have hqr' := M.orthog hqm hrm hQ hR hqr
  have subx : edge p q (sym ∘ X) ⊆ S := fun _ ha => Or.inr (Or.inr (Or.inr (Or.inl ha)))
  have suby : edge q r (sym ∘ Y) ⊆ S := fun _ ha =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))
  have subz : edge p r (sym ∘ Z) ⊆ S := fun _ ha =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))
  have subh : Set.range H ⊆ S := fun _ ha =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ha)))))
  choose X' ax mx using fun u => M.lift_arrow hp hq hpq (hX u) hP hQ hpm hqm
    (subx (Or.inl ⟨u,rfl⟩)) (subx (Or.inr ⟨u,rfl⟩))
  choose Y' ay my using fun u => M.lift_arrow hq hr hqr (hY u) hQ hR hqm hrm
    (suby (Or.inl ⟨u,rfl⟩)) (suby (Or.inr ⟨u,rfl⟩))
  choose Z' az mz using fun u => M.lift_arrow hp hr hpr (hZ u) hP hR hpm hrm
    (subz (Or.inl ⟨u,rfl⟩)) (subz (Or.inr ⟨u,rfl⟩))
  have hm (u v) : X' u * Y' v = Z' (u*v) := by
    apply triangle_product (ax u) (ay v) (az (u*v)) hpq' hqr' hpr'
    apply M.quadratic (subh ⟨(u,v),rfl⟩) _ (hsq u v)
    · exact M.R.add_mem (M.R.add_mem (mx u) (my v)) (mz (u*v))
    · change star (sym (X u)+sym (Y v)+sym (Z (u*v))) = _
      rw [star_add,star_add,sym_sa,sym_sa,sym_sa]
      rfl
  obtain ⟨U,h1,harr,hmul,hxu,_,_⟩ := corner_representation X' Y' Z' ax ay az hm
  refine ⟨d,hd,P,U,hP,?_,h1,harr,hmul,?_⟩
  · have hc := M.gram hpm hpm
    rwa [hP.isSelfAdjoint.star_eq,hP.isIdempotentElem.eq,
      hp.isSelfAdjoint.star_eq,hp.isIdempotentElem.eq] at hc
  · intro u
    have htr (x y) : realUltratrace d hd (x*y) = realUltratrace d hd (y*x) :=
      congrArg Complex.re (matrixUltratrace_mul_comm d hd (hyperfilter ℕ) x y)
    have hst (x) : realUltratrace d hd (star x) = realUltratrace d hd x := by
      change (matrixUltratrace d hd (hyperfilter ℕ) (star x)).re = (matrixUltratrace d hd (hyperfilter ℕ) x).re
      rw [matrixUltratrace_star]
      rfl
    rw [hxu]
    refine (corner_trace (ax u) (ax 1) hpq' (realUltratrace d hd).toAddMonoidHom htr hst).symm.trans ?_
    have hc := M.gram (mx u) (mx 1)
    simp only [star_add,star_star,add_comm (star (X u)),add_comm (star (X' u))] at hc
    exact hc

end SynchronousBinary.Tsirelson.SpectralTest
