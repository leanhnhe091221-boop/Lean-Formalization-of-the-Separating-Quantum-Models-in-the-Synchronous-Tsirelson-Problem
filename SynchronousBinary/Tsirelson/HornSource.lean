import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Nested coordinate subspaces in the column space of the flag matrix. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn.FlagRank

def source (D : ℕ) (G : Type) [Fintype G] (j : Fin 3) (p : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ ((Fin 3 × Fin D) × G)) where
  carrier := {x | ∀ i : (Fin 3 × Fin D) × G,
    ¬ (i.1.1 = j ∧ i.1.2.val < p) → x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    exact (PiLp.add_apply _ _ _ _).trans (by rw [hx _ hi,hy _ hi,add_zero])
  smul_mem' := by
    intro z x hx i hi
    simp [hx _ hi]

variable {D : ℕ} {G : Type} [Fintype G]

lemma source_zero {j : Fin 3} {p : ℕ} {i : (Fin 3 × Fin D) × G}
    (h : ¬ (i.1.1 = j ∧ i.1.2.val < p)) (x) (hx : x ∈ source D G j p) :
    x i = 0 := hx i h

lemma source_mono (j : Fin 3) : Monotone (source D G j) := by
  intro p q hp x hx i hi
  exact hx i (fun h => hi ⟨h.1,h.2.trans_le hp⟩)

def sourceEquiv (j : Fin 3) (p : ℕ) (hp : p ≤ D) :
    source D G j p ≃ₗ[ℂ] (Fin p × G → ℂ) where
  toFun x a := x.val ((j,Fin.castLE hp a.1),a.2)
  invFun y :=
    ⟨WithLp.toLp 2 (fun i : (Fin 3 × Fin D) × G =>
      if h : i.1.1 = j ∧ i.1.2.val < p then y (⟨i.1.2.val,h.2⟩,i.2) else 0),
      fun i hi => dif_neg hi⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    apply Subtype.ext
    ext ⟨⟨a,b⟩,c⟩
    change (if h : a = j ∧ b.val < p then
      x.val ((j,Fin.castLE hp ⟨b.val,h.2⟩),c) else 0) = x.val ((a,b),c)
    split
    · next h => obtain ⟨rfl,_⟩ := h; rfl
    · next h => exact (x.property _ h).symm
  right_inv y := by
    ext ⟨a,b⟩
    change (if h : j = j ∧ a.val < p then y (⟨a.val,h.2⟩,b) else 0) = y (a,b)
    rw [dif_pos ⟨rfl,a.isLt⟩]

lemma source_finrank (j : Fin 3) (p : ℕ) (hp : p ≤ D) :
    Module.finrank ℂ (source D G j p) = p * Fintype.card G := by
  rw [(sourceEquiv j p hp).finrank_eq]
  simp

end SynchronousBinary.Tsirelson.Weighted.Horn.FlagRank
