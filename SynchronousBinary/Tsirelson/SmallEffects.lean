import SynchronousBinary.Tsirelson.SmallPair
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

/-! Compress two projections to a common reducing space. The third projection
compresses to an effect. Its diagonal moment is *linear*, so it can be
replaced by a convex combination of projections in this smaller space.
The spectral cube argument is adapted from FiveEffects.effect_hull. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open MatrixAnalysis Matrix
open scoped CStarAlgebra MatrixOrder ComplexOrder Matrix.Norms.L2Operator Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {d r : ℕ}

private theorem effect_matrix_hull {x : CMatrix d} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    x ∈ convexHull ℝ {p : CMatrix d | IsStarProjection p} := by
  let S := spectrum ℝ x
  let : Fintype S := x.finite_real_spectrum.fintype
  let L : (S → ℝ) →ₐ[ℝ] C(S,ℝ) := {
    toFun f := ⟨f,continuous_of_discreteTopology⟩
    map_one' := rfl
    map_zero' := rfl
    map_mul' _ _ := rfl
    map_add' _ _ := rfl
    commutes' _ := rfl }
  let Φ := (cfcHom (R := ℝ) h₀.isSelfAdjoint).toAlgHom.comp L
  have h : (fun s : S => s.val) ∈ convexHull ℝ
      (Set.univ.pi (fun _ : S => ({0,1} : Set ℝ))) := by
    apply mem_convexHull_pi
    intro i _
    rw [convexHull_pair,segment_eq_Icc zero_le_one]
    exact ⟨spectrum_nonneg_of_nonneg h₀ i.property,
      (CFC.le_one_iff (R := ℝ) x h₀.isSelfAdjoint).mp h₁ _ i.property⟩
  have hid : Φ (fun i : S => i.val) = x := cfcHom_id (R := ℝ) h₀.isSelfAdjoint
  rw [← hid]
  refine (convexHull_min (s := Set.univ.pi (fun _ : S => ({0,1} : Set ℝ))) ?_
    ((convex_convexHull ℝ {p : CMatrix d | IsStarProjection p}).linear_preimage
      Φ.toLinearMap)) h
  intro f hf
  have sq : f*f=f := by
    funext i
    rcases hf i (Set.mem_univ _) with e|e <;> simp [show f i = _ from e]
  apply subset_convexHull ℝ {p : CMatrix d | IsStarProjection p}
  exact ⟨show Φ f * Φ f = Φ f by rw [←map_mul,sq],
    (show IsSelfAdjoint (L f) from IsSelfAdjoint.all _).map (cfcHom (R := ℝ) h₀.isSelfAdjoint)⟩

private def shiftThird (P : Fin 3 → CMatrix r) (X : CMatrix r) : Moments (Fin 3) :=
  fun i j => (if i = 2 then (if j = 2 then X else X * P j)
    else if j = 2 then P i * X else P i * P j).trace.re / r

private theorem shiftThird_mem (P : Fin 3 → CMatrix r)
    (hp : ∀ i, i ≠ 2 → IsStarProjection (P i))
    (hx : 0 ≤ P 2) (hx' : P 2 ≤ 1) (C : Set (Moments (Fin 3))) (hc : Convex ℝ C)
    (base : ∀ Q : Fin 3 → CMatrix r, (∀ i, IsStarProjection (Q i)) → matrixMoments Q ∈ C) :
    shiftThird P (P 2) ∈ C := by
  let S := {X : CMatrix r | shiftThird P X ∈ C}
  have hs : Convex ℝ S := by
    intro X hX Y hY a b ha hb hab
    change shiftThird P _ ∈ C
    have he : shiftThird P (a • X + b • Y) = a • shiftThird P X + b • shiftThird P Y := by
      funext i j
      simp only [shiftThird, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> first | (rw [← add_mul, hab, one_mul]) |
        (simp [add_mul, mul_add, Matrix.trace_add, Matrix.trace_smul, Complex.real_smul]; ring)
    rw [he]
    exact hc hX hY ha hb hab
  suffices h : {p : CMatrix r | IsStarProjection p} ⊆ S from
    convexHull_min h hs (effect_matrix_hull hx hx')
  intro X hX
  change IsStarProjection X at hX
  change shiftThird P X ∈ C
  let Q (i : Fin 3) := if i = 2 then X else P i
  have hQ : ∀ i, IsStarProjection (Q i) := by
    intro i
    unfold Q
    split
    · exact hX
    · exact hp i ‹_›
  have he : shiftThird P X = matrixMoments Q := by
    funext i j
    unfold shiftThird matrixMoments Q
    split_ifs <;> simp only [hX.isIdempotentElem.eq]
  rw [he]
  exact base Q hQ

private theorem reducing_product (P Q : CMatrix d)
    (G : Matrix (Fin d) (Fin r) ℂ) (hg : Gᴴ*G=1)
    (h : Commute (G*Gᴴ) P ∨ Commute (G*Gᴴ) Q) :
    Gᴴ*P*G * (Gᴴ*Q*G) = Gᴴ * (P*Q) * G := by
  calc
    _ = Gᴴ * (P * (G*Gᴴ)) * Q * G := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rcases h with h|h
      · rw [← h.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hg, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
      · simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc G Gᴴ, ← Matrix.mul_assoc (G * Gᴴ), h.eq]
        simp only [Matrix.mul_assoc, hg, Matrix.mul_one]

/-- Every reducing corner for the first two projections yields moments in
any convex set containing the full-matrix projection moments of that rank. -/
theorem three_corner_mem (P : Fin 3 → CMatrix d) (hp : ∀ i, IsStarProjection (P i))
    (E : CMatrix d) (he : ∀ i, i ≠ 2 → Commute E (P i))
    (G : Matrix (Fin d) (Fin r) ℂ) (hg : Gᴴ*G=1) (hf : G*Gᴴ=E)
    (C : Set (Moments (Fin 3))) (hc : Convex ℝ C)
    (base : ∀ Q : Fin 3 → CMatrix r, (∀ i, IsStarProjection (Q i)) → matrixMoments Q ∈ C) :
    (fun i j => (E * (P i * P j)).trace.re / r) ∈ C := by
  let Q (i : Fin 3) := Gᴴ * P i * G
  have hprod (i j : Fin 3) (h : i ≠ 2 ∨ j ≠ 2) :
      Q i * Q j = Gᴴ * (P i * P j) * G :=
    reducing_product _ _ G hg (hf.symm ▸ h.imp (he i) (he j))
  have hq (i : Fin 3) (hi : i ≠ 2) : IsStarProjection (Q i) := by
    constructor
    · change Q i * Q i = Q i
      rw [hprod i i (Or.inl hi), (hp i).isIdempotentElem.eq]
    · change (Gᴴ * P i * G)ᴴ = _
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (hp i).isSelfAdjoint.isHermitian.eq, Matrix.mul_assoc, Q]
  have h₀ : 0 ≤ Q 2 :=
    ((Matrix.nonneg_iff_posSemidef.mp (hp 2).nonneg).conjTranspose_mul_mul_same G).nonneg
  have h₁ : Q 2 ≤ 1 := by
    have h := ((Matrix.nonneg_iff_posSemidef.mp
      (hp 2).one_sub.nonneg).conjTranspose_mul_mul_same G).nonneg
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hg] at h
    exact sub_nonneg.mp h
  have ht (X : CMatrix d) : (Gᴴ*X*G).trace = (E*X).trace := by
    rw [Matrix.trace_mul_comm (Gᴴ*X), ← Matrix.mul_assoc, hf]
  have eq : (fun i j => (E * (P i * P j)).trace.re / r) = shiftThird Q (Q 2) := by
    funext i j
    unfold shiftThird
    split_ifs with hi hj hj
    · subst i j
      rw [(hp 2).isIdempotentElem.eq, ← ht]
    · subst i
      rw [hprod 2 j (Or.inr hj), ht]
    · subst j
      rw [hprod i 2 (Or.inl hi), ht]
    · rw [hprod i j (Or.inl hi), ht]
  rw [eq]
  exact shiftThird_mem Q hq h₀ h₁ C hc base

end SynchronousBinary.Tsirelson
