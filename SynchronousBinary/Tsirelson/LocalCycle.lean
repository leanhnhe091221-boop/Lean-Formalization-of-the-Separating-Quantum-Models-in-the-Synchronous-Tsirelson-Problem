import SynchronousBinary.Tsirelson.LocalCycleSplit

/-! Localized recovery for §17. The trial projection for a repeated
finite POVM belongs to a finite matrix amplification of the original
algebra. The comparison used at every spacing therefore follows from
the localized five-cycle comparison alone. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.LocalCycle
open MatrixSpectral HilbertMatrix Recovery
open scoped ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hu : τ 1 = 1) (ht : ∀ a b, τ (a*b)=τ (b*a)) (hc : LocalC τ.toLinearMap)

include hu ht hc

theorem povm_fin {m : ℕ} [NeZero m] (T : Fin m → N.toStarSubalgebra)
    (hp : ∀ i, 0 ≤ T i) (hs : ∑ i, T i = 1) :
    MatrixPOVMApproximable (fun i j => (τ (T i * T j)).re) := by
  refine recover_pairings _ (fun i j => congrArg Complex.re (ht (T i) (T j))) ?_ ?_
  · simp only [tracial_effect_row_sum τ T hs, ← Complex.re_sum, ← map_sum, hs, hu, Complex.one_re]
  let V := amplification (I:=Index m) N
  let Φ : Matrix (Index m) (Index m) N.toStarSubalgebra ≃⋆ₐ[ℂ] V.toStarSubalgebra :=
    amplificationEquiv N
  obtain ⟨ρ,hρ,htr,hmap,hlocal⟩ := amplify_state Φ τ hu ht hc
  let g := povmBlockProjection (repeatEffects T)
  let e : Index m → Matrix (Index m) (Index m) N.toStarSubalgebra :=
    fun u => Matrix.single u u 1
  obtain ⟨_,_,hg,hgtr,hpair⟩ := repeat_projection τ hu ht T hp hs
  have hmap' (X) : ρ (Φ X) = (∑ i, τ (X i i)) / (Fintype.card (Index m):ℂ) := hmap X
  have hg' : (ρ (Φ g)).re = 1 / (Fintype.card (Index m):ℝ) := by
    rw [hmap',Complex.div_natCast_re]
    change (∑ i, τ (g i i)).re / _ = _
    rw [show (∑ i, τ (g i i)) = 1 from hgtr,Complex.one_re]
  have hpos : 0 < (ρ (Φ g)).re := by rw [hg']; exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hP (u : Index m) : IsStarProjection (e u) := by
    constructor
    · change e u * e u = e u
      simp only [e, Matrix.single_mul_single_same, one_mul]
    · change (e u).conjTranspose = e u
      simp only [e, Matrix.conjTranspose_single, star_one]
  have hsum : (∑ u, Φ (e u)) = 1 := by
    rw [← map_sum, show ∑ u, e u = 1 from coordinate_projection_sum, map_one]
  have horth (u v) (huv : u ≠ v) : Φ (e u) * Φ (e v) = 0 := by
    rw [← map_mul, show e u * e v = 0 from Matrix.single_mul_single_of_ne _ _ _ _ huv _,map_zero]
  let S : Trial (Index m) := @Trial.mk _ _ V.toStarSubalgebra _ _ _ ρ hρ htr
    (Φ g) (hg.map Φ.toStarAlgHom) hpos (fun i => Φ (e i))
    (fun i => (hP i).map Φ.toStarAlgHom) hsum horth
  refine first_limit_of_matches _ S ?_ ?_
  · funext i j
    change (ρ (Φ (e i) * Φ g * Φ (e j) * Φ g)).re / (ρ (Φ g)).re = _
    rw [← map_mul,← map_mul,← map_mul,hmap',Complex.div_natCast_re,hg']
    have hnc : (Fintype.card (Index m):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [div_div_div_cancel_right₀ hnc,div_one]
    exact hpair i j
  intro δ hδ hl t ht'
  exact matches_of_pair_transfer S δ t hδ (hl.trans (by norm_num : (1:ℝ)/2 < 1)).le
    (pair_transfers V ρ hρ htr hlocal t ht')

theorem povm {I : Type} [Fintype I] [Nonempty I] (T : I → N.toStarSubalgebra)
    (hp : ∀ i, 0 ≤ T i) (hs : ∑ i, T i = 1) :
    MatrixPOVMApproximable (fun i j => (τ (T i * T j)).re) := by
  let e := Fintype.equivFin I
  let : NeZero (Fintype.card I) := ⟨Fintype.card_ne_zero⟩
  have h := povm_fin N τ hu ht hc (fun i => T (e.symm i))
    (fun i => hp _) ((e.symm.sum_comp T).trans hs)
  simpa only [Equiv.symm_apply_apply] using matrixPOVMApproximable_reindex e _ h

theorem projections {I : Type} [Fintype I] [Nonempty I] (P : I → N.toStarSubalgebra)
    (hp : ∀ i, IsStarProjection (P i)) :
    MatrixApproximable (fun i j => (τ (P i * P j)).re) := by
  apply binaryProjectionEffects_approximable_implies τ hu P hp
  exact povm N τ hu ht hc _
    (binaryProjectionEffects_nonneg _ hp _ (inv_nonneg.mpr (Nat.cast_nonneg _)))
    (binaryProjectionEffects_sum P)

/-- Every finite family of projections in every finite amplification
passes the matrix moment test. -/
theorem test (m : ℕ) : AmplificationTest τ m := by
  intro k hk P hp
  let : NeZero k := ⟨hk.ne'⟩
  cases m with
  | zero =>
    intro ε _
    refine ⟨matrixMoments (fun _ : Fin 0 => (0 : Matrix (Fin 1) (Fin 1) ℂ)),
      ⟨1,one_pos,_,fun i => Fin.elim0 i,rfl⟩,fun i => Fin.elim0 i⟩
  | succ m =>
    let V := amplification (I:=Fin k) N
    let Φ : Matrix (Fin k) (Fin k) N.toStarSubalgebra ≃⋆ₐ[ℂ] V.toStarSubalgebra :=
      amplificationEquiv N
    obtain ⟨ρ,hρ,htr,hmap,hlocal⟩ := amplify_state Φ τ hu ht hc
    have h := projections V ρ hρ htr hlocal (fun i => Φ (P i))
      (fun i => (hp i).map Φ.toStarAlgHom)
    simp only [← map_mul,hmap,tr_apply,Fintype.card_fin] at h
    exact h

end SynchronousBinary.Tsirelson.LocalCycle
