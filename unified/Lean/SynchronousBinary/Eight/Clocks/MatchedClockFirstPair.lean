import SynchronousBinary.Eight.Clocks.ClockMatrixFrame
import SynchronousBinary.Matrix.Projections.MatrixCornerCenter
import SynchronousBinary.Shared.Projections.ProjectionCornerTrace
import SynchronousBinary.Matrix.Projections.MatrixFrameDiagonal
import SynchronousBinary.Eight.Clocks.MatchedClockPairColumns
import SynchronousBinary.Eight.Compression.PairFrameCoordinates

/-! Exact scalar coordinates of the first clock pair, constructed from raw
six-projection moments in the same endpoint-corner frame as the clock orbit. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder VonNeumannFactor ProjectionCorner
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype I] [DecidableEq I]

theorem matched_clock_first_pair_coordinates (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0<x i) (hx1 : ∀ i, x i≤1) (hlevels : Function.Injective x)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hcycle : Function.Injective (fun n : Fin (Fintype.card I) => (π.symm^(n:ℕ)) i₀))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    let A₀ := (P 0-P 1)⁺
    let X := (P 2-P 3)⁺
    let Y := (P 0-P 1)⁻
    let E := support M A₀
    let F := support M Y
    ∃ (V₀ V₁ U L : M.toStarSubalgebra) (hL : IsStarProjection L)
      (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ]
        Matrix (Fin (Fintype.card I) ⊕ Fin (Fintype.card I))
          (Fin (Fintype.card I) ⊕ Fin (Fintype.card I)) (Corner L hL))
      (σ : Corner L hL →ₗ[ℂ] ℂ),
      star V₀*V₀=E ∧ V₀*star V₀=F ∧ V₀*A₀*star V₀=Y ∧
      star V₁*V₁=E ∧ V₁*star V₁=F ∧ V₁*X*star V₁=Y ∧
      U=star V₀*V₁+(1-E) ∧ star U*U=1 ∧ U*star U=1 ∧
      L≤E ∧ A₀*L=L ∧ τ L=1/(2*Fintype.card I:ℂ) ∧ E+F=1 ∧
      P 1=pairColumn E A₀ V₀*star (pairColumn E A₀ V₀) ∧
      P 3=pairColumn E X V₁*star (pairColumn E X V₁) ∧
      P 5=pairColumn E X V₁*P 4*star (pairColumn E X V₁)+V₀*L*star V₀ ∧
      let W : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → M.toStarSubalgebra :=
        Sum.elim (fun i => U^(i:ℕ)*L) (fun i => V₀*(U^(i:ℕ)*L))
      (∀ a i j, (Φ a i j:M.toStarSubalgebra)=star (W i)*a*W j) ∧
      (∀ c, Φ.symm c=∑ i, ∑ j, W i*(c i j:M.toStarSubalgebra)*star (W j)) ∧
      Φ A₀=Matrix.diagonal (Sum.elim
        (fun i : Fin (Fintype.card I) => (x ((π.symm^(i:ℕ)) i₀):ℂ) • (1:Corner L hL))
        (fun _ => 0)) ∧
      Φ (P 4)=Matrix.diagonal (Sum.elim
        (fun i : Fin (Fintype.card I) => if e ((π.symm^(i:ℕ)) i₀) then (1:Corner L hL) else 0)
        (fun _ => 0)) ∧
      (∀ z : Corner L hL, (∀ a : Corner L hL, Commute z a) →
        ∃ c : ℂ, z=c • (1:Corner L hL)) ∧
      (∀ a, σ a=(2*Fintype.card I:ℂ)*τ (a:M.toStarSubalgebra)) ∧ σ 1=1 ∧
      (∀ a b, σ (a*b)=σ (b*a)) ∧
      (∀ a, 0≤σ (star a*a)) ∧ (∀ a, σ (star a*a)=0 → a=0) ∧
      (∀ a, τ a=1/(2*Fintype.card I:ℂ)*(∑ i, σ (Φ a i i))) ∧
      let z : Fin (Fintype.card I) → ℝ := fun i => x ((π.symm^(i:ℕ)) i₀)
      Φ (P 0)=(fun i j => ClockScalar.p z (Equiv.refl _) i j • (1:Corner L hL)) ∧
      Φ (P 1)=(fun i j => ClockScalar.q z (Equiv.refl _) i j • (1:Corner L hL)) := by
  letI : Nonempty I := ⟨i₀⟩
  letI : Nonempty (Fin (Fintype.card I)) := ⟨⟨0,Fintype.card_pos⟩⟩
  let A₀ := (P 0-P 1)⁺
  let X := (P 2-P 3)⁺
  let Y := (P 0-P 1)⁻
  let E := support M A₀
  let F := support M Y
  obtain ⟨V₀,V₁,U,L,hi₀,hf₀,hY₀,hi₁,hf₁,hY₁,hU,hUi,hUf,hL,hLE,hAL,htL,hq₀,hq₁,hZ,
      hQ,horth,hsum,hEFone,hAexp,hBexp,hpair⟩ := matched_clock_pair_columns M hfactor τ htr hf hτ
        P hP x π e r hr hx hx1 hlevels hrec i₀ h₀ hcycle hmatch
  let W : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → M.toStarSubalgebra :=
    Sum.elim (fun i => U^(i:ℕ)*L) (fun i => V₀*(U^(i:ℕ)*L))
  obtain ⟨hWL,hgram,hWsum⟩ := ClockDynamics.cyclic_matrix_frame (Fintype.card I) E F U V₀ L
    (support_isProjection M A₀) hL hUi hUf hi₀ hf₀ hEFone
    (fun i => ⟨(hQ i).1,(hQ i).2.1⟩) horth hsum
  obtain ⟨Φ,hΦ,hΦinv⟩ := MatrixFrame.exists_corner_matrix_equiv L hL W hWL hgram hWsum
  have hcenter := MatrixFrame.corner_scalar_center hfactor L hL Φ
  have hn : 2*Fintype.card I≠0 := Nat.ne_of_gt (Nat.mul_pos (by decide) Fintype.card_pos)
  obtain ⟨σ,hσ,hσ1,hσtr,hσpos,hσfaith⟩ := normalized_corner_trace τ htr hf L hL
    (2*Fintype.card I) hn (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using htL)
  have htrace := normalized_matrix_trace τ htr L hL W hWsum Φ hΦ (2*Fintype.card I) hn σ hσ
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hσ htrace
  let z : Fin (Fintype.card I) → ℝ := fun i => x ((π.symm^(i:ℕ)) i₀)
  have hrange (i : Fin (Fintype.card I)) :
      W (.inl i)*star (W (.inl i))=U^(i:ℕ)*L*star (U^(i:ℕ)) := by
    change (U^(i:ℕ)*L)*star (U^(i:ℕ)*L)=_
    rw [star_mul,hL.isSelfAdjoint.star_eq,←mul_assoc,mul_assoc (U^(i:ℕ)) L,hL.isIdempotentElem.eq]
  have houter (a b : ℝ) (i : Fin (Fintype.card I)) :
      (a • (U^(i:ℕ)*L*star (U^(i:ℕ)))+b • (V₀*(U^(i:ℕ)*L*star (U^(i:ℕ)))))*
        star (a • (U^(i:ℕ)*L*star (U^(i:ℕ)))+b • (V₀*(U^(i:ℕ)*L*star (U^(i:ℕ)))))=
      ((a:ℂ) • W (.inl i)+(b:ℂ) • W (.inr i))*
        star ((a:ℂ) • W (.inl i)+(b:ℂ) • W (.inr i)) := by
    rw [←hrange]
    simpa only [W,Sum.elim_inl,Sum.elim_inr,Complex.coe_smul] using
      (MatrixFrame.column_range_outer L (W (.inl i)) V₀ (hWL (.inl i))
        (by simpa only [ite_true] using hgram (.inl i) (.inl i)) (a:ℂ) (b:ℂ))
  have hframes := MatrixFrame.frame_clock_pair L hL W hgram Φ hΦ z
  have hpcoord : Φ (P 0)=(fun i j => ClockScalar.p z (Equiv.refl _) i j • (1:Corner L hL)) := by
    rw [hpair.1]
    convert hframes.1 using 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact houter _ _ i
  have hqcoord : Φ (P 1)=(fun i j => ClockScalar.q z (Equiv.refl _) i j • (1:Corner L hL)) := by
    rw [hpair.2]
    convert hframes.2 using 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact houter _ _ i
  refine ⟨V₀,V₁,U,L,hL,Φ,σ,hi₀,hf₀,hY₀,hi₁,hf₁,hY₁,hU,hUi,hUf,hLE,hAL,htL,hEFone,
    hq₀,hq₁,hZ,hΦ,hΦinv,?_,?_,hcenter,hσ,hσ1,hσtr,hσpos,hσfaith,htrace,hpcoord,hqcoord⟩
  · let c : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → ℂ :=
      Sum.elim (fun i => x ((π.symm^(i:ℕ)) i₀)) (fun _ => 0)
    have hexp : A₀=∑ i, c i • (W i*star (W i)) := by
      rw [Fintype.sum_sum_type]
      simpa only [c,Sum.elim_inl,Sum.elim_inr,zero_smul,Finset.sum_const_zero,add_zero,
        hrange,Complex.coe_smul] using hAexp
    change Φ A₀=_
    rw [hexp]
    convert MatrixFrame.frame_diagonal L hL W hgram Φ hΦ c using 1
    congr 1
    funext i
    cases i <;> simp [c]
  · let c : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → ℂ :=
      Sum.elim (fun i => if e ((π.symm^(i:ℕ)) i₀) then 1 else 0) (fun _ => 0)
    have hexp : P 4=∑ i, c i • (W i*star (W i)) := by
      rw [Fintype.sum_sum_type]
      simpa only [c,Sum.elim_inl,Sum.elim_inr,zero_smul,Finset.sum_const_zero,add_zero,
        hrange,ite_smul,one_smul,zero_smul] using hBexp
    rw [hexp]
    convert MatrixFrame.frame_diagonal L hL W hgram Φ hΦ c using 1
    congr 1
    funext i
    cases i <;> simp [c,ite_smul]

end SynchronousBinary.ProjectionDifference
