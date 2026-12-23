import SynchronousBinary.Six.Clocks.SixFinitePathTransfer

/-! Finite tridiagonal path comparison derived directly from the equality of
the six-question correlation sets, for arbitrary tracial input PVMs. No
operator-recovery, prescribed-coefficient, or matrix-lifting premise. -/
noncomputable section
namespace SynchronousBinary.Six.Word
open Front Finset
open scoped Classical

theorem finite_path_comparison (eq : qa (Fin 6)=qc (Fin 6)) (S T : Finset ℕ) (J P m N : ℕ) (i₀ : S) (j₀ : T)
    (js : ∀ i∈S,i≤J) (jt : ∀ j∈T,j≤P) (hm : 2≤m) (room : max J P<m^120) (size : 2*max S.card T.card+2≤m) :
    ∃ W : AlgebraicWord m (max N ((32*m^120)^2)),∀ (gap : ℕ) (holes : Finset ℕ), (∃ s : ℕ,∀ v∈holes,s ≤ v ∧ v ≤ s+W.n) →
    let D := 2*W.n; let c := D+P+1; let axis := D+J+c+gap; let u := axis+D+5; let H := W.n/2+1
    holes⊆range u → ∀ bound : ℕ,∃ A : Atlas W S T,bound<A.k ∧ A.J=J ∧ A.P=P ∧ A.axis=axis ∧ A.u=u ∧ A.H=H ∧ A.c=c ∧ A.holes=holes ∧
      ∀ (B : FiniteModel) (F : Resolution S (Coeff B)) (E : Resolution T (Coeff B)) (δ : ℝ),0<δ →
      ∃ (a : ℕ) (M d : ℝ) (ak : a≤A.K) (mp : 0<M) (bounds : A.Bounds i₀ j₀ M),
      0<a ∧ 8*A.u≤a ∧ 1<M ∧ 9/2≤(W.α-1)*M ∧ 0<d ∧ d<1 ∧ d≤δ ∧ (∀ i j,backwards (A.word i j) W.gamma (A.start i₀ j₀) a=M) ∧
      ∀ v a' b' c' : ℝ,0<v → v<1 → v≠1/2 → A.FiniteComparison i₀ j₀ B F E M d a ak mp bounds (v*(-(v*(1-v))*W.gamma⁻¹/d)) a' b' c' := by
  obtain ⟨W,hW⟩ := two_pvm_corner_comparison eq S T J P m N i₀ j₀ js jt hm room size
  refine ⟨W,?_⟩; intro gap holes short; dsimp only; intro early bound
  obtain ⟨A,k,j,p,axis,u,h,c,omitted,model⟩ := hW gap holes short early bound
  refine ⟨A,k,j,p,axis,u,h,c,omitted,?_⟩; intro B F E δ δ0
  obtain ⟨a,M,d,ak,mp,bounds,ap,lo,m1,scale,d0,d1,δd,root,cmp⟩ := A.compare_chart i₀ j₀ (model B F E δ δ0)
  exact ⟨a,M,d,ak,mp,bounds,ap,lo,m1,scale,d0,d1,δd,root,fun v f g z v0 v1 half=>A.finite_of_corner i₀ j₀ (cmp v f g z v0 v1 half)⟩
end SynchronousBinary.Six.Word
