import SynchronousBinary.Six.Analysis.SixMeasuredBaseline

/-! Conversely, the explicit source geometry is a five-row frame without a
factor hypothesis. Only its two actual companion polar identities need to be
supplied by the source construction. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open VonNeumannOrder
open scoped CStarAlgebra ComplexOrder Ring
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {M : VonNeumannAlgebra V} {σ : M.toStarSubalgebra →ₚ[ℂ] ℂ} {γ r d t α : ℝ}

private theorem geometry_sides (S : Split M.toStarSubalgebra) (p q : M.toStarSubalgebra) (pp : IsStarProjection p) (pq : IsStarProjection q)
    (s : ℝ) (s0 : 0<s) (s1 : s<1) (h : Rect S.E S.E (biased p q s)⁺) (k : Rect S.F S.F (biased p q s)⁻) :
    let H := biased p q s; let C := companion p q s
    ∃ D : Sides H, D.E=S.E ∧ D.F=S.F ∧ S.E=support M H⁺ ∧ S.F=support M H⁻ ∧ S.E*C*S.E=s • (H⁻¹ʳ*S.E) ∧ S.F*C*S.F=s • (H⁻¹ʳ*S.F) := by
  let H := biased p q s; let C := companion p q s
  have sh := biased_selfAdjoint p q pp pq s
  obtain ⟨hu,sc,_,_,_,_,l,r⟩ := pair_relations p q pp pq s s0 s1
  let D := signSides M H sh hu
  have eh : S.E*H=H⁺ := by
    have z : S.E*H⁻=0 := by rw [←k.left,←mul_assoc,S.ef,zero_mul]
    nth_rw 1 [←CFC.posPart_sub_negPart H sh]; rw [mul_sub,h.left,z,sub_zero]
  have e : D.E=S.E := hu.mul_left_inj.mp (D.eH.trans eh.symm)
  have f : D.F=S.F := add_left_cancel (a := S.E) (by rw [←e,D.sum,e,S.sum])
  have hz : (C-s • H⁻¹ʳ)*H= -(H*(C-s • H⁻¹ʳ)) := by
    rw [r,l,difference_anticommute p q pp.isIdempotentElem.eq pq.isIdempotentElem.eq,neg_mul,smul_neg]
  obtain ⟨_,_,ce,cf,_⟩ := generic_polar M H C (support M (C-s • H⁻¹ʳ)) D sh sc hu s rfl hz
  exact ⟨D,e,f,e.symm,f.symm,e ▸ ce,f ▸ cf⟩

/-- Repack an explicit source geometry into the same `Rows` interface as a
matrix-ultraproduct competitor. Crucially, its recovered geometry is the input
geometry, so its cubic score is independent of the chosen small scale. -/
theorem Geometry.realizeRows (G : Geometry M σ γ r d α) (tr : ∀ a b,σ (a*b)=σ (b*a))
    (Q : Fin 5 → M.toStarSubalgebra) (hp : ∀ i,IsStarProjection (Q i)) (t0 : 0<t) (td : t<d) (d1 : d<1)
    (eb : G.S.B=Q 4) (eh : G.D=(biased (Q 0) (Q 1) d)⁺) (ex : G.X=(biased (Q 2) (Q 3) t)⁺)
    (ey : G.Y=(biased (Q 0) (Q 1) d)⁻) (ey' : G.Y=(biased (Q 2) (Q 3) t)⁻)
    (aff : verticalAffine γ r (biased (Q 0) (Q 1) d) (biased (Q 2) (Q 3) t) (Q 4)= -G.Y)
    (w₀ : G.m₀.v.val*CFC.abs (G.S.F*companion (Q 0) (Q 1) d*G.S.E)=G.S.F*companion (Q 0) (Q 1) d*G.S.E)
    (w₁ : G.m₁.v.val*CFC.abs (G.S.F*companion (Q 2) (Q 3) t*G.S.E)=G.S.F*companion (Q 2) (Q 3) t*G.S.E) :
    ∃ R : Rows M σ γ r d t α, R.Q=Q ∧ R.geometry=G := by
  rcases G with ⟨S,D,X,Y,dr,xr,yr,dp,xp,yp,dl,xl,yl,du,xu,yu,rec,m₀,m₁,tr₀,tr₁,mass,T,ti,tf,shift,fwd,bwd⟩
  rcases S with ⟨E,F,B,eP,fP,bP,sum,ble⟩
  change B=Q 4 at eb; change D=_ at eh; change X=_ at ex; change Y=_ at ey
  subst B D X Y
  let S : Split M.toStarSubalgebra := ⟨E,F,Q 4,eP,fP,bP,sum,ble⟩
  let H := biased (Q 0) (Q 1) d; let K := biased (Q 2) (Q 3) t
  change H⁻=K⁻ at ey'
  obtain ⟨A,e₀,f₀,se,sf,ce,cf⟩ := geometry_sides S _ _ (hp 0) (hp 1) d (t0.trans td) d1 dr yr
  obtain ⟨A',e₁,f₁,_,_,ke,kf⟩ := geometry_sides S _ _ (hp 2) (hp 3) t t0 (td.trans d1) xr (ey' ▸ yr)
  have inv (C Z : M.toStarSubalgebra) (s : ℝ) (s0 : 0<s) (eq : E*C*E=s • Z) : σ (Q 4*Z)=σ (Q 4*C)/(s:ℂ) := by
    have h : σ (Q 4*(E*C*E))=σ (Q 4*C) := by rw [←mul_assoc,←mul_assoc,show Q 4*E=Q 4 from S.be,tr _ E,←mul_assoc,show E*Q 4=Q 4 from S.eb]
    rw [eq,mul_smul_comm,←Complex.coe_smul,map_smul,smul_eq_mul] at h
    apply (eq_div_iff (by exact_mod_cast s0.ne' : (s:ℂ)≠0)).mpr; rw [mul_comm]; exact h
  let Z : FiveFrame M σ H K (companion (Q 0) (Q 1) d) (companion (Q 2) (Q 3) t) (Q 4) γ r d t α :=
    ⟨E,F,A,A',e₀,f₀,e₁,f₁,se,sf,ey',ble,rec,m₀,m₁,tr₀,tr₁,mass,T,ti,tf,shift,fwd,bwd,
      ⟨dl,du,xl,xu,yl,yu⟩,w₀,w₁,⟨ce,cf⟩,⟨ke,kf⟩,inv _ _ d (t0.trans td) ce,inv _ _ t t0 ke⟩
  exact ⟨⟨Q,hp,Z,aff⟩,rfl,rfl⟩

end SynchronousBinary.Six.Front
