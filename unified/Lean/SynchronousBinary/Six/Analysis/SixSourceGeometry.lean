import SynchronousBinary.Six.Analysis.SixSiteMatching
import SynchronousBinary.Six.Analysis.SixRowsOfGeometry

/-! One source clock in one represented matrix algebra for all biases t. All
placements, including the polar matchings on endpoint atoms, are explicit. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Six.Front
open Matrix VonNeumannOrder
open scoped CStarAlgebra ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {N M : FiniteModel}

structure SourceClock (φ : Matrix (Site I) (Site I) (Coeff N) →⋆ₐ[ℂ] Coeff M) (π : Option I ≃ Option I)
    (x : I → Coeff N) (bit : Option I → Coeff N) (γ r d : ℝ) where
  G : Geometry M.algebra M.trace γ r d (Fintype.card (Site I):ℝ)⁻¹
  e : G.S.E=φ (horizontal (fun _ : Option I => 1))
  f : G.S.F=φ (vertical (fun _ : I => 1))
  digit : G.S.B=φ (horizontal bit)
  base : G.D=φ (horizontal (level x))
  next : G.X=φ (horizontal (level x ∘ π.symm))
  vert : G.Y=φ (vertical x)
  unit₀ : G.m₀.v.val=φ (place (Equiv.refl _) (SitePair.lower I (Coeff N)))
  unit₁ : G.m₁.v.val=φ (place π (SitePair.lower I (Coeff N)))
  polar₀ : ∀ (s : Coeff N) (y w : I → Coeff N), (∀ i,0≤w i) → let C := φ (place (Equiv.refl _) (s,fun i => off2 (y i) (w i)))
    G.m₀.v.val*CFC.abs (G.S.F*C*G.S.E)=G.S.F*C*G.S.E
  polar₁ : ∀ (s : Coeff N) (y w : I → Coeff N), (∀ i,0≤w i) → let C := φ (place π (s,fun i => off2 (y i) (w i)))
    G.m₁.v.val*CFC.abs (G.S.F*C*G.S.E)=G.S.F*C*G.S.E

/-- Realize the scale-independent source data without a factor assumption on
N or the amplified model. Different sites need not commute. -/
theorem build_source_clock (φ : Matrix (Site I) (Site I) (Coeff N) →⋆ₐ[ℂ] Coeff M) (ht : ∀ z,(M.trace (φ z)).re=ampTrace N.trace z)
    (π : Option I ≃ Option I) (x : I → Coeff N) (bit : Option I → Coeff N) (hp : ∀ i,0≤x i) (bp : ∀ i,IsStarProjection (bit i))
    (γ r d : ℝ) (d0 : 0<d) (d1 : d≤1) (rng : ∀ i s,s∈spectrum ℝ (x i) → d≤s ∧ s≤1)
    (rec : ∀ o,level x (π.symm o)=γ • level x o-r • bit o) : Nonempty (SourceClock φ π x bit γ r d) := by
  let Δ : (Site I → Coeff N) →ₐ[ℝ] Coeff M := (φ.toAlgHom.restrictScalars ℝ).comp (Matrix.diagonalAlgHom ..)
  let h (f : Option I → Coeff N) : Site I → Coeff N := Sum.elim f (fun _=>0)
  let k (f : I → Coeff N) : Site I → Coeff N := Sum.elim (fun _=>0) f
  let h₁ := h (fun _=>1); let k₁ := k (fun _=>1)
  let E := Δ h₁; let F := Δ k₁; let B := Δ (h bit)
  let D := Δ (h (level x)); let X := Δ (h (level x ∘ π.symm)); let Y := Δ (k x)
  have mono {f g : Site I → Coeff N} (le : f≤g) : Δ f≤Δ g := by
    apply sub_nonneg.mp; rw [←map_sub]; exact image_diagonal_pos φ _ (fun i => sub_nonneg.mpr (le i))
  have e : IsStarProjection E := (horizontal_projection (fun _ : Option I => (1:Coeff N)) (fun _=>IsStarProjection.one _)).map φ
  have p : IsStarProjection B := (horizontal_projection bit bp).map φ
  have total : E+F=1 := by change Δ h₁+Δ k₁=1; rw [←map_add,show h₁+k₁=1 by funext i; cases i <;> simp [h₁,k₁,h,k],map_one]
  have f : IsStarProjection F := (show 1-E=F by rw [←total]; abel) ▸ e.one_sub
  have B0 : B≤E := mono (fun i => by rcases i with i|i; exact (bp i).le_one; exact le_rfl)
  let S : Split (Coeff M) := ⟨E,F,B,e,f,p,total,B0⟩
  have lv (o : Option I) : 0≤level x o ∧ d • (1:Coeff N)≤level x o ∧ level x o≤1 := by
    cases o with
    | none => exact ⟨zero_le_one,by simpa only [level,one_smul] using smul_le_smul_of_nonneg_right d1 (zero_le_one : (0:Coeff N)≤1),le_rfl⟩
    | some i => refine ⟨hp i,?_,?_⟩
                · simpa only [level,Algebra.algebraMap_eq_smul_one] using (algebraMap_le_iff_le_spectrum (hp i).isSelfAdjoint).mpr (fun s hs => (rng i s hs).1)
                · simpa only [level,map_one] using (le_algebraMap_iff_spectrum_le (hp i).isSelfAdjoint).mpr (fun s hs => (rng i s hs).2)
  have side (z g : Site I → Coeff N) (lo : d • g≤z) (hi : z≤g) (pg : 0≤g) (fix : g*z=z) (ref : z*g=z) :
      Rect (Δ g) (Δ g) (Δ z) ∧ 0≤Δ z ∧ d • Δ g≤Δ z ∧ Δ z≤Δ g := by
    have order : Δ 0≤Δ z := mono ((smul_nonneg d0.le pg).trans lo)
    rw [map_zero] at order
    exact ⟨⟨by rw [←map_mul,fix],by rw [←map_mul,ref]⟩,order,by rw [←map_smul]; exact mono lo,mono hi⟩
  have horiz (q : Option I → Coeff N) (lo : ∀ i,d • (1:Coeff N)≤q i) (hi : ∀ i,q i≤1) := side (h q) h₁
    (fun i => by rcases i with i|i; exact lo i; change d • (0:Coeff N)≤0; rw [smul_zero])
    (fun i => by rcases i with i|i; exact hi i; exact le_rfl)
    (fun i => by rcases i with i|i; exact zero_le_one; exact le_rfl)
    (by funext i; cases i <;> simp [h₁,h]) (by funext i; cases i <;> simp [h₁,h])
  obtain ⟨dr,dp,dl,du⟩ := horiz (level x) (fun i=>(lv i).2.1) (fun i=>(lv i).2.2)
  obtain ⟨xr,xp,xl,xu⟩ := horiz (level x ∘ π.symm) (fun i=>(lv _).2.1) (fun i=>(lv _).2.2)
  obtain ⟨yr,yp,yl,yu⟩ := side (k x) k₁
    (fun i => by rcases i with i|i; change d • (0:Coeff N)≤0; rw [smul_zero]; exact (lv (some i)).2.1)
    (fun i => by rcases i with i|i; exact le_rfl; exact (lv (some i)).2.2)
    (fun i => by rcases i with i|i; exact le_rfl; exact zero_le_one)
    (by funext i; cases i <;> simp [k₁,k]) (by funext i; cases i <;> simp [k₁,k])
  have law : X=γ • D-r • B := by
    change Δ _=γ • Δ _-r • Δ _; rw [←map_smul,←map_smul,←map_sub]; congr 1; funext i
    rcases i with i|i; exact rec i; simp [h]
  obtain ⟨m₀,u₀,z₀,pol₀⟩ := SitePair.canonical_matching φ (Equiv.refl _) x
  obtain ⟨m₁,u₁,z₁,pol₁⟩ := SitePair.canonical_matching φ π x
  let α := (Fintype.card (Site I):ℝ)⁻¹
  have single_trace (i : Site I) : (M.trace (φ (single i i 1))).re=α := by
    rw [ht]; change α*(∑ j,N.trace (single i i 1 j j)).re=α
    have eq : (∑ j,N.trace (single i i 1 j j))=1 := by
      rw [Finset.sum_eq_single i]
      · rw [single_apply_same,N.normalized]
      · intro j _ ne; simp [Matrix.single,Ne.symm ne]
      · simp
    rw [eq,Complex.one_re,mul_one]
  have tr₀ : (M.trace m₀.root).re=α := z₀ ▸ single_trace _; have tr₁ : (M.trace m₁.root).re=α := z₁ ▸ single_trace _
  let i : Site I := .inl none; let j : Site I := .inl (π none); let U := φ (single i j 1)
  obtain ⟨ui,uf,ut⟩ := SitePair.root_bridge (A := Coeff N) i j
  have ui' : star U*U=m₁.root := by rw [z₁]; simpa only [map_mul,map_star] using congrArg φ ui
  have uf' : U*star U=m₀.root := by rw [z₀]; change U*star U=φ (single i i 1); simpa only [map_mul,map_star] using congrArg φ uf
  obtain ⟨T,ti,tf,_,sh,fw,bw⟩ := shift_matchings_with_bridge e f xp.isSelfAdjoint yp.isSelfAdjoint dp.isSelfAdjoint xr.left m₀ m₁ U ui' uf' (by simpa only [map_mul,map_star] using congrArg φ ut)
  have mass : (M.trace E).re=(1+α)/2 := by
    have s := congrArg (fun z => (M.trace z).re) total
    change (M.trace (E+F)).re=(M.trace 1).re at s; rw [map_add,Complex.add_re,M.normalized,Complex.one_re] at s
    have cyc := congrArg Complex.re (M.cyclic (star m₀.v.val) m₀.v.val)
    change (M.trace m₀.v.initial).re=(M.trace m₀.v.final).re at cyc
    rw [m₀.initial,m₀.final,map_sub,Complex.sub_re,tr₀] at cyc
    change (M.trace E).re-α=(M.trace F).re at cyc; linarith only [s,cyc]
  let G : Geometry M.algebra M.trace γ r d α := ⟨S,D,X,Y,dr,xr,yr,dp,xp,yp,dl,xl,yl,du,xu,yu,law,m₀,m₁,tr₀,tr₁,mass,T,ti,tf,sh,fw,bw⟩
  exact ⟨⟨G,rfl,rfl,rfl,rfl,rfl,rfl,u₀,u₁,pol₀,pol₁⟩⟩

end SynchronousBinary.Six.Front
