import SynchronousBinary.Six.Analysis.SixMeasuredBaseline

/-! The canonical horizontal-to-vertical partial isometry in each placed pair.
It includes both endpoint eigenspaces; it is not merely the polar isometry
on the support of the off-diagonal entry. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open Matrix VonNeumannOrder
open scoped CStarAlgebra ComplexOrder
namespace SitePair
variable {I A : Type*} [Fintype I] [DecidableEq I] [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

def hor (h : Option I → A) : PlaneAlgebra I A := (h none,fun i => !![h (some i),0;0,0])
def ver (y : I → A) : PlaneAlgebra I A := (0,fun i => !![0,0;0,y i])
def lower (I A : Type*) [Ring A] : PlaneAlgebra I A := (0,fun _ => !![0,0;1,0])
def root (I A : Type*) [Ring A] : PlaneAlgebra I A := (1,0)

omit [Algebra ℝ A] [StarModule ℝ A] [Fintype I] [DecidableEq I] in
private lemma plane_calc (x : I → A) (y w : I → A) (s : A) :
    lower I A*(star (lower I A)*lower I A)=lower I A ∧ star (lower I A)*lower I A=hor (fun _ => 1)-root I A ∧
    lower I A*star (lower I A)=ver (fun _ => 1) ∧ hor (level x)*root I A=root I A ∧
    lower I A*hor (level x)=ver x*lower I A ∧ ver (fun _ => 1)*(s,fun i => off2 (y i) (w i))*hor (fun _ => 1)=
       lower I A*hor (fun o => o.elim 0 w) ∧ (star (lower I A)*lower I A)*hor (fun o => o.elim 0 w)=hor (fun o => o.elim 0 w) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> apply Prod.ext
  all_goals simp [lower,root,hor,ver,level]
  all_goals funext i; ext j k; fin_cases j <;> fin_cases k <;>
    simp [off2,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Fin.sum_univ_two]

omit [StarModule ℝ A] in
lemma place_hor (π : Option I ≃ Option I) (h : Option I → A) : place π (hor h)=horizontal (h ∘ π.symm) := by
  simpa only [hor,show vertical (fun _ : I => (0:A))=0 by ext i j; rcases i with i|i <;> simp [vertical,diagonal],add_zero] using place_diags π h (fun _=>0)

omit [StarModule ℝ A] in
lemma place_ver (π : Option I ≃ Option I) (y : I → A) : place π (ver y)=vertical y := by
  have z : horizontal ((fun _ : Option I => (0:A)) ∘ π.symm)=0 := by ext i j; rcases i with i|i <;> simp [horizontal,diagonal]
  simpa only [ver,z,zero_add] using place_diags π (fun _=>0) y

omit [StarModule ℝ A] in
lemma place_root (π : Option I ≃ Option I) : place π (root I A)=single (.inl (π none) : Site I) (.inl (π none)) 1 := by
  let h : Option I → A := fun o => o.elim 1 (fun _=>0)
  have r : root I A=hor h := by apply Prod.ext; · rfl
                                · funext i; ext j k; fin_cases j <;> fin_cases k <;> rfl
  rw [r,place_hor]
  ext i j
  by_cases e : i=j
  · subst j; rcases i with i|i
    · by_cases eq : i=π none
      · subst i; simp [h,horizontal]
      · have ne : π.symm i≠none := fun z => eq ((π.symm_apply_eq).mp z)
        cases o : π.symm i with
        | none => exact (ne o).elim
        | some k => simp [h,horizontal,o,Matrix.single,Ne.symm eq]
    · simp [horizontal,Matrix.single]
  · simp [horizontal,diagonal,Matrix.single,e]; aesop

omit [Algebra ℝ A] [StarModule ℝ A] in
/-- The one-dimensional root of the second matching can be bridged to the first
inside the source matrix algebra, even when the coefficient algebra is not a factor. -/
lemma root_bridge (i j : Site I) : let U := (single i j (1:A)); star U*U=single j j 1 ∧ U*star U=single i i 1 ∧ U*(star U*U)=U := by
  simp only [Matrix.star_eq_conjTranspose,conjTranspose_single,star_one,single_mul_single_same,mul_one]
  simp

variable {J : Type} [Fintype J] [DecidableEq J] {N M : FiniteModel}

def representation (φ : Matrix (Site J) (Site J) (Coeff N) →⋆ₐ[ℂ] Coeff M) (π : Option J ≃ Option J) : PlaneAlgebra J (Coeff N) →⋆ₐ[ℝ] Coeff M where
  __ := (φ.toAlgHom.restrictScalars ℝ).comp (place π).toAlgHom
  map_star' z := by change φ (place π (star z))=star (φ (place π z)); rw [map_star,map_star]

/-- Complete the matching by the *actual* plane matrix units, in a fixed
amplification of the coefficient model. The isometry works simultaneously for
all nonnegative fields of off-diagonal weights. -/
theorem canonical_matching (φ : Matrix (Site J) (Site J) (Coeff N) →⋆ₐ[ℂ] Coeff M) (π : Option J ≃ Option J) (x : J → Coeff N) :
    let E := φ (horizontal (fun _ : Option J => 1)); let F := φ (vertical (fun _ : J => 1))
    let X := φ (horizontal (level x ∘ π.symm)); let Y := φ (vertical x)
    ∃ m : Matching M.algebra E F X Y, m.v.val=φ (place π (lower J (Coeff N))) ∧ m.root=φ (single (.inl (π none) : Site J) (.inl (π none)) 1) ∧
      ∀ (s : Coeff N) (y w : J → Coeff N), (∀ i,0≤w i) →
        let C := φ (place π (s,fun i => off2 (y i) (w i))); m.v.val*CFC.abs (F*C*E)=F*C*E := by
  let Ψ := representation φ π
  have h (h : Option J → Coeff N) : Ψ (hor h)=φ (horizontal (h ∘ π.symm)) := congrArg φ (place_hor π h)
  have f (y : J → Coeff N) : Ψ (ver y)=φ (vertical y) := congrArg φ (place_ver π y)
  let E := Ψ (hor (fun _ : Option J => 1)); let F := Ψ (ver (fun _ : J => 1))
  let W := Ψ (lower J (Coeff N)); let R := Ψ (root J (Coeff N)); let X := Ψ (hor (level x)); let Y := Ψ (ver x)
  have ee : E=φ (horizontal (fun _ : Option J => 1)) := h _
  have ff : F=φ (vertical (fun _ : J => 1)) := f _
  have xx : X=φ (horizontal (level x ∘ π.symm)) := h _; have yy : Y=φ (vertical x) := f _
  dsimp only; rw [←ee,←ff,←xx,←yy]
  obtain ⟨tri,ini,fin,one,xy,_,_⟩ := plane_calc x x x 0
  have st : W*(star W*W)=W := by simpa only [map_mul,map_star] using congrArg Ψ tri
  let U : PartialIsometry M.algebra := ⟨W,st⟩
  have ui : U.initial=E-R := by change star W*W=E-R; simpa only [map_mul,map_star,map_sub] using congrArg Ψ ini
  have uf : U.final=F := by change W*star W=F; simpa only [map_mul,map_star] using congrArg Ψ fin
  have pr : IsStarProjection (root J (Coeff N)) := by constructor <;> apply Prod.ext <;> simp [root]
  let m : Matching M.algebra E F X Y := ⟨U,R,pr.map Ψ,sub_nonneg.mp (ui ▸ U.initial_projection.nonneg),
    by simpa only [map_mul] using congrArg Ψ one,ui,uf,by simpa only [map_mul] using congrArg Ψ xy⟩
  refine ⟨m,rfl,congrArg φ (place_root π),?_⟩; intro s y w pos
  let C := Ψ (s,fun i => off2 (y i) (w i)); let H := Ψ (hor (fun o => o.elim 0 w))
  obtain ⟨_,_,_,_,_,fac,fix⟩ := plane_calc x y w s
  have fc : F*C*E=W*H := by simpa only [map_mul] using congrArg Ψ fac
  have ix : (star W*W)*H=H := by simpa only [map_mul,map_star] using congrArg Ψ fix
  have pH : 0≤H := by
    change 0≤Ψ (hor _); rw [h]; apply image_diagonal_pos
    rintro (i|i)
    · change 0≤(π.symm i).elim 0 w; cases o : π.symm i with | none => exact le_rfl | some k => exact pos k
    · exact le_rfl
  have gram : star (W*H)*(W*H)=H*H := by rw [star_mul,pH.isSelfAdjoint.star_eq,mul_assoc H,←mul_assoc (star W),ix]
  change W*CFC.abs (F*C*E)=F*C*E
  rw [fc]; change W*CFC.sqrt (star (W*H)*(W*H))=W*H; rw [gram,CFC.sqrt_mul_self _ pH]

end SitePair
end SynchronousBinary.Six.Front
