import SynchronousBinary.Tsirelson.ResponseGaugeDeriv

/-! Solve the simultaneous correction equations of Lemma 7.2 by the
analytic implicit function theorem. The time variable is encoded by the
bounded operator S of multiplication by the coordinate and J is the
zero-base primitive. The proof works on any Banach algebra with these two
operators. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Frame
open Filter Topology
set_option maxHeartbeats 1200000
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
variable (F : Frame A) (J S : A →L[ℝ] A)

def P : A →L[ℝ] A := ContinuousLinearMap.id ℝ A - F.E
theorem P_def (x : A) : F.P x = x - F.E x := rfl
@[simp] theorem E_P (x : A) : F.E (F.P x) = 0 := by rw [P_def,map_sub,F.idem,sub_self]

def X (z : A × A × A) := F.P (z.1 + J z.2.1)
def rhsV (x v g : A) := x - F.mu x - S (F.dmu x v - v) - bracket g (x + S (F.mu x - x))
def rhsG (x v g : A) := F.B x + S (F.C x v + (F.D x g + g))
def residual (z : A × A × A) : A × A :=
  let x := F.X J z
  let v := F.P z.2.1
  let g := F.P z.2.2
  (z.2.1 - F.P (F.rhsV S x v g),z.2.2 - F.rhsG S x v g)

@[simp] theorem X_zero : F.X J 0 = 0 := by simp [X]
@[simp] theorem residual_zero : F.residual J S 0 = 0 := by
  simp [residual,rhsV,rhsG,bracket]


variable [CompleteSpace A]

section Composition
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [CompleteSpace A] [StarRing A] in
private theorem clm (L : A →L[ℝ] A) {f : Z → A} (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (fun z => L (f z)) 0 := (L.analyticAt _).comp hf

omit [CompleteSpace A] [StarRing A] in
private theorem pair (H : A → A → A)
    (h : AnalyticAt ℝ (fun z : A × A => H z.1 z.2) 0)
    {f g : Z → A} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (f0 : f 0 = 0) (g0 : g 0 = 0) :
    AnalyticAt ℝ (fun z => H (f z) (g z)) 0 := by
  have he : AnalyticAt ℝ (fun z : A × A => H z.1 z.2) (f 0,g 0) := by rw [f0,g0]; exact h
  exact he.comp (f := fun z => (f z,g z)) (hf.prod hg)

theorem analytic_residual : AnalyticAt ℝ (F.residual J S) 0 := by
  have ha : AnalyticAt ℝ (fun z : A × A × A => z.1) 0 :=
    (ContinuousLinearMap.fst ℝ A (A × A)).analyticAt _
  have hb : AnalyticAt ℝ (fun z : A × A × A => z.2.1) 0 :=
    ((ContinuousLinearMap.fst ℝ A A).comp (ContinuousLinearMap.snd ℝ A (A × A))).analyticAt _
  have hc : AnalyticAt ℝ (fun z : A × A × A => z.2.2) 0 :=
    ((ContinuousLinearMap.snd ℝ A A).comp (ContinuousLinearMap.snd ℝ A (A × A))).analyticAt _
  have hx := clm F.P (ha.add (clm J hb))
  have hv := clm F.P hb
  have hg := clm F.P hc
  have hx' : AnalyticAt ℝ (F.X J) 0 := hx
  have hμ : AnalyticAt ℝ (fun z => F.mu (F.X J z)) 0 :=
    AnalyticAt.comp (g := F.mu) (f := F.X J) (by rw [X_zero]; exact F.analytic_mu) hx'
  have hB : AnalyticAt ℝ (fun z => F.B (F.X J z)) 0 :=
    AnalyticAt.comp (g := F.B) (f := F.X J) (by rw [X_zero]; exact F.analytic_B) hx'
  have hd := pair F.dmu F.analytic_dmu hx' hv (F.X_zero J) (map_zero _)
  have hC := pair F.C F.analytic_C hx' hv (F.X_zero J) (map_zero _)
  have hD := pair F.D F.analytic_D hx' hg (F.X_zero J) (map_zero _)
  have hy := hx'.add (clm S (hμ.sub hx'))
  have hr := ((hx'.sub hμ).sub (clm S (hd.sub hv))).sub ((hg.mul hy).sub (hy.mul hg))
  exact (hb.sub (clm F.P hr)).prod (hc.sub (hB.add (clm S (hC.add (hD.add hg)))))

end Composition

omit [CompleteSpace A] [StarRing A] in
private theorem line (x : A) : HasDerivAt (fun s : ℝ => s • x) x 0 := by
  simpa using! (hasDerivAt_id' (0:ℝ)).smul_const x

omit [CompleteSpace A] [StarRing A] in
private theorem linear (L : A →L[ℝ] A) {f : ℝ → A} {v : A} (hf : HasDerivAt f v 0) :
    HasDerivAt (fun s => L (f s)) (L v) 0 :=
  L.hasFDerivAt.comp_hasDerivAt 0 hf

theorem deriv_residual (x v g : A) :
    fderiv ℝ (F.residual J S) 0 (x,v,g) =
      (v, g - ((1/2:ℝ) • F.C 0 (F.P (x + J v)) + S (F.C 0 (F.P v)))) := by
  have ha := line x
  have hb := line v
  have hc := line g
  have hx := linear F.P (ha.add (linear J hb))
  have hv := linear F.P hb
  have hg := linear F.P hc
  have hμ := F.deriv_mu hx (by simp)
  have hB := F.deriv_B hx (by simp)
  have hd := F.deriv_dmu hx hv (by simp) (by simp)
  have hC := F.deriv_C hx hv (by simp) (by simp)
  have hD := F.deriv_D hx hg (by simp) (by simp)
  have hy := hx.add (linear S (hμ.sub hx))
  have hr := ((hx.sub hμ).sub (linear S (hd.sub hv))).sub ((hg.mul hy).sub (hy.mul hg))
  have he := (hb.sub (linear F.P hr)).prodMk (hc.sub (hB.add (linear S (hC.add (hD.add hg)))))
  have hd' := (F.analytic_residual J S).hasStrictFDerivAt.hasFDerivAt
  have he' := hd'.comp_hasDerivAt_of_eq 0 (ha.prodMk (hb.prodMk hc)) (by simp; rfl)
  have hu := he'.unique he
  simpa [sub_eq_add_neg] using! hu


theorem solver :
    ∃ g : A → A × A, g 0 = 0 ∧ AnalyticAt ℝ g 0 ∧
      (∀ x, fderiv ℝ g 0 x = (0, (1/2:ℝ) • F.C 0 (F.P x))) ∧
      (∀ᶠ x in 𝓝 (0:A), F.residual J S (x,g x) = 0) ∧
      (∀ᶠ z in 𝓝 (0:A × A × A), F.residual J S z = 0 → z.2 = g z.1) := by
  let B := ((ContinuousLinearMap.snd ℝ A A).comp (fderiv ℝ (F.residual J S) 0)).comp
    ((ContinuousLinearMap.inr ℝ A (A × A)).comp (ContinuousLinearMap.inl ℝ A A))
  let D := (ContinuousLinearEquiv.refl ℝ A).skewProd (ContinuousLinearEquiv.refl ℝ A) B
  have hD : ∀ v, fderiv ℝ (F.residual J S) 0 (0,v) = D v := by
    rintro ⟨v,g⟩
    change _ = (v,g + (fderiv ℝ (F.residual J S) 0 (0,v,0)).2)
    rw [deriv_residual,deriv_residual]
    simp [sub_eq_add_neg]
  obtain ⟨g,hg,ha,hd,he,hu⟩ := implicit_zero _ D (F.analytic_residual J S) (F.residual_zero J S) hD
  refine ⟨g,hg,ha,?_,he,hu⟩
  intro x
  rw [hd]
  change -D.symm (fderiv ℝ (F.residual J S) 0 (x,0,0)) = _
  rw [deriv_residual]
  simp [D]


section Reflection
variable [StarModule ℝ A]
omit [CompleteSpace A]

omit [StarModule ℝ A] in
theorem star_P (x : A) : star (F.P x) = F.P (star x) := by
  simp [P_def,F.star_E]

theorem star_block (x : A) (i : Fin 4) : star (F.block x i) = F.block (star x) i := by
  simp [block,rotate,F.star_T,F.star_s,mul_assoc]

theorem star_mu (x : A) : star (F.mu x) = F.mu (star x) := by
  simp [mu,star_sum,F.star_block,F.star_s,star_smul]

theorem star_R (x v : A) (i : Fin 4) : star (F.R x v i) = -F.R (star x) (star v) i := by
  simp [R,twirl,F.star_T,mul_assoc]

theorem star_dmu (x v : A) : star (F.dmu x v) = F.dmu (star x) (star v) := by
  simp [dmu,star_sum,F.star_R,F.star_block,bracket,star_smul,sub_eq_add_neg,add_comm]

theorem star_B (x : A) : star (F.B x) = -F.B (star x) := by
  have hu (i : Fin 4) (y : A) : star (F.U i y) = -F.U i (star y) := by simp [F.star_U]
  simp only [B,star_sum,star_smul,star_trivial,hu,twirl,star_sub,star_mul,star_resolv,
    star_neg,F.star_s,F.star_T,mul_assoc,neg_neg,smul_neg,Finset.sum_neg_distrib]


theorem star_adjoint (x : A) (f g : Fin 4 → A) (h : ∀ i, star (f i) = -g i) :
    star (F.adjoint x f) = -F.adjoint (star x) g := by
  have hu (i : Fin 4) (y : A) : star (F.U i y) = -F.U i (star y) := by simp [F.star_U]
  simp [adjoint,star_sum,star_smul,hu,twirl,rotate,bracket,F.star_s,F.star_T,mul_assoc,h,
    Finset.sum_neg_distrib,sub_eq_add_neg,add_comm]

theorem star_C (x v : A) : star (F.C x v) = -F.C (star x) (star v) :=
  F.star_adjoint x _ _ (F.star_R x v)

theorem star_D (x g : A) : star (F.D x g) = -F.D (star x) (-star g) :=
  F.star_adjoint x _ _ (fun _ => (neg_neg _).symm)

theorem reflected (hJ : ∀ x, J (star x) = star (J x))
    (hS : ∀ x, S (star x) = star (S x)) {x v g : A} (hs : star x = x)
    (h : F.residual J S (x,v,g) = 0) :
    F.residual J S (x,star v,-star g) = 0 := by
  have h1 := congrArg (fun z => star (Prod.fst z)) h
  have h2 := congrArg (fun z => -star (Prod.snd z)) h
  apply Prod.ext
  · have ea (a b : A) : star (bracket a b) = bracket (-star a) (star b) := by
      simp [bracket,sub_eq_add_neg,add_comm]
    simpa only [residual,rhsV,ea,F.star_P,F.star_mu,F.star_dmu,
      X,←hJ,←hS,hs,star_add,star_sub,star_zero,Prod.fst_zero,map_neg] using h1
  · simpa only [residual,rhsG,F.star_P,F.star_B,F.star_C,F.star_D,
      X,←hJ,←hS,hs,star_add,star_sub,star_zero,Prod.snd_zero,map_neg,neg_sub,
      neg_add,neg_neg,neg_zero,star_neg,sub_eq_add_neg,map_add] using h2

end Reflection

theorem solve_gauge [StarModule ℝ A] [ContinuousStar A]
    (hJ : ∀ x, J (star x) = star (J x))
    (hS : ∀ x, S (star x) = star (S x))
    (eJ : ∀ x, J (F.E x) = F.E (J x))
    (eS : ∀ x, S (F.E x) = F.E (S x)) :
    ∃ V G : A → A, V 0 = 0 ∧ G 0 = 0 ∧ AnalyticAt ℝ V 0 ∧ AnalyticAt ℝ G 0 ∧
      (∀ x, fderiv ℝ V 0 x = 0) ∧ (∀ x, fderiv ℝ G 0 x = (1/2:ℝ) • F.C 0 (F.P x)) ∧
      ∀ᶠ a in 𝓝 (0:A), star a = a → F.E a = 0 →
        let x := a + J (V a)
        star x = x ∧ F.E x = 0 ∧ F.Good x ∧
        star (G a) = -G a ∧ F.E (V a) = 0 ∧
        G a = F.rhsG S x (V a) (G a) ∧ V a = F.P (F.rhsV S x (V a) (G a)) := by
  obtain ⟨g,h0,ha,hd,he,hu⟩ := F.solver J S
  let V := fun x => (g x).1
  let G := fun x => (g x).2
  have hv : AnalyticAt ℝ V 0 := ((ContinuousLinearMap.fst ℝ A A).analyticAt _).comp ha
  have hg : AnalyticAt ℝ G 0 := ((ContinuousLinearMap.snd ℝ A A).analyticAt _).comp ha
  refine ⟨V,G,by simp [V,h0],by simp [G,h0],hv,hg,?_,?_,?_⟩
  · intro a
    have H := (ContinuousLinearMap.fst ℝ A A).hasFDerivAt.comp 0 ha.hasStrictFDerivAt.hasFDerivAt
    change fderiv ℝ (ContinuousLinearMap.fst ℝ A A ∘ g) 0 a = _
    rw [H.fderiv,ContinuousLinearMap.comp_apply,hd]; rfl
  · intro a
    have H := (ContinuousLinearMap.snd ℝ A A).hasFDerivAt.comp 0 ha.hasStrictFDerivAt.hasFDerivAt
    change fderiv ℝ (ContinuousLinearMap.snd ℝ A A ∘ g) 0 a = _
    rw [H.fderiv,ContinuousLinearMap.comp_apply,hd]; rfl
  have htv : Tendsto V (𝓝 0) (𝓝 0) := by simpa [V,h0] using hv.continuousAt.tendsto
  have htg : Tendsto G (𝓝 0) (𝓝 0) := by simpa [G,h0] using hg.continuousAt.tendsto
  have htr : Tendsto (fun a => (a,star (V a),-star (G a))) (𝓝 (0:A)) (𝓝 0) := by
    simpa using! (tendsto_id : Tendsto id (𝓝 (0:A)) (𝓝 0)).prodMk_nhds
      (htv.star.prodMk_nhds htg.star.neg)
  have htx : Tendsto (fun a => a + J (V a)) (𝓝 (0:A)) (𝓝 0) := by
    simpa using! (tendsto_id : Tendsto id (𝓝 (0:A)) (𝓝 0)).add ((J.continuous.tendsto _).comp htv)
  filter_upwards [he,htr.eventually hu,htx.eventually F.good_nhds] with a h h' hgood
  intro hs ea
  have hr := h' (F.reflected J S hJ hS hs h)
  have sr : star (V a) = V a := congrArg Prod.fst hr
  have sg : -star (G a) = G a := congrArg Prod.snd hr
  have ev : V a = F.P (F.rhsV S (F.X J (a,g a)) (F.P (V a)) (F.P (G a))) :=
    sub_eq_zero.mp (congrArg Prod.fst h)
  have eg : G a = F.rhsG S (F.X J (a,g a)) (F.P (V a)) (F.P (G a)) :=
    sub_eq_zero.mp (congrArg Prod.snd h)
  have ev0 : F.E (V a) = 0 := by rw [ev,E_P]
  have eg0 : F.E (G a) = 0 := by
    rw [eg,rhsG,map_add,←eS,map_add F.E,map_add F.E,E_P,E_B,C,D,E_adjoint,E_adjoint]
    simp
  have ex0 : F.E (a + J (V a)) = 0 := by rw [map_add,ea,←eJ,ev0,map_zero,zero_add]
  have px : F.X J (a,g a) = a + J (V a) := by
    change F.P (a + J (V a)) = _
    rw [P_def,ex0,sub_zero]
  have pv : F.P (V a) = V a := by rw [P_def,ev0,sub_zero]
  have pg : F.P (G a) = G a := by rw [P_def,eg0,sub_zero]
  rw [px,pv,pg] at ev eg
  exact ⟨by rw [star_add,hs,←hJ,sr],ex0,hgood,neg_eq_iff_eq_neg.mp sg,ev0,eg,ev⟩

end SynchronousBinary.Tsirelson.Response.Frame
