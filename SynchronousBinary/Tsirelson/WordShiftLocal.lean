import SynchronousBinary.Tsirelson.WordShiftFinite

/-! From (9.3) to (9.5), including the uniform remainder in both the
trial and competing matrix models. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Shift
open Physical Matrix ScalarTrace
open Six.Front.DoubleLimit (U)
open scoped Matrix.Norms.L2Operator ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {A : Type} [CStarAlgebra A]
  {w : Rigid.Weights n} {V : Rigid.Mat n} {hv : Vᵀ * V = 1}
  {a : Parameters} {o : Option I ≃ Rigid.Site n}
  {c f : I → ℝ} {κ t μ M ε H δ : ℝ}

def StableAt (w : Rigid.Weights n) (δ ε : ℝ) :=
  ∀ (B : Type) [CStarAlgebra B] [Nontrivial B] (S T U V : B),
      IsSelfAdjoint S → IsSelfAdjoint T → IsSelfAdjoint U → IsSelfAdjoint V →
      S*S = 1 → T*T = 1 → U*U = 1 → V*V = 1 → ‖Rigid.Defect w S T U V‖ < δ →
      Rigid.Near w ε S T U V

lemma face_defect (hw : a.w = realW w) (Y : Fin 5 → A)
    (hy : face Y (offsetParams w a t κ).w (offsetParams w a t κ).b t) :
    Rigid.Defect w (extract Y 0) (extract Y 1) (extract Y 2) (extract Y 3) =
      t • center (ratio n κ) (Y 4) := by
  change face Y a.w (w.b - t * ratio n κ) t at hy
  rw [hw] at hy
  rw [Rigid.Defect]
  change (plus Y (realW w) 0 1 + plus Y (realW w) 2 3) - _ = _
  unfold face at hy
  rw [hy,center]
  module

theorem DiagonalAt.local_data_affine (d : DiagonalAt w V o a t μ c f)
    (b : BoundedAt w V hv a M) (hk : 0 ≤ κ) (hu : κ ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (he : 2*t < ε) (hh : 0 ≤ H) (hm : 4*H ≤ M)
    (hd : 2*t < δ) (stable : StableAt w δ ε)
    (sec : ∀ N : Model,
      Forward ((gens w V hv).frame N.A) H ε ∧ Backward ((gens w V hv).frame N.A) H ε)
    (N : Model) (hn : FaceModel N)
    (P : Matrix (Option I) (Option I) N.A) (hp : Solution N κ P) :
    LocalData N P c κ t μ (allowance I M t) (coefficients w V hv o a) f := by
  refine ⟨offsetParams w a t κ,?_,?_⟩
  · obtain ⟨T,φ,hT,hφ⟩ := trial_model_of face_amplifications hn n
    let R := (relabel o).symm P
    have eq : (spectralBlocks o N.real).π R = P := (relabel o).apply_symm_apply P
    have hR := hp.1.map (relabel o).symm.toStarAlgHom
    have hs : (∑ i, (spectralBlocks o N.real).π R i i) = κ • (1:N.A) := by
      rw [eq]
      exact hp.2
    obtain ⟨Y,hY,hf,hexp⟩ := (d.spectral b hk hu N.real).forward (sec N).1
      ht ht1 he hh hm R hR hs
    -- This is the only approximation query. All four weights and t are positive.
    have hw : ∀ i, 0 < (offsetParams w a t κ).w i := by
      change ∀ i, 0 < a.w i
      rw [d.weights]
      intro i
      fin_cases i
      · exact w.hu
      · exact w.hv
      · exact w.hw
      · exact w.hz
    have hy := fun i => (hY i).map φ
    have hface := map_face φ Y hf
    have hmom := Five.Ready.compare (X := T.space) hT ⟨T.faithful,T.normal⟩
      (φ ∘ Y) hy _ _ t hw ht hface
    refine ⟨T,φ ∘ Y,hmom,hy,hface,?_⟩
    rw [map_reading φ hφ]
    rw [eq] at hexp
    exact hexp

  · intro C Y hy hf
    let : Nontrivial C.A := ⟨1,0,fun h => one_ne_zero
      (C.unit.symm.trans ((congrArg C.τ h).trans (map_zero C.τ)))⟩
    have h := extract_sym Y hy
    have hb := stable C.A (extract Y 0) (extract Y 1) (extract Y 2) (extract Y 3)
      (h 0).1 (h 1).1 (h 2).1 (h 3).1 (h 0).2 (h 1).2 (h 2).2 (h 3).2 (by
        rw [face_defect d.weights Y hf]
        exact (small_center (hy 4) (ratio_bound hk hu) ht.le).trans_lt hd)
    obtain ⟨D,φ,hφ,hnear⟩ := competing_model C w V hv (extract Y) hb
    have close (i) : ‖extract (φ ∘ Y) i - ((gens w V hv).frame D.A).s i‖ < ε := by
      have hx : extract (φ ∘ Y) i = φ (extract Y i) := by
        simp only [extract,sym,Function.comp_apply,map_add,map_sub,map_one]
      rw [hx]
      exact hnear i
    obtain ⟨Q,hq,hs,hexp⟩ := (d.spectral b hk hu D.real).backward (sec (ofMatrix D)).2
      ht ht1 hh hm (bigTrace_cyclic D.real D.cyclic) (φ ∘ Y)
      (fun i => (hy i).map φ) (map_face φ Y hf) close
    rw [map_reading φ hφ] at hexp
    exact ⟨D,Q,hq,hs,hexp⟩

theorem DiagonalAt.local_data (d : DiagonalAt w V o a t μ c f)
    (b : BoundedAt w V hv a M) (hk : 0 ≤ κ) (hu : κ ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (he : 2*t < ε) (hh : 0 ≤ H) (hm : 4*H ≤ M)
    (hd : 2*t < δ) (stable : StableAt w δ ε)
    (sec : ∀ N : Model,
      Forward ((gens w V hv).frame N.A) H ε ∧ Backward ((gens w V hv).frame N.A) H ε)
    (N : Model) (hn : Tested 5 N)
    (P : Matrix (Option I) (Option I) N.A) (hp : Solution N κ P) :
    LocalData N P c κ t μ (allowance I M t) (coefficients w V hv o a) f :=
  d.local_data_affine b hk hu ht ht1 he hh hm hd stable sec N (.inl hn) P hp

end SynchronousBinary.Tsirelson.Word.Shift
