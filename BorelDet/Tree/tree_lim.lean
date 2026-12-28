/- From A-formalization-of-Borel-determinacy-in-Lean by Sven Manthe, commit 42bc874, Apache-2.0. Changed for Lean 4.37.1 and the module system. -/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import BorelDet.Tree.restrict_tree
public import BorelDet.Basic.inv_limit_nat

@[expose] public section

namespace Descriptive.Tree
open Classical CategoryTheory

universe u
noncomputable section
variable {A B : Type u} {m k n : ℕ}
/-- Object function of adjoint of `res k` -/
def constTreeObj (k : ℕ) (A : Type*) : tree A where
  val := {x | ∃ m ≤ k, x ∈ Set.range (List.replicate m)}
  property := by
    rintro x a ⟨m, hm, ⟨b, h⟩⟩; rcases m with _ | m
    · simp at h
    · rw [List.replicate_succ'] at h
      exact ⟨m, ⟨by omega, ⟨b, List.append_inj_left' h rfl⟩⟩⟩
@[simp] lemma mem_constTree (a : A) (h : m ≤ k) :
  List.replicate m a ∈ constTreeObj k A := by
  use m; simp [h]
def headD (x : constTreeObj k A) : A := x.prop.choose_spec.2.choose
@[simp] lemma eq_replicate_headD (x : constTreeObj k A) :
  List.replicate x.val.length (headD x) = x := by
  nth_rw 2 [← x.prop.choose_spec.2.choose_spec]
  nth_rw 1 [← x.prop.choose_spec.2.choose_spec]
  symm; apply List.eq_replicate_of_mem; intro _; apply List.eq_of_mem_replicate
lemma headD_nonempty (x : constTreeObj k A) (h : x.val ≠ []) : headD x = x.val.head h := by
  rw [← eq_replicate_headD] at h; rw [← List.head_replicate h]; simp
@[simp] lemma constTree_length (x : constTreeObj k A) : x.val.length ≤ k := by
  obtain ⟨_, ⟨_, h, ⟨_, rfl⟩⟩⟩ := x; simp [h]
@[simp] lemma constTree_zero (x : constTreeObj 0 A) : x.val = [] := by
  apply List.eq_nil_of_length_eq_zero; linarith [constTree_length x]
/-- Adjoint of `res k` -/
@[implicit_reducible] def constTree (k : ℕ) : Type* ⥤ Trees where
  obj A := ⟨A, constTreeObj k A⟩
  map f := {
    toFun := fun x ↦ ⟨List.map f x.val, by
      obtain ⟨n, _, ⟨_, h⟩⟩ := x.prop; use n; rw [← h, List.map_replicate]
      exact ⟨‹_›, _, rfl⟩⟩
    monotone' := fun _ _ h ↦ List.IsPrefix.map _ h
    h_length := by simp
  }
  map_id _ := by ext1 x; exact Subtype.ext x.val.map_id
  map_comp f g := by 
    ext1 x; exact Subtype.ext (List.map_map (l := x.val) (f := ⇑(ConcreteCategory.hom f))
      (g := ⇑(ConcreteCategory.hom g))).symm
@[simp] lemma head_constTree_map {B} (k : ℕ) (f : A ⟶ B)
  {x : constTreeObj k A} (h : x.val ≠ []) :
  List.head (((constTree k).map f) x).val (LenHom.map_ne_nil _ h)
  = f (List.head x.val h) :=
  List.head_map (f := ⇑(ConcreteCategory.hom f)) (l := x.val) _
lemma headD_replicate (hk : k ≠ 0) (a : A) h :
  headD (k := k) ⟨List.replicate k a, h⟩ = a := by
  rw [headD_nonempty _ (by simpa using hk)]; simp
lemma headD_map (f : A ⟶ B) (x : constTreeObj k A) (h : x.val ≠ []) :
  headD (k := k) ((constTree k).map f x) = f (headD x) := by
  rw [headD_nonempty _ (LenHom.map_ne_nil ((constTree k).map f) h), headD_nonempty _ h]
  exact head_constTree_map k f h
def resEq_unit k : 𝟭 _ ⟶ constTree k ⋙ resEq k where
  app _ := ↾fun a ↦ ⟨List.replicate k a, mem_constTree a le_rfl, List.length_replicate⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ resEq_ext _ _ List.map_replicate.symm
def resEq_counit_comp k T : (constTree k).obj ((resEq k).obj T) ⟶ T where
  toFun := fun x ↦ take x.val.length ⟨(headD x).val, resEq_mem (headD x)⟩
  monotone' := by
    intro x y h; dsimp only [rem_trees_snd]; by_cases hx : x.val = []
    · simp only [hx, take_coe, List.length_nil, le_def_trees, List.take_zero, List.nil_prefix]
    · have h' : headD x = headD y :=
        (headD_nonempty x hx).trans ((h.head hx).trans (headD_nonempty y _).symm)
      simp only [h', le_def_trees, List.prefix_take_iff,
        List.take_prefix, List.length_take, resEq_len, constTree_length,
        min_eq_left, List.IsPrefix.length_le h, and_self, take_coe]
  h_length _ := by simp only [take_coe, List.length_take, resEq_len, constTree_length, min_eq_left]
def resEq_counit k : resEq k ⋙ constTree k ⟶ 𝟭 _ where
  app := resEq_counit_comp k
  naturality := by
    intro S T f; ext1 x; ext1
    show (headD (k := k) ((constTree k).map ((resEq k).map f) x)).val.take
      ((constTree k).map ((resEq k).map f) x).val.length
      = (f (take x.val.length ⟨(headD x).val, resEq_mem (headD x)⟩)).val
    rw [take_apply_val, LenHom.h_length_simp]
    by_cases hxl : x.val = []
    · simp [hxl]
    · rw [headD_map _ _ hxl]; rfl
def resEqAdj (k : ℕ) : constTree k ⊣ resEq k := Adjunction.mkOfUnitCounit {
  unit := resEq_unit k
  counit := resEq_counit k
  left_triangle := by
    apply NatTrans.ext; funext A; ext1 x; ext1
    show (headD (k := k) ((constTree k).map ((resEq_unit k).app A) x)).val.take
      ((constTree k).map ((resEq_unit k).app A) x).val.length = x.val
    rw [LenHom.h_length_simp]
    by_cases hxl : x.val = []
    · simp [hxl]
    · rw [headD_map _ _ hxl]
      show (List.replicate k (headD x)).take x.val.length = x.val
      rw [List.take_replicate, min_eq_left (constTree_length x), eq_replicate_headD]
  right_triangle := by
    apply NatTrans.ext; funext T
    refine ConcreteCategory.hom_ext _ _ fun (x : (resEq k).obj T) ↦ resEq_ext _ _ ?_
    show (headD (k := k) ⟨List.replicate k x, mem_constTree x le_rfl⟩).val.take
      (List.replicate k x).length = x.val
    have hxl : x.val.length = k := x.prop.2
    rw [List.length_replicate]; rcases k with _ | _
    · simpa only [List.take_zero] using (List.eq_nil_of_length_eq_zero hxl).symm
    · rw [headD_replicate (Nat.succ_ne_zero _), List.take_of_length_le hxl.le]
}
instance (k : ℕ) : Functor.IsRightAdjoint (Tree.resEq k) :=
  ⟨Tree.constTree k, ⟨Tree.resEqAdj k⟩⟩
instance (k : ℕ) : Limits.PreservesLimitsOfSize (Tree.resEq k) :=
  (Tree.resEqAdj k).rightAdjoint_preservesLimits

section TreeLimits
variable {J : Type} [Category J] (F : J ⥤ Trees)
/-- Object function of limit functor in `Trees` -/
def limObj : tree (∀ j, (F.obj j).1) where
  val := { x | ∃ (h : ∀ j, x.mapEval j ∈ (F.obj j).2),
    ∀ ⦃i j⦄ (f : i ⟶ j), (F.map f ⟨_, h i⟩).val = x.mapEval j }
  property := by
    intro x a ⟨h1, h2⟩; use fun j ↦ mem_of_append (y := [a j]) (by
      simpa only [List.map_append, List.map_cons, List.map_nil] using h1 j)
    intro _ _ f; specialize h2 f; apply_fun List.take x.length at h2
    simp_rw [List.map_append, List.map_cons, List.map_nil, ← take_apply_val] at h2
    convert h2 <;> simp only [List.length_map, le_refl, List.take_append_of_le_length,
      ← List.map_take, List.take_length, take_coe]
@[implicit_reducible] def limCone : Limits.Cone F where
  pt := ⟨_, limObj F⟩
  π := {
    app := fun j ↦ {
      toFun := fun x ↦ ⟨x.val.mapEval j, x.prop.1 j⟩
      monotone' := fun _ _ h ↦ h.map _
      h_length := by simp_rw [List.length_map, implies_true]
    }
    naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ tree_ext (x.prop.2 f).symm
  }
lemma mapEval_zip_cone (s : Limits.Cone F) (x : s.pt) j :
  List.mapEval j (List.zipFun (n := x.val.length) (fun j ↦ ((s.π.app j) x).val)
    (fun _ ↦ LenHom.h_length_simp _ x)) = ((s.π.app j) x).val := List.mapEval_zip _ _
def isLimit_lift (s : Limits.Cone F) : s.pt ⟶ (limCone F).pt where
  toFun x := ⟨List.zipFun (n := x.val.length) (fun j ↦ ((s.π.app j) x).val)
    (fun _ ↦ LenHom.h_length_simp _ x), by
    refine ⟨fun j ↦ by rw [List.mapEval_zip]; exact SetLike.coe_mem _, fun i j f ↦ ?_⟩
    rw [mapEval_zip_cone F s x j, ← s.w f]
    exact congr_arg (fun y ↦ (F.map f y).val) (Subtype.ext (mapEval_zip_cone F s x i))⟩
  monotone' x y h := List.zipFun_mono _ _ _ _ h.length_le (fun j ↦ (s.π.app j).monotone' h)
  h_length _ := List.zipFun_len _ _

def isLimit : Limits.IsLimit (limCone F) where
  lift := isLimit_lift F
  fac s j := by ext1 x; exact Subtype.ext (mapEval_zip_cone F s x j)
  uniq s f h := by
    ext1 x; ext1; apply List.mapEval_joint_epi
    · rw [LenHom.h_length_simp, LenHom.h_length_simp]
    · intro j; exact (congr_arg (fun g : s.pt ⟶ F.obj j ↦ (g x).val) (h j)).trans
        (mapEval_zip_cone F s x j).symm
end TreeLimits

lemma proj_fixing (F : ℕᵒᵖ ⥤ Trees) (k : ℕ)
  (hF : ∀ n, Tree.Fixing (k + n) (F.map (homOfLE (Nat.le_succ n)).op)) n :
  Fixing (k + n) ((limCone F).π.app (Opposite.op n)) :=
  (fixing_iff_fixingEq (k + n) _).mpr (fun m hm ↦
    ⟨nat_add_initial (Limits.isLimitOfPreserves (resEq m) (isLimit F)) n (fun p hp ↦
      ((fixing_iff_fixingEq (k + n) _).mp (by synth_fixing) m hm).prop) n le_rfl⟩)

end
end Descriptive.Tree
