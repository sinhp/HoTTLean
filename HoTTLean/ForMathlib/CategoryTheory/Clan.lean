import HoTTLean.ForMathlib.CategoryTheory.MorphismProperty.OverAdjunction
import Mathlib.CategoryTheory.Functor.TwoSquare
import HoTTLean.ForMathlib.CategoryTheory.Comma.Over.Pushforward
import HoTTLean.ForMathlib.CategoryTheory.MorphismProperty.Limits
import HoTTLean.ForMathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import HoTTLean.ForMathlib
import HoTTLean.ForMathlib.CategoryTheory.NatTrans
import Mathlib.Tactic.DepRewrite
import Poly.ForMathlib.CategoryTheory.LocallyCartesianClosed.BeckChevalley
import HoTTLean.ForMathlib.CategoryTheory.Yoneda
import Poly.ForMathlib.CategoryTheory.LocallyCartesianClosed.Presheaf
import HoTTLean.ForMathlib.CategoryTheory.Adjunction.PartialAdjoint
import HoTTLean.ForMathlib.CategoryTheory.Comma.Presheaf.Basic
import HoTTLean.ForMathlib.CategoryTheory.Functor.FullyFaithful

/-! ## Clans and π-clans -/

universe w v u v₁ u₁

noncomputable section

namespace CategoryTheory

open Category Limits MorphismProperty

/-- A clan is a category equipped with a class of fibrations `R` that contains all morphisms
to terminal objects, is multiplicative, has pullbacks of fibrations along arbitrary morphisms,
is stable under base change, and respects isomorphisms. -/
class Clan {C : Type u} [Category.{v} C] (R : MorphismProperty C) : Prop extends
  R.HasObjects, R.IsMultiplicative, R.HasPullbacks, R.IsStableUnderBaseChange, R.RespectsIso

/-- A π-clan is a clan whose fibrations admit dependent products (pushforwards) along
fibrations, and such pushforwards are again fibrations. -/
class PiClan {C : Type u} [Category.{v} C] (R : MorphismProperty C) : Prop extends
  Clan R, R.HasPushforwards R, R.IsStableUnderPushforwards R

variable {C : Type u} [Category.{v} C] {C' : Type u₁} [Category.{v₁} C'] (F : C ⥤ C')

/-- A functor preserves a morphism property when it maps morphisms in `R` to morphisms in `R'`. -/
class Functor.PreservesMorphismProperty (R : MorphismProperty C) (R' : MorphismProperty C') :
    Prop where
  map_mem {X Y : C} (f : X ⟶ Y) : R f → R' (F.map f)

/-- Apply `Functor.PreservesMorphismProperty.map_mem` to a morphism. -/
abbrev Functor.map_mem {R : MorphismProperty C} {R' : MorphismProperty C'}
    [F.PreservesMorphismProperty R R'] {X Y : C} (f : X ⟶ Y) : R f → R' (F.map f) :=
  PreservesMorphismProperty.map_mem f

/-- A functor preserves pullbacks of morphisms satisfying `R`. -/
class Functor.PreservesPullbacksOf (R : MorphismProperty C) : Prop where
  pb {P X Y Z : C} (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    R snd → IsPullback fst snd f g → IsPullback (F.map fst) (F.map snd) (F.map f) (F.map g)

/-- Representable chosen pullbacks of a presheaf map. -/
structure RepresentableChosenPullbacks {X Y : Psh C} (f : X ⟶ Y) where
  ext {Γ : C} (A : y(Γ) ⟶ Y) : C
  disp {Γ : C} (A : y(Γ) ⟶ Y) : ext A ⟶ Γ
  var {Γ : C} (A : y(Γ) ⟶ Y) : y(ext A) ⟶ X
  disp_pullback {Γ : C} (A : y(Γ) ⟶ Y) :
    IsPullback (var A) ym(disp A) f A

theorem NatTrans.isIso_of_whiskerRight_isIso {C D E : Type*} [Category C] [Category D] [Category E]
    {G H : C ⥤ D} (α : G ⟶ H) (F : D ⥤ E) [IsIso (_root_.CategoryTheory.Functor.whiskerRight α F)]
    [F.ReflectsIsomorphisms] : IsIso α := by
  rw [NatTrans.isIso_iff_isIso_app] at *
  intro
  apply (config := {allowSynthFailures := true})
    _root_.CategoryTheory.Functor.ReflectsIsomorphisms.reflects F
  cat_disch

namespace MorphismProperty

variable (R : MorphismProperty C)

/-- The chosen terminal object in `R.Over ⊤ X`. -/
abbrev chosenTerminal [R.ContainsIdentities] (X : C) : R.Over ⊤ X := .mk ⊤ (𝟙 X) (R.id_mem _)

/-- Pulling back the terminal object in `R.Over ⊤ Y` yields the terminal object in `R.Over ⊤ X`. -/
def Over.pullback_obj_chosenTerminal [R.IsStableUnderBaseChange] [R.ContainsIdentities]
    {X Y : C} (f : X ⟶ Y) [R.HasPullbacksAlong f] :
    (Over.pullback R ⊤ f).obj (R.chosenTerminal Y) ≅ R.chosenTerminal X :=
  have : HasPullback (𝟙 Y) f := HasPullbacksAlong.hasPullback (𝟙 Y) (R.id_mem Y)
  MorphismProperty.Over.isoMk (IsPullback.id_vert f).isoPullback.symm (by
    dsimp [Over.pullback, chosenTerminal]
    erw [(IsPullback.id_vert f).isoPullback_inv_snd]
    rfl)

variable [R.HasPullbacks] [R.IsStableUnderBaseChange]

/-- Yoneda embedding restricted to `R.Over ⊤ X ⥤ CategoryTheory.Over y(X)`. -/
@[simp]
protected abbrev Over.yoneda (X : C) : R.Over ⊤ X ⥤ CategoryTheory.Over y(X) :=
  Over.forget _ _ _ ⋙ CategoryTheory.Over.post yoneda

/-- `Over.pullback` along an identity is naturally isomorphic to the identity functor. -/
@[simps! hom_app_left inv_app_left]
noncomputable def Over.pullbackId (P Q : MorphismProperty C) (X : C)
    [Q.IsMultiplicative] [P.IsStableUnderBaseChange] [Q.IsStableUnderBaseChange]
    [Q.RespectsIso] : Over.pullback P Q (𝟙 X) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun A ↦
      let pb : IsPullback (𝟙 A.left) A.hom A.hom (𝟙 X) := IsPullback.id_horiz A.hom
      Over.isoMk pb.isoPullback.symm (by
        dsimp [Over.pullback]
        erw [pb.isoPullback_inv_snd]
        rfl))
    (fun {X_1 Y_1} f => by
      ext
      have hinv (Z : P.Over Q X) :
          (IsPullback.id_horiz Z.hom).isoPullback.symm.hom = pullback.fst Z.hom (𝟙 X) :=
        (Category.comp_id _).symm.trans (IsPullback.id_horiz Z.hom).isoPullback_inv_fst
      change ((Over.pullback P Q (𝟙 X)).map f).left ≫
          (IsPullback.id_horiz Y_1.hom).isoPullback.symm.hom =
        (IsPullback.id_horiz X_1.hom).isoPullback.symm.hom ≫ f.left
      erw [Over.pullback_map_left, hinv Y_1, hinv X_1, pullback.lift_fst])

/-- The canonical natural isomorphism between iterated pullbacks around a commuting square. -/
def pullbackPullbackTwoSquare {T : Type u} [Category.{v} T] {R : MorphismProperty T}
    {X Y Z W : T} (h : X ⟶ Z) (f : X ⟶ Y) (g : Z ⟶ W) (k : Y ⟶ W) (sq : h ≫ g = f ≫ k)
    [R.IsStableUnderBaseChangeAlong h] [R.IsStableUnderBaseChangeAlong f]
    [R.IsStableUnderBaseChangeAlong g] [R.IsStableUnderBaseChangeAlong k]
    [R.HasPullbacksAlong h] [R.HasPullbacksAlong f] [R.HasPullbacksAlong g]
    [R.HasPullbacksAlong k] : TwoSquare (Over.pullback R ⊤ k) (Over.pullback R ⊤ g)
    (Over.pullback R ⊤ f) (Over.pullback R ⊤ h) :=
  (Over.pullbackComp f k).inv ≫ (Over.pullbackCongr sq).inv ≫ (Over.pullbackComp h g).hom

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma pullbackPullbackTwoSquare_app_left {T : Type u} [Category.{v} T] {R : MorphismProperty T}
    {X Y Z W : T} (h : X ⟶ Z) (f : X ⟶ Y) (g : Z ⟶ W) (k : Y ⟶ W) (sq : h ≫ g = f ≫ k)
    [R.IsStableUnderBaseChangeAlong h] [R.IsStableUnderBaseChangeAlong f]
    [R.IsStableUnderBaseChangeAlong g] [R.IsStableUnderBaseChangeAlong k]
    [R.HasPullbacksAlong h] [R.HasPullbacksAlong f] [R.HasPullbacksAlong g]
    [R.HasPullbacksAlong k] (A : R.Over ⊤ W) :
    ((pullbackPullbackTwoSquare h f g k sq).app A).left =
    pullback.lift (pullback.map _ _ _ _ (pullback.fst _ _) h k
      (by simp [pullback.condition]) sq.symm) (pullback.snd _ _) (by cat_disch) := by
  dsimp [pullbackPullbackTwoSquare, TwoSquare.natTrans]
  simp only [Over.pullbackComp_inv_app_left, Over.pullbackCongr_inv_app_left,
    Over.pullbackComp_hom_app_left, pullback.congrHom_inv]
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc]
      erw [pullbackLeftPullbackSndIso_inv_fst, pullback.lift_fst, Category.comp_id,
        pullback.lift_fst, Category.comp_id, pullback.lift_fst, Category.comp_id,
        pullbackLeftPullbackSndIso_hom_fst]
      simp
      rfl
    · simp only [Category.assoc]
      erw [pullbackLeftPullbackSndIso_inv_fst_snd, pullback.lift_snd_assoc, Category.comp_id,
        pullback.lift_snd_assoc, Category.comp_id, pullback.lift_snd_assoc, Category.comp_id,
        pullbackLeftPullbackSndIso_hom_snd_assoc, pullback.lift_fst_assoc, pullback.lift_snd]
      rfl
  · simp only [Category.assoc]
    erw [pullbackLeftPullbackSndIso_inv_snd_snd, pullback.lift_snd, Category.comp_id,
      pullback.lift_snd, Category.comp_id, pullback.lift_snd, Category.comp_id,
      pullbackLeftPullbackSndIso_hom_snd, pullback.lift_snd]
    rfl

/-- Fixing a commutative square,
```
   Y - k → W
   ∧        ∧
 f |        | g
   |        |
   X - h → Z
```
`pullbackMapTwoSquare` is the Beck-Chevalley natural transformation for `Over.map` between
the `MorphismProperty.Over` categories,
of type `pullback f ⋙ map h ⟶ map k ⋙ pullback g`.
```
           map k
 R.Over Y --------> R.Over W
    |                  |
    |                  |
pullback f     ↗    pullback g
    |                  |
    v                  V
 R.Over X  --------> R.Over Z
            map h
```
-/
def pullbackMapTwoSquare {T : Type u} [Category.{v} T] (R : MorphismProperty T)
    [R.IsStableUnderComposition]
    {X Y Z W : T} (h : X ⟶ Z) (f : X ⟶ Y) (g : Z ⟶ W) (k : Y ⟶ W) (rk : R k) (rh : R h)
    [R.IsStableUnderBaseChangeAlong h] [R.IsStableUnderBaseChangeAlong f]
    [R.IsStableUnderBaseChangeAlong g] [R.IsStableUnderBaseChangeAlong k]
    [R.HasPullbacksAlong h] [R.HasPullbacksAlong f] [R.HasPullbacksAlong g]
    [R.HasPullbacksAlong k] (sq : h ≫ g = f ≫ k) :
    TwoSquare (MorphismProperty.Over.pullback R ⊤ f) (MorphismProperty.Over.map ⊤ rk)
      (MorphismProperty.Over.map ⊤ rh)
      (MorphismProperty.Over.pullback R ⊤ g) :=
  (mateEquiv (MorphismProperty.Over.mapPullbackAdj R ⊤ k rk trivial)
    (MorphismProperty.Over.mapPullbackAdj R ⊤ h rh trivial)).symm <|
    pullbackPullbackTwoSquare _ _ _ _ sq

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma pullbackMapTwoSquare_app_left {T : Type u} [Category.{v} T] (R : MorphismProperty T)
    [R.IsStableUnderComposition] {X Y Z W : T} (h : X ⟶ Z) (f : X ⟶ Y) (g : Z ⟶ W) (k : Y ⟶ W)
    (rk : R k) (rh : R h) (sq : h ≫ g = f ≫ k)
    [R.IsStableUnderBaseChangeAlong h] [R.IsStableUnderBaseChangeAlong f]
    [R.IsStableUnderBaseChangeAlong g] [R.IsStableUnderBaseChangeAlong k]
    [R.HasPullbacksAlong h] [R.HasPullbacksAlong f] [R.HasPullbacksAlong g]
    [R.HasPullbacksAlong k] (A : R.Over ⊤ Y) :
    have : HasPullback (A.hom ≫ k) g :=
      HasPullbacksAlong.hasPullback (A.hom ≫ k) (R.comp_mem _ _ A.prop rk)
    ((R.pullbackMapTwoSquare h f g k rk rh sq).app A).left =
    pullback.map A.hom f (A.hom ≫ k) g (𝟙 _) (by cat_disch) k (by cat_disch) (by cat_disch) := by
  have : HasPullback (A.hom ≫ k) g :=
    HasPullbacksAlong.hasPullback (A.hom ≫ k) (R.comp_mem _ _ A.prop rk)
  dsimp [pullbackMapTwoSquare, mateEquiv, TwoSquare.natTrans]
  simp only [Over.mapPullbackAdj_counit_app_left, Over.pullback_map_left,
    Over.map_map_left, Over.mapPullbackAdj_unit_app_left, Comma.id_hom,
    CategoryTheory.Comma.id_left, Category.comp_id, Category.id_comp]
  erw [pullbackPullbackTwoSquare_app_left]
  have h1 :
      𝟙 ((Over.pullback R ⊤ f).obj ((Over.pullback R ⊤ k).obj ((Over.map ⊤ rk).obj A))).left ≫
        pullback.lift
            (pullback.map ((Over.pullback R ⊤ k).obj ((Over.map ⊤ rk).obj A)).hom f
              ((Over.map ⊤ rk).obj A).hom g (pullback.fst ((Over.map ⊤ rk).obj A).hom k) h k
              (by erw [pullback.condition]; rfl) sq.symm)
            (pullback.snd ((Over.pullback R ⊤ k).obj ((Over.map ⊤ rk).obj A)).hom f)
            (by cat_disch) ≫
        𝟙 ((Over.pullback R ⊤ h).obj ((Over.pullback R ⊤ g).obj ((Over.map ⊤ rk).obj A))).left ≫
        pullback.fst ((Over.pullback R ⊤ g).obj ((Over.map ⊤ rk).obj A)).hom h =
      pullback.map ((Over.pullback R ⊤ k).obj ((Over.map ⊤ rk).obj A)).hom f
        ((Over.map ⊤ rk).obj A).hom g (pullback.fst ((Over.map ⊤ rk).obj A).hom k) h k
        (by erw [pullback.condition]; rfl) sq.symm := by
    erw [Category.id_comp, Category.id_comp, pullback.lift_fst]
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ?_
    refine (congr (congrArg (· ≫ ·) rfl) (congr (congrArg (· ≫ ·) h1) rfl)).trans ?_
    simp only [← Category.assoc]
    erw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
    refine (Category.assoc (pullback.lift (pullback.fst A.hom f ≫
      pullback.lift (𝟙 A.left) A.hom (by simp)) (pullback.snd A.hom f)
      (by simp [pullback.condition])) _ _).symm.trans ?_
    erw [pullback.lift_fst]
    refine (Category.assoc (pullback.fst A.hom f) _ _).trans ?_
    have hu : (pullback.lift (𝟙 A.left) A.hom
        (by erw [Over.map_obj_hom]; simp) : A.left ⟶ pullback ((Over.map ⊤ rk).obj A).hom k) ≫
        pullback.fst ((Over.map ⊤ rk).obj A).hom k = 𝟙 A.left := by
      erw [pullback.lift_fst]
    exact congrArg (pullback.fst A.hom f ≫ ·) hu
  · refine (Category.assoc _ _ _).trans ?_
    refine (congr (congrArg (· ≫ ·) rfl) (congr (congrArg (· ≫ ·) h1) rfl)).trans ?_
    erw [pullback.lift_snd]
    simp only [← Category.assoc]
    erw [pullback.lift_snd, pullback.lift_snd]

set_option backward.isDefEq.respectTransparency false in
theorem isCartesian_pullbackMapTwoSquare {T : Type u} [Category.{v} T] (R : MorphismProperty T)
    [R.IsStableUnderComposition]
    {X Y Z W : T} (h : X ⟶ Z) (f : X ⟶ Y) (g : Z ⟶ W) (k : Y ⟶ W) (rk : R k) (rh : R h)
    [R.IsStableUnderBaseChangeAlong h] [R.IsStableUnderBaseChangeAlong f]
    [R.IsStableUnderBaseChangeAlong g] [R.IsStableUnderBaseChangeAlong k]
    [R.HasPullbacksAlong h] [R.HasPullbacksAlong f] [R.HasPullbacksAlong g]
    [R.HasPullbacksAlong k] (sq : h ≫ g = f ≫ k) :
    (pullbackMapTwoSquare R h f g k rk rh sq).IsCartesian := by
  intro A B t
  apply Functor.reflect_isPullback (Over.forget _ _ _ ⋙ CategoryTheory.Over.forget _)
  have (S : R.Over ⊤ Y) : HasPullback (S.hom ≫ k) g :=
    HasPullbacksAlong.hasPullback (S.hom ≫ k) (R.comp_mem _ _ S.prop rk)
  rw [CategoryTheory.IsPullback.flip_iff]
  dsimp [Over.forget, Comma.forget, CategoryTheory.Over.forget]
  erw [pullbackMapTwoSquare_app_left, pullbackMapTwoSquare_app_left]
  have hp1 : IsPullback (pullback.fst A.hom f)
      (pullback.lift (pullback.fst A.hom f ≫ t.left) (pullback.snd A.hom f)
        (by simp [pullback.condition])) t.left (pullback.fst B.hom f) := by
    apply CategoryTheory.IsPullback.of_bot _ (by simp) (IsPullback.of_hasPullback B.hom f)
    simpa using IsPullback.of_hasPullback A.hom f
  have hp2 : IsPullback (pullback.fst (A.hom ≫ k) g)
      (pullback.map (A.hom ≫ k) g (B.hom ≫ k) g t.left (𝟙 _) (𝟙 _)
        (by simp) (by simp))
      t.left (pullback.fst (B.hom ≫ k) g) := by
    apply CategoryTheory.IsPullback.of_bot _ (by simp) (IsPullback.of_hasPullback (B.hom ≫ k) g)
    simpa using IsPullback.of_hasPullback (A.hom ≫ k) g
  have hsq : pullback.map A.hom f (A.hom ≫ k) g (𝟙 _) (by cat_disch) k (by cat_disch)
        (by cat_disch) ≫
      pullback.map (A.hom ≫ k) g (B.hom ≫ k) g t.left (𝟙 _) (𝟙 _) (by simp) (by simp) =
      pullback.lift (pullback.fst A.hom f ≫ t.left) (pullback.snd A.hom f)
        (by simp [pullback.condition]) ≫
      pullback.map B.hom f (B.hom ≫ k) g (𝟙 _) (by cat_disch) k (by cat_disch)
        (by cat_disch) := by
    apply pullback.hom_ext <;> simp
  have hpOuter : IsPullback
      (pullback.map A.hom f (A.hom ≫ k) g (𝟙 _) (by cat_disch) k (by cat_disch) (by cat_disch) ≫
        pullback.fst (A.hom ≫ k) g)
      (pullback.lift (pullback.fst A.hom f ≫ t.left) (pullback.snd A.hom f)
        (by simp [pullback.condition]))
      t.left
      (pullback.map B.hom f (B.hom ≫ k) g (𝟙 _) (by cat_disch) k (by cat_disch) (by cat_disch) ≫
        pullback.fst (B.hom ≫ k) g) := by
    simpa using hp1
  convert CategoryTheory.IsPullback.of_right hpOuter hsq hp2
  · rfl
  · rfl
  · rfl
  · rfl
  · apply pullback.hom_ext <;> simp
  · apply pullback.hom_ext
    · simp only [Over.pullback_map_left, Over.map_map_left]
      erw [pullback.lift_fst, pullback.lift_fst]; rfl
    · simp only [Over.pullback_map_left, Over.map_map_left]
      erw [pullback.lift_snd, pullback.lift_snd]; simp; rfl

set_option backward.isDefEq.respectTransparency false in
/--
The Beck-Chevalley two-square `pullbackMapTwoSquare` is a natural isomorphism
```
           map k
 R.Over Y --------> R.Over W
    |                  |
    |                  |
pullback f     ≅    pullback g
    |                  |
    v                  V
 R.Over X  --------> R.Over Z
            map h
```
when the commutativity
condition is strengthened to a pullback condition.
```
   Y - k → W
   ∧        ∧
 f |  (pb)  | g
   |        |
   X - h → Z
```
-/
instance pullbackMapTwoSquare_isIso {T : Type u} [Category.{v} T] (R : MorphismProperty T)
    [R.HasPullbacks] [R.IsStableUnderBaseChange] [R.IsStableUnderComposition]
    {X Y Z W : T} (h : X ⟶ Z) (f : X ⟶ Y) (g : Z ⟶ W) (k : Y ⟶ W)
    (rk : R k) (rh : R h) (pb : IsPullback h f g k) :
    IsIso <| pullbackMapTwoSquare R h f g k rk rh pb.w := by
  apply (config := {allowSynthFailures := true}) NatIso.isIso_of_isIso_app
  intro A
  have : HasPullback (A.hom ≫ k) g :=
    HasPullbacksAlong.hasPullback (A.hom ≫ k) (R.comp_mem _ _ A.prop rk)
  apply (config := {allowSynthFailures := true}) Functor.ReflectsIsomorphisms.reflects
    (Over.forget _ _ _ ⋙ CategoryTheory.Over.forget _)
  dsimp [CategoryTheory.Over.forget]
  erw [pullbackMapTwoSquare_app_left]
  apply CategoryTheory.IsPullback.pullback.map_isIso_of_pullback_right_of_comm_cube
  · cat_disch
  · assumption

/-- Pushforward of an object along an exponentiable morphism satisfies `IsPushforward`. -/
@[simps]
def _root_.CategoryTheory.ExponentiableMorphism.isPushforward
    {T : Type u} [Category.{v} T] [HasPullbacks T]
    {X Y : T} (f : X ⟶ Y) [ExponentiableMorphism f] (h : Over X) :
    IsPushforward f h ((ExponentiableMorphism.pushforward f).obj h) where
  homEquiv := ((ExponentiableMorphism.adj f).homEquiv _ _).symm
  homEquiv_comp := by intros; simp [Adjunction.homEquiv_naturality_left_symm]

/-- Any object over `X` has a pushforward along an exponentiable morphism `f : X ⟶ Y`. -/
lemma _root_.CategoryTheory.ExponentiableMorphism.hasPushforward
    {T : Type u} [Category.{v} T] [HasPullbacks T]
    {X Y : T} (f : X ⟶ Y) [ExponentiableMorphism f] (h : Over X) :
    HasPushforward f h where
  has_representation := ⟨(ExponentiableMorphism.pushforward f).obj h,
    ⟨ExponentiableMorphism.isPushforward f h⟩⟩

attribute [local instance] ExponentiableMorphism.hasPushforward

instance {T : Type u} [Category.{v} T] (R : MorphismProperty T) {X Y : T} (f : X ⟶ Y)
    [HasPullbacksAlong f] [HasPushforwardsAlong f] : R.HasPushforwardsAlong f where
  hasPushforward := inferInstance

/-- Given an exponentiable morphism, global pushforward (defined using the
`ExponentiableMorphism` API) commutes with local pushforward
(defined using the `HasPushforward` API). -/
def pushforwardCompForget' {T : Type u} [Category.{v} T] [HasFiniteWidePullbacks T]
    {R : MorphismProperty T} {X Y : T} (f : X ⟶ Y) [ExponentiableMorphism f]
    [R.IsStableUnderPushforwardsAlong f] : R.pushforward f ⋙ Over.forget R ⊤ Y ≅
    Over.forget R ⊤ X ⋙ ExponentiableMorphism.pushforward f :=
  calc R.pushforward f ⋙ Over.forget R ⊤ Y
    _ ≅ R.pushforwardPartial f := pushforwardCompForget ..
    _ ≅ pushforwardPartial.lift R f ⋙ ObjectProperty.ι _ ⋙
        ExponentiableMorphism.pushforward f :=
      (Functor.isoWhiskerLeft _
        (Functor.isoPartialRightAdjoint _ _ (Functor.rightAdjoint.partialRightAdjoint _))).symm
    _ ≅ Over.forget R ⊤ X ⋙ ExponentiableMorphism.pushforward f := Iso.refl _

set_option backward.isDefEq.respectTransparency false in
/-- `Over.post yoneda` commutes with `CategoryTheory.Over.pullback`. -/
def pullbackPostYonedaIso {T : Type u} [Category.{v} T]
    {X Y : T} (f : X ⟶ Y) [HasPullbacksAlong f] :
    CategoryTheory.Over.pullback f ⋙ CategoryTheory.Over.post yoneda ≅
    CategoryTheory.Over.post yoneda ⋙ CategoryTheory.Over.pullback ym(f) :=
  NatIso.ofComponents
    (fun A => CategoryTheory.Over.isoMk (PreservesPullback.iso yoneda A.hom f) (by
      dsimp [CategoryTheory.Over.post, CategoryTheory.Over.pullback]
      simp))
    (fun {A B} g => by
      apply (CategoryTheory.Over.forget _).map_injective
      apply pullback.hom_ext
      · simp [CategoryTheory.Over.post]
      · simp [CategoryTheory.Over.post])

set_option backward.isDefEq.respectTransparency false in
/-- `Over.yoneda` commutes with `MorphismProperty.Over.pullback`. -/
def pullbackYonedaIso {T : Type u} [Category.{max u v} T]
    (R : MorphismProperty T) [R.HasPullbacks] [R.IsStableUnderBaseChange]
    {X Y : T} (f : X ⟶ Y) : Over.pullback R ⊤ f ⋙ Over.yoneda R X ≅
    Over.yoneda R Y ⋙ CategoryTheory.Over.pullback ym(f) :=
  NatIso.ofComponents
    (fun A => CategoryTheory.Over.isoMk (PreservesPullback.iso yoneda A.hom f) (by
      dsimp [CategoryTheory.Over.post, Over.yoneda, Over.forget, Comma.forget, Over.pullback]
      simp))
    (fun {A B} g => by
      apply (CategoryTheory.Over.forget _).map_injective
      dsimp [CategoryTheory.Over.post, Over.yoneda, Over.forget, Comma.forget, Over.pullback]
      apply pullback.hom_ext
      · simp
      · simp)

/-- The inclusions of `Over.yoneda` commute with pushforward. -/
def pushforwardYonedaIso {T : Type u} [Category.{u} T]
    (R : MorphismProperty T) [R.HasPullbacks] [R.IsStableUnderBaseChange]
    {X Y : T} (f : X ⟶ Y) [HasPullbacksAlong f]
    [R.HasPushforwardsAlong f] [R.IsStableUnderPushforwardsAlong f] :
    R.pushforward f ⋙ Over.yoneda R Y ≅
    Over.yoneda R X ⋙ ExponentiableMorphism.pushforward ym(f) :=
  Over.yonedaNatIsoMk <|
  let postFF {X} := (Functor.FullyFaithful.ofFullyFaithful (Over.post (X := X) yoneda)).homIso
  calc (R.pushforward f ⋙ Over.yoneda R Y) ⋙ yoneda ⋙
      (Functor.whiskeringLeft _ _ _).obj (Over.post yoneda).op
    _ ≅ R.pushforward f ⋙ Over.forget _ _ _ ⋙ Over.post yoneda ⋙ yoneda ⋙
        (Functor.whiskeringLeft _ _ _).obj (Over.post yoneda).op :=
      Functor.associator .. ≪≫ Functor.isoWhiskerLeft _ (Functor.associator ..)
    _ ≅ R.pushforward f ⋙ Over.forget _ _ _ ⋙ yoneda :=
      (Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ postFF)).symm
    _ ≅ Over.forget _ _ _ ⋙ yoneda ⋙
        (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Over.pullback f).op :=
      pushforward.homIso.symm
    _ ≅ Over.forget _ _ _ ⋙ (Over.post yoneda ⋙ yoneda ⋙
        (Functor.whiskeringLeft _ _ _).obj ((Over.post yoneda).op)) ⋙
        (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Over.pullback f).op :=
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight postFF _)
    _ ≅ Over.forget _ _ _ ⋙ Over.post yoneda ⋙ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj
        (CategoryTheory.Over.pullback f ⋙ Over.post yoneda).op :=
      Functor.isoWhiskerLeft _ (Functor.associator .. ≪≫ Functor.isoWhiskerLeft _
        (Functor.isoWhiskerLeft _ ((Functor.whiskeringLeftObjCompIso ..).symm ≪≫
        Functor.mapIso _ (Functor.opComp ..).symm)))
    _ ≅ Over.yoneda R X ⋙ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj
        (CategoryTheory.Over.pullback f ⋙ Over.post yoneda).op :=
      (Functor.associator ..).symm
    _ ≅ Over.yoneda R X ⋙ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj
        (Over.post yoneda ⋙ CategoryTheory.Over.pullback ym(f)).op :=
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (Functor.mapIso _
        (NatIso.op (pullbackPostYonedaIso ..).symm)))
    _ ≅ Over.yoneda R X ⋙ yoneda ⋙
        (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Over.pullback ym(f)).op ⋙
        (Functor.whiskeringLeft _ _ _).obj (Over.post yoneda).op :=
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
        (Functor.mapIso _ (Functor.opComp ..) ≪≫ Functor.whiskeringLeftObjCompIso ..))
    _ ≅ Over.yoneda R X ⋙ ExponentiableMorphism.pushforward ym(f) ⋙ yoneda ⋙
        (Functor.whiskeringLeft _ _ _).obj (Over.post yoneda).op :=
      Functor.isoWhiskerLeft _ ((Functor.associator ..).symm ≪≫ (Functor.isoWhiskerRight
        (ExponentiableMorphism.adj ym(f)).homIso _) ≪≫ Functor.associator ..)
    _ ≅ (Over.yoneda R X ⋙ ExponentiableMorphism.pushforward ym(f)) ⋙ yoneda ⋙
        (Functor.whiskeringLeft _ _ _).obj (Over.post yoneda).op :=
      (Functor.associator ..).symm

/-- Given a pullback square `pb : IsPullback h f g k` where pullbacks along `f` and `g` exist,
pullback along `g` of `Over.map k` is naturally isomorphic to `Over.map h` of pullback
along `f`. -/
def pullbackMapIso {T : Type u} [Category.{v} T]
    {X Y Z W : T} (h : X ⟶ Z) (f : X ⟶ Y) (g : Z ⟶ W) (k : Y ⟶ W)
    [HasPullbacksAlong f] [HasPullbacksAlong g] (pb : IsPullback h f g k) :
    CategoryTheory.Over.map k ⋙ CategoryTheory.Over.pullback g ≅
    CategoryTheory.Over.pullback f ⋙ CategoryTheory.Over.map h :=
  NatIso.ofComponents
    (fun A =>
      let pb1 : IsPullback (pullback.fst (A.hom ≫ k) g) (pullback.snd (A.hom ≫ k) g)
          (A.hom ≫ k) g := IsPullback.of_hasPullback (A.hom ≫ k) g
      let pb2 : IsPullback (pullback.fst A.hom f) (pullback.snd A.hom f ≫ h)
          (A.hom ≫ k) g := (IsPullback.of_hasPullback A.hom f).paste_vert pb.flip
      CategoryTheory.Over.isoMk (pb1.isoIsPullback _ _ pb2)
        (by simp [pb1.isoIsPullback_hom_snd _ _ pb2]))
    (fun {A B} u => by
      ext
      dsimp
      apply ((IsPullback.of_hasPullback B.hom f).paste_vert pb.flip).hom_ext
      · simp only [CategoryTheory.Over.pullback_map_left, CategoryTheory.Over.map_map_left,
          CategoryTheory.Over.isoMk_hom_left, CategoryTheory.Over.map_obj_hom, Category.assoc,
          IsPullback.isoIsPullback_hom_fst, pullback.lift_fst,
          IsPullback.isoIsPullback_hom_fst_assoc]
      · simp only [CategoryTheory.Over.pullback_map_left, CategoryTheory.Over.map_map_left,
          CategoryTheory.Over.isoMk_hom_left, CategoryTheory.Over.map_obj_hom, Category.assoc,
          IsPullback.isoIsPullback_hom_snd, pullback.lift_snd, pullback.lift_snd_assoc])

/-- Helper equivalence witnessing `pushforwardPullbackTwoSquare` on hom-sets. -/
def pushforwardPullbackEquiv {T : Type u} [Category.{v} T] {R : MorphismProperty T}
    [R.HasPullbacks] [R.IsStableUnderBaseChange]
    {X Y Z W : T} (h : X ⟶ Z) (f : X ⟶ Y) (g : Z ⟶ W) (k : Y ⟶ W)
    [HasPullbacksAlong f] [HasPullbacksAlong g]
    [R.HasPushforwardsAlong f] [R.IsStableUnderPushforwardsAlong f]
    [R.HasPushforwardsAlong g] [R.IsStableUnderPushforwardsAlong g]
    (pb : IsPullback h f g k) (A : R.Over ⊤ Z) (S : R.Over ⊤ Y) :
    (S ⟶ (R.pushforward g ⋙ Over.pullback R ⊤ k).obj A) ≃
    (S ⟶ (Over.pullback R ⊤ h ⋙ R.pushforward f).obj A) :=
  calc (S ⟶ (R.pushforward g ⋙ Over.pullback R ⊤ k).obj A)
    _ ≃ ((Over.forget R ⊤ Y).obj S ⟶
        (Over.forget R ⊤ Y).obj ((Over.pullback R ⊤ k).obj ((R.pushforward g).obj A))) :=
      (Functor.FullyFaithful.ofFullyFaithful (Over.forget R ⊤ Y)).homEquiv
    _ ≃ ((CategoryTheory.Over.map k).obj ((Over.forget R ⊤ Y).obj S) ⟶
        (Over.forget R ⊤ W).obj ((R.pushforward g).obj A)) :=
      pullback.homEquiv k
    _ ≃ ((CategoryTheory.Over.pullback g).obj
          ((CategoryTheory.Over.map k).obj ((Over.forget R ⊤ Y).obj S)) ⟶
        (Over.forget R ⊤ Z).obj A) :=
      pushforward.homEquiv
    _ ≃ ((CategoryTheory.Over.map h).obj
          ((CategoryTheory.Over.pullback f).obj ((Over.forget R ⊤ Y).obj S)) ⟶
        (Over.forget R ⊤ Z).obj A) :=
      Iso.homCongr ((pullbackMapIso h f g k pb).app _) (Iso.refl _)
    _ ≃ ((CategoryTheory.Over.pullback f).obj ((Over.forget R ⊤ Y).obj S) ⟶
        (Over.forget R ⊤ X).obj ((Over.pullback R ⊤ h).obj A)) :=
      (pullback.homEquiv h).symm
    _ ≃ ((Over.forget R ⊤ Y).obj S ⟶
        (Over.forget R ⊤ Y).obj ((R.pushforward f).obj ((Over.pullback R ⊤ h).obj A))) :=
      pushforward.homEquiv.symm
    _ ≃ (S ⟶ (Over.pullback R ⊤ h ⋙ R.pushforward f).obj A) :=
      (Functor.FullyFaithful.ofFullyFaithful (Over.forget R ⊤ Y)).homEquiv.symm

/-- Fixing a commutative square,
```
   Z - g → W
   ∧        ∧
 h |        | k
   |        |
   X - f → Y
```
`pushforwardPullbackTwoSquare` is the Beck-Chevalley natural transformation for pushforwards between
the `MorphismProperty.Over` categories,
of type `pushforward g ⋙ pullback k ⟶ pullback h ⋙ pushforward f`.
```
      R.Over ⊤ Z - pushforward g → R.Over ⊤ W
           |                           |
pullback h |           ↙              | pullback k
           V                           V
      R.Over ⊤ X - pushforward f → R.Over ⊤ Y
```
It is the mate of the square of pullback functors
`pullback k ⋙ pullback g ⟶ pullback f ⋙ pullback h`.
-/
def pushforwardPullbackTwoSquare {T : Type u} [Category.{v} T] {R : MorphismProperty T}
    [R.HasPullbacks] [R.IsStableUnderBaseChange] {X Y Z W : T}
    (h : X ⟶ Z) (f : X ⟶ Y) (g : Z ⟶ W) (k : Y ⟶ W) (sq : h ≫ g = f ≫ k)
    [HasPullbacksAlong f] [HasPullbacksAlong g]
    [R.HasPushforwardsAlong f] [R.IsStableUnderPushforwardsAlong f]
    [R.HasPushforwardsAlong g] [R.IsStableUnderPushforwardsAlong g] :
    TwoSquare (pushforward R g) (Over.pullback R ⊤ h) (Over.pullback R ⊤ k)
      (pushforward R f) :=
  mateEquiv (pullbackPushforwardAdjunction R g) (pullbackPushforwardAdjunction R f)
    (pullbackPullbackTwoSquare _ _ _ _ sq)

set_option backward.isDefEq.respectTransparency false in
lemma pushforwardPullbackEquiv_eq_comp {T : Type u} [Category.{v} T] {R : MorphismProperty T}
    [R.HasPullbacks] [R.IsStableUnderBaseChange]
    {X Y Z W : T} (h : X ⟶ Z) (f : X ⟶ Y) (g : Z ⟶ W) (k : Y ⟶ W)
    [HasPullbacksAlong f] [HasPullbacksAlong g]
    [R.HasPushforwardsAlong f] [R.IsStableUnderPushforwardsAlong f]
    [R.HasPushforwardsAlong g] [R.IsStableUnderPushforwardsAlong g]
    (pb : IsPullback h f g k) (A : R.Over ⊤ Z) (S : R.Over ⊤ Y)
    (α : S ⟶ (R.pushforward g ⋙ Over.pullback R ⊤ k).obj A) :
    pushforwardPullbackEquiv h f g k pb A S α =
      α ≫ (pushforwardPullbackTwoSquare (R := R) h f g k pb.w).app A := by
  let adj₁ := pullbackPushforwardAdjunction R g
  let adj₂ := pullbackPushforwardAdjunction R f
  apply (adj₂.homEquiv S ((Over.pullback R ⊤ h).obj A)).symm.injective
  apply (Over.forget R ⊤ X).map_injective
  have hrhs :
      (adj₂.homEquiv S ((Over.pullback R ⊤ h).obj A)).symm
        (α ≫ (pushforwardPullbackTwoSquare (R := R) h f g k pb.w).app A) =
      (Over.pullback R ⊤ f).map α ≫
        (pullbackPullbackTwoSquare h f g k pb.w).app ((R.pushforward g).obj A) ≫
        (Over.pullback R ⊤ h).map (adj₁.counit.app A) := by
    rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    congr 1
    exact CategoryTheory.mateEquiv_counit adj₁ adj₂ (pullbackPullbackTwoSquare h f g k pb.w) A
  rw [hrhs]
  have hlhs :
      (Over.forget R ⊤ X).map
        ((adj₂.homEquiv S ((Over.pullback R ⊤ h).obj A)).symm
          (pushforwardPullbackEquiv h f g k pb A S α)) =
      (pullback.homEquiv h).symm
        (((pullbackMapIso h f g k pb).app ((Over.forget R ⊤ Y).obj S)).inv ≫
          pushforward.homEquiv (pullback.homEquiv k ((Over.forget R ⊤ Y).map α))) := by
    simp only [adj₂, pullbackPushforwardAdjunction_symm_apply]
    dsimp [pushforwardPullbackEquiv, Trans.trans, Iso.homCongr]
    simp only [Functor.FullyFaithful.homEquiv_symm_apply, Functor.FullyFaithful.map_preimage,
      Functor.FullyFaithful.homEquiv_apply, Category.comp_id, Equiv.apply_symm_apply]
  rw [hlhs]
  apply (pullback.homEquiv h).injective
  rw [Equiv.apply_symm_apply]
  simp only [Functor.map_comp, pullback.homEquiv_comp]
  conv_rhs =>
    rhs
    rhs
    rw [← Category.id_comp ((Over.forget R ⊤ X).map ((Over.pullback R ⊤ h).map _)),
      pullback.homEquiv_map_comp]
  conv_lhs =>
    rhs
    rw [← Category.comp_id (pullback.homEquiv k ((Over.forget R ⊤ Y).map α)),
      pushforward.homEquiv_comp, ← pullbackPushforwardAdjunction_counit_app]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  ext1
  dsimp [pullbackMapIso, MorphismProperty.pullback.homEquiv, Over.forget, Comma.forget]
  simp only [CategoryTheory.Over.pullback_map_left,
    Over.pullback_map_left, pullbackPullbackTwoSquare_app_left,
    CategoryTheory.Over.homMk_left, CategoryTheory.Over.map_obj_hom, Category.id_comp]
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst]
    erw [(IsPullback.of_hasPullback (S.hom ≫ k) g).isoIsPullback_inv_fst_assoc _ _
        ((IsPullback.of_hasPullback S.hom f).paste_vert pb.flip),
      pullback.lift_fst_assoc]
    simp only [Category.assoc]
  · simp only [Category.assoc, pullback.lift_snd]
    erw [(IsPullback.of_hasPullback (S.hom ≫ k) g).isoIsPullback_inv_snd _ _
        ((IsPullback.of_hasPullback S.hom f).paste_vert pb.flip),
      pullback.lift_fst_assoc, pullback.lift_snd]
    simp

/-- Fixing a pullback square,
```
   Z - g → W
   ∧        ∧
 h |  (pb)  | k
   |        |
   X - f → Y
```
`pushforwardPullbackTwoSquare` is a natural isomorphism when the square is a pullback. -/
instance pushforwardPullbackTwoSquare_isIso {T : Type u} [Category.{v} T] (R : MorphismProperty T)
    [R.HasPullbacks] [R.IsStableUnderBaseChange]
    {X Y Z W : T} (h : X ⟶ Z) (f : X ⟶ Y) (g : Z ⟶ W) (k : Y ⟶ W)
    [HasPullbacksAlong f] [HasPullbacksAlong g]
    [R.HasPushforwardsAlong f] [R.IsStableUnderPushforwardsAlong f]
    [R.HasPushforwardsAlong g] [R.IsStableUnderPushforwardsAlong g]
    (pb : IsPullback h f g k) :
    IsIso (pushforwardPullbackTwoSquare (R := R) h f g k pb.w) := by
  apply (config := {allowSynthFailures := true}) NatIso.isIso_of_isIso_app
  intro A
  apply (config := {allowSynthFailures := true}) Functor.ReflectsIsomorphisms.reflects yoneda
  rw [NatTrans.isIso_iff_isIso_app]
  intro S
  rw [isIso_iff_bijective]
  have heq : (yoneda.map ((pushforwardPullbackTwoSquare (R := R) h f g k pb.w).app A)).app S =
      (pushforwardPullbackEquiv h f g k pb A S.unop).toFun := by
    funext α
    exact (pushforwardPullbackEquiv_eq_comp h f g k pb A S.unop α).symm
  rw [heq]
  exact (pushforwardPullbackEquiv h f g k pb A S.unop).bijective

/-- Fixing a pullback square,
```
   Z - g → W
   ∧        ∧
 h |  (pb)  | k
   |        |
   X - f → Y
```
`pushforwardPullbackIso` is the Beck-Chevalley natural isomorphism for pushforwards between
the `MorphismProperty.Over` categories,
of type `pushforward g ⋙ pullback k ≅ pullback h ⋙ pushforward f`.
```
      R.Over ⊤ Z - pushforward g → R.Over ⊤ W
           |                           |
pullback h |           ↙≅             | pullback k
           V                           V
      R.Over ⊤ X - pushforward f → R.Over ⊤ Y
```
-/
def pushforwardPullbackIso {T : Type u} [Category.{v} T] {R : MorphismProperty T}
    [R.HasPullbacks] [R.IsStableUnderBaseChange]
    {X Y Z W : T} (h : X ⟶ Z) (f : X ⟶ Y) (g : Z ⟶ W) (k : Y ⟶ W)
    [HasPullbacksAlong f] [HasPullbacksAlong g]
    [R.HasPushforwardsAlong f] [R.IsStableUnderPushforwardsAlong f]
    [R.HasPushforwardsAlong g] [R.IsStableUnderPushforwardsAlong g]
    (pb : IsPullback h f g k) :
    R.pushforward g ⋙ Over.pullback R ⊤ k ≅ Over.pullback R ⊤ h ⋙ R.pushforward f :=
  @asIso _ _ _ _ (pushforwardPullbackTwoSquare (R := R) h f g k pb.w)
    (pushforwardPullbackTwoSquare_isIso R h f g k pb)

@[simp]
theorem pushforwardPullbackIso_hom {T : Type u} [Category.{v} T] {R : MorphismProperty T}
    [R.HasPullbacks] [R.IsStableUnderBaseChange]
    {X Y Z W : T} (h : X ⟶ Z) (f : X ⟶ Y) (g : Z ⟶ W) (k : Y ⟶ W)
    [HasPullbacksAlong f] [HasPullbacksAlong g]
    [R.HasPushforwardsAlong f] [R.IsStableUnderPushforwardsAlong f]
    [R.HasPushforwardsAlong g] [R.IsStableUnderPushforwardsAlong g]
    (pb : IsPullback h f g k) :
    (pushforwardPullbackIso (R := R) h f g k pb).hom =
      pushforwardPullbackTwoSquare (R := R) h f g k pb.w :=
  rfl

theorem pushforwardPullbackTwoSquare_eq_pushforwardPullbackIso {T : Type u} [Category.{v} T]
    {R : MorphismProperty T} [R.HasPullbacks] [R.IsStableUnderBaseChange]
    {X Y Z W : T} (h : X ⟶ Z) (f : X ⟶ Y) (g : Z ⟶ W) (k : Y ⟶ W)
    [HasPullbacksAlong f] [HasPullbacksAlong g]
    [R.HasPushforwardsAlong f] [R.IsStableUnderPushforwardsAlong f]
    [R.HasPushforwardsAlong g] [R.IsStableUnderPushforwardsAlong g]
    (pb : IsPullback h f g k) :
    pushforwardPullbackTwoSquare (R := R) h f g k pb.w =
      (pushforwardPullbackIso (R := R) h f g k pb).hom :=
  rfl

lemma pushforwardPullbackIso_inv_counit {T : Type u} [Category.{v} T] {R : MorphismProperty T}
    [R.HasPullbacks] [R.IsStableUnderBaseChange]
    {X Y Z W : T} (h : X ⟶ Z) (f : X ⟶ Y) (g : Z ⟶ W) (k : Y ⟶ W)
    [HasPullbacksAlong f] [HasPullbacksAlong g]
    [R.HasPushforwardsAlong f] [R.IsStableUnderPushforwardsAlong f]
    [R.HasPushforwardsAlong g] [R.IsStableUnderPushforwardsAlong g]
    (pb : IsPullback h f g k) (A : R.Over ⊤ Z) :
    (pullbackPushforwardAdjunction R f).counit.app ((Over.pullback R ⊤ h).obj A) =
    (Over.pullback R ⊤ f).map ((pushforwardPullbackIso (R := R) h f g k pb).inv.app A) ≫
      (pullbackPullbackTwoSquare h f g k pb.w).app ((R.pushforward g).obj A) ≫
      (Over.pullback R ⊤ h).map ((pullbackPushforwardAdjunction R g).counit.app A) := by
  have hm := CategoryTheory.mateEquiv_counit (pullbackPushforwardAdjunction R g)
    (pullbackPushforwardAdjunction R f) (pullbackPullbackTwoSquare h f g k pb.w) A
  change (Over.pullback R ⊤ f).map ((pushforwardPullbackIso (R := R) h f g k pb).hom.app A) ≫
      (pullbackPushforwardAdjunction R f).counit.app ((Over.pullback R ⊤ h).obj A) = _ at hm
  rw [← hm, ← Functor.map_comp_assoc]
  have hinv : (pushforwardPullbackIso (R := R) h f g k pb).inv.app A ≫
      (pushforwardPullbackIso (R := R) h f g k pb).hom.app A = 𝟙 _ :=
    (pushforwardPullbackIso (R := R) h f g k pb).inv_hom_id_app A
  rw [hinv, Functor.map_id, Category.id_comp]

/-- Pushforward along an identity morphism is naturally isomorphic to the identity functor. -/
def pushforwardIdIso {T : Type u} [Category.{v} T] (R : MorphismProperty T)
    [R.IsStableUnderBaseChange] [R.RespectsIso] (X : T)
    [HasPullbacksAlong (𝟙 X)] [R.HasPushforwardsAlong (𝟙 X)]
    [R.IsStableUnderPushforwardsAlong (𝟙 X)] :
    R.pushforward (𝟙 X) ≅ 𝟭 (R.Over ⊤ X) :=
  (conjugateIsoEquiv Adjunction.id (pullbackPushforwardAdjunction R (𝟙 X))
    (Over.pullbackId R ⊤ X)).symm

end MorphismProperty

end CategoryTheory
