{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedModelClassifierCodes where

-- Code laws and the initial classifier of the dependent S telescope.
open import PTSPrelude
open import BoundedReduction
open import NativeTyping using (Term; beta-sym; beta-trans)
open import NativeInversion using (beta-path)
open import NativeAlgebra using (replace-renaming; fin-cases)
open import NormalizedFamilies
import NormalizedSubstitution as NS
import NormalizedComprehension as NC
import NormalizedInference as I
import NormalizedNaturalModel as M
import NormalizedModelComprehension as C
import NormalizedModelCoherence as A
import NormalizedModelLogical as L
import NormalizedModelApplication as App
import NormalizedModelLiftLaw as LL
import NormalizedModelAtomTypes as AT
import NormalizedModelProduct as P
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as PT

open AT using (wk; varEl; varEl-code; weaken-code)

abstract
  q-type-code : (Γ : M.Con) {r : Nat} (D : M.Ty Γ r)
    → term (snd (M.tyOf {M.ext Γ D} (C.q {Γ} D))) ≡ shift (term D)
  q-type-code Γ D = cong (λ T → term (snd T))
    (C.sndType {M.ext Γ D} {Γ} {A = D} (M.id {Γ = M.ext Γ D}))
    ∙ weaken-code {Γ} D D

  weaken-type-code : (Γ : M.Con) {r : Nat} (D : M.Ty Γ r) (t : M.Tm Γ)
    → term (snd (M.tyOf {M.ext Γ D} (M.subTm {M.ext Γ D} {Γ} t (wk {Γ} D))))
      ≡ shift (term (snd (M.tyOf {Γ} t)))
  weaken-type-code Γ D t = cong (λ T → term (snd T))
    (M.type-sub {M.ext Γ D} {Γ} t (wk {Γ} D))
    ∙ weaken-code {Γ} (snd (M.tyOf {Γ} t)) D

qGuard : {Γ : M.Con} {r : Nat} (D : M.Ty Γ r)
  → M.tyOf {M.ext Γ D} (C.q {Γ} D)
    ≡ (r , M.subTy {M.ext Γ D} {M.ext Γ D}
      (M.subTy {M.ext Γ D} {Γ} D (wk {Γ} D)) (M.id {Γ = M.ext Γ D}))
qGuard {Γ} {r} D = C.sndType {M.ext Γ D} {Γ} {A = D} (M.id {Γ = M.ext Γ D})
  ∙ cong (λ T → r , T)
    (sym (M.ty-id {M.ext Γ D} (M.subTy {M.ext Γ D} {Γ} D (wk {Γ} D))))

abstract
  ty-rename-code : (Γ Δ : M.Con) {r : Nat} (σ : M.Sub Γ Δ)
    (ρ : Fin (M.length Δ) → Fin (M.length Γ))
    → NS.sub-images σ ≡ (λ i → var (ρ i)) → (T : M.Ty Δ r)
    → term (M.subTy {Γ} {Δ} T σ) ≡ rename ρ (term T)
  ty-rename-code Γ Δ σ ρ e T = normal-equal
    {t = term (M.subTy {Γ} {Δ} T σ)} {u = rename ρ (term T)}
    (normal (M.subTy {Γ} {Δ} T σ)) (NC.normal-renaming ρ (term T) (normal T))
    (PT.map (λ p → beta-trans (beta-sym p)
      (beta-path (cong (λ τ → replace τ (term T)) e ∙ replace-renaming ρ (term T))))
      (pullTy-sound (M.wellformed Γ) σ T))

  lift-wk-code : (Γ : M.Con) {a b r : Nat} (D : M.Ty Γ r) (T : M.Ty Γ a)
    (B : M.Ty (M.ext Γ T) b)
    → term (M.subTy {M.ext (M.ext Γ D) (M.subTy {M.ext Γ D} {Γ} T (wk {Γ} D))}
        {M.ext Γ T} B (C.lift {M.ext Γ D} {Γ} (wk {Γ} D) T))
      ≡ rename (liftRenaming fsuc) (term B)
  lift-wk-code Γ D T B = ty-rename-code
    (M.ext (M.ext Γ D) (M.subTy {M.ext Γ D} {Γ} T (wk {Γ} D))) (M.ext Γ T)
    (C.lift {M.ext Γ D} {Γ} (wk {Γ} D) T) (liftRenaming fsuc)
    (C.lift-images {M.ext Γ D} {Γ} (wk {Γ} D) T ∙ funExt
      (λ i → fin-cases
        (λ i → liftSubstitution (NS.sub-images (wk {Γ} D)) i
          ≡ var (liftRenaming fsuc i)) i refl (λ j → refl))) B

  -- The literal pair expression needs no chosen structural guard: every
  -- valid guard has the same images and hence the same normalized action.
  lift-pair-wk-code : (Γ : M.Con) {a b r : Nat} (D : M.Ty Γ r) (T : M.Ty Γ a)
    (B : M.Ty (M.ext Γ T) b) (p : LL.Lift.Guard {M.ext Γ D} {Γ} (wk {Γ} D) T)
    → term (M.subTy {M.ext (M.ext Γ D) (M.subTy {M.ext Γ D} {Γ} T (wk {Γ} D))}
        {M.ext Γ T} B (LL.Lift.derived {M.ext Γ D} {Γ} (wk {Γ} D) T p))
      ≡ rename (liftRenaming fsuc) (term B)
  lift-pair-wk-code Γ D T B p = cong
    (λ σ → term (M.subTy
      {M.ext (M.ext Γ D) (M.subTy {M.ext Γ D} {Γ} T (wk {Γ} D))} {M.ext Γ T} B σ))
    (sym (LL.Lift.lift-as-pair {M.ext Γ D} {Γ} (wk {Γ} D) T p))
    ∙ lift-wk-code Γ D T B

  app-code : (Γ : M.Con) {a b : Nat} (D : M.Ty Γ a) (E : M.Ty (M.ext Γ D) b)
    (f x : M.Tm Γ)
    (pf : M.tyOf {Γ} f ≡ (max (suc a) b , M.Pi {Γ} D E))
    (px : M.tyOf {Γ} x ≡ (a , M.subTy {Γ} {Γ} D (M.id {Γ = Γ})))
    (F X : Term (M.length Γ)) → I.body f ≡ F → I.body x ≡ X
    → Normal (app F X)
    → I.body (App.app-guarded {Γ} D E f x pf px) ≡ app F X
  app-code Γ D E f x pf px F X ef ex nt = normal-equal
    {t = I.body (App.app-guarded {Γ} D E f x pf px)} {u = app F X}
    (I.body-normal (App.app-guarded {Γ} D E f x pf px)) nt
    (PT.map (λ p → beta-trans (beta-sym p) (beta-path (cong₂ app ef ex)))
      (A.runAp-sound {Γ} (A.from-primitive-guards {Γ} D E f x pf px)))

appUType : {Γ : M.Con} {a : Nat} (D : M.Ty Γ a) (r : Nat) (f x : M.Tm Γ)
  (pf : M.tyOf {Γ} f ≡ (suc a , M.Pi {Γ} D (M.universe {M.ext Γ D} r)))
  (px : M.tyOf {Γ} x ≡ (a , M.subTy {Γ} {Γ} D (M.id {Γ = Γ})))
  → M.tyOf {Γ} (App.app-guarded {Γ} D (M.universe {M.ext Γ D} r) f x pf px)
    ≡ (zero , M.universe {Γ} r)
appUType {Γ} D r f x pf px = App.app-guarded-type {Γ} D
  (M.universe {M.ext Γ D} r) f x pf px ∙ cong (λ T → zero , T)
  (L.U-sub {Γ} {M.ext Γ D} (C.pair {Γ} {Γ} {A = D} (M.id {Γ = Γ}) x px) r)

return-q : {Γ : M.Con} {r : Nat} (D : M.Ty Γ r)
  → M.Sub (M.ext Γ D) (M.ext (M.ext Γ D) (M.subTy {M.ext Γ D} {Γ} D (wk {Γ} D)))
return-q {Γ} D = C.pair {M.ext Γ D} {M.ext Γ D}
  {A = M.subTy {M.ext Γ D} {Γ} D (wk {Γ} D)} (M.id {Γ = M.ext Γ D})
  (C.q {Γ} D) (qGuard {Γ} D)

collapse : {n : Nat} → Fin (suc (suc n)) → Fin (suc n)
collapse i = caseFin i fzero (λ j → j)

abstract
  return-q-code : (Γ : M.Con) {a b : Nat} (D : M.Ty Γ a)
    (B : M.Ty (M.ext (M.ext Γ D) (M.subTy {M.ext Γ D} {Γ} D (wk {Γ} D))) b)
    → term (M.subTy {M.ext Γ D}
        {M.ext (M.ext Γ D) (M.subTy {M.ext Γ D} {Γ} D (wk {Γ} D))} B (return-q {Γ} D))
      ≡ rename collapse (term B)
  return-q-code Γ D B = ty-rename-code (M.ext Γ D)
    (M.ext (M.ext Γ D) (M.subTy {M.ext Γ D} {Γ} D (wk {Γ} D)))
    (return-q {Γ} D) collapse
    (funExt (λ i → fin-cases
      (λ i → NS.sub-images (return-q {Γ} D) i ≡ var (collapse i))
      i refl (λ j → refl))) B

private
  variable n : Nat
  v0 : Term (suc n)
  v0 = var fzero
  v1 : Term (suc (suc n))
  v1 = var (fsuc fzero)
  v2 : Term (suc (suc (suc n)))
  v2 = var (fsuc (fsuc fzero))

-- Initial declarations of Combinatory.Template, in every ambient context.
-- The complete seven-guard classifier comparison is a separate obligation.
module Template (Γ : M.Con) (a b c : Nat) where
  ΓA : M.Con
  ΓA = M.ext Γ (M.universe {Γ} a)
  A₀ : M.Ty ΓA a
  A₀ = varEl {Γ} a
  BCode : M.Ty ΓA (suc a)
  BCode = M.Pi {ΓA} A₀ (M.universe {M.ext ΓA A₀} b)
  ΓAB : M.Con
  ΓAB = M.ext ΓA BCode
  A₁ : M.Ty ΓAB a
  A₁ = M.subTy {ΓAB} {ΓA} A₀ (wk {ΓA} BCode)
  ΓABx : M.Con
  ΓABx = M.ext ΓAB A₁
  A₂ : M.Ty ΓABx a
  A₂ = M.subTy {ΓABx} {ΓAB} A₁ (wk {ΓAB} A₁)
  Bvar : M.Tm ΓAB
  Bvar = C.q {ΓA} BCode
  Bweak : M.Tm ΓABx
  Bweak = M.subTm {ΓABx} {ΓAB} Bvar (wk {ΓAB} A₁)
  BGuard : Set
  BGuard = M.tyOf {ΓABx} Bweak
    ≡ (suc a , M.Pi {ΓABx} A₂ (M.universe {M.ext ΓABx A₂} b))

  A₁-code : term A₁ ≡ v1
  A₁-code = weaken-code {ΓA} A₀ BCode ∙ cong shift (varEl-code {Γ} a)
  A₂-code : term A₂ ≡ v2
  A₂-code = weaken-code {ΓAB} A₁ A₁ ∙ cong shift A₁-code
  Bweak-code : I.body Bweak ≡ v1
  Bweak-code = P.weaken-code {ΓAB} A₁ Bvar

  first-guard : BGuard
  first-guard = A.ranked-code-injective {ΓABx} (M.tyOf {ΓABx} Bweak)
    (suc a , M.Pi {ΓABx} A₂ (M.universe {M.ext ΓABx A₂} b))
    (weaken-type-code ΓAB A₁ Bvar ∙ cong shift (q-type-code ΓA BCode)
      ∙ sym (cong (λ T → pi T (U b)) A₂-code))
