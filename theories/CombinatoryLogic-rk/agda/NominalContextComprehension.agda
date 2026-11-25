{-# OPTIONS --cubical --safe --guardedness #-}
module NominalContextComprehension where

open import PTSPrelude
open import Agda.Primitive using (lzero)
open import Cubical.Foundations.Prelude using (isProp; substRefl)
open import Cubical.Foundations.HLevels using (hProp; isPropΣ)
open import Cubical.Data.Sigma using (_×_)
import NominalModel as Interface
import NominalFixedContextExtension as Fixed

-- Ordinary comprehension in a displayed context relation.  R and Q are
-- arbitrary propositions, with no source syntax or preservation premise.
module Views (model : Interface.Model) {r : Nat}
  (R : Interface.Model.Con model → hProp lzero)
  (Q : (δ : Interface.Model.Con model) → fst (R δ) → Interface.Model.Ty model δ r → hProp lzero) where
  module M = Interface.Model model

  View : M.Con → Set
  View η = Σ M.Con λ δ → Σ (fst (R δ)) λ w →
    Σ (M.Ty δ r) λ T → fst (Q δ w T) × (M.ext δ T ≡ η)

  private
    Reordered : M.Con → Set
    Reordered η = Σ (Fixed.Fibre r η) λ e →
      Σ (fst (R (fst e))) λ w → fst (Q (fst e) w (fst (snd e)))
    to : {η : M.Con} → View η → Reordered η
    to (δ , w , T , p , e) = (δ , T , e) , w , p
    from : {η : M.Con} → Reordered η → View η
    from ((δ , T , e) , w , p) = δ , w , T , p , e

  view-isProp : (η : M.Con) → isProp (View η)
  view-isProp η u v = cong from
    (isPropΣ (Fixed.fibre-isProp r η)
      (λ e → isPropΣ (snd (R (fst e))) (λ w → snd (Q (fst e) w (fst (snd e))))) (to u) (to v))

  Package : M.Con → Set
  Package γ = Σ (Σ M.Con (λ δ → fst (R δ))) (λ δ → M.Sub γ (fst δ))

  fst-view : {γ η : M.Con} → M.Sub γ η → View η → Package γ
  fst-view {γ} ν (δ , w , T , p , e) = (δ , w) ,
    M.fstS {γ} {δ} {r} {T} (subst (M.Sub γ) (sym e) ν)

  snd-view : {γ η : M.Con} → M.Sub γ η → View η → M.Tm γ
  snd-view {γ} ν (δ , w , T , p , e) =
    M.sndS {γ} {δ} {r} {T} (subst (M.Sub γ) (sym e) ν)

  abstract
    fst-canonical : {γ δ : M.Con} (w : fst (R δ)) (T : M.Ty δ r) (p : fst (Q δ w T))
      (σ : M.Sub γ δ) (t : M.Tm γ) (q : M.tyOf {γ} t ≡ (r , M.subTy {γ} {δ} T σ))
      → fst-view (M.pair {γ} {δ} {r} {T} σ t q) (δ , w , T , p , refl) ≡ ((δ , w) , σ)
    fst-canonical {γ} {δ} w T p σ t q = cong (λ ζ → (δ , w) , ζ)
      (cong (M.fstS {γ} {δ} {r} {T})
        (substRefl {B = M.Sub γ} (M.pair {γ} {δ} {r} {T} σ t q))
        ∙ M.beta-fst {γ} {δ} {r} {T} σ t q)

    snd-canonical : {γ δ : M.Con} (w : fst (R δ)) (T : M.Ty δ r) (p : fst (Q δ w T))
      (σ : M.Sub γ δ) (t : M.Tm γ) (q : M.tyOf {γ} t ≡ (r , M.subTy {γ} {δ} T σ))
      → snd-view (M.pair {γ} {δ} {r} {T} σ t q) (δ , w , T , p , refl) ≡ t
    snd-canonical {γ} {δ} w T p σ t q = cong (M.sndS {γ} {δ} {r} {T})
      (substRefl {B = M.Sub γ} (M.pair {γ} {δ} {r} {T} σ t q))
      ∙ M.beta-snd {γ} {δ} {r} {T} σ t q

    fst-pair : {γ δ : M.Con} (w : fst (R δ)) (T : M.Ty δ r) (p : fst (Q δ w T))
      (σ : M.Sub γ δ) (t : M.Tm γ) (q : M.tyOf {γ} t ≡ (r , M.subTy {γ} {δ} T σ))
      (v : View (M.ext δ T))
      → fst-view (M.pair {γ} {δ} {r} {T} σ t q) v ≡ ((δ , w) , σ)
    fst-pair {γ} {δ} w T p σ t q v =
      cong (fst-view (M.pair {γ} {δ} {r} {T} σ t q))
        (view-isProp (M.ext δ T) v (δ , w , T , p , refl))
      ∙ fst-canonical w T p σ t q

    snd-pair : {γ δ : M.Con} (w : fst (R δ)) (T : M.Ty δ r) (p : fst (Q δ w T))
      (σ : M.Sub γ δ) (t : M.Tm γ) (q : M.tyOf {γ} t ≡ (r , M.subTy {γ} {δ} T σ))
      (v : View (M.ext δ T))
      → snd-view (M.pair {γ} {δ} {r} {T} σ t q) v ≡ t
    snd-pair {γ} {δ} w T p σ t q v =
      cong (snd-view (M.pair {γ} {δ} {r} {T} σ t q))
        (view-isProp (M.ext δ T) v (δ , w , T , p , refl))
      ∙ snd-canonical w T p σ t q

module Empty (model : Interface.Model) where
  module M = Interface.Model model
  open import Cubical.Foundations.Prelude using (Path; isProp→PathP; toPathP)
  open import Cubical.Data.Sigma using (ΣPathP)

  abstract
    terminal-package : (γ δ : M.Con) (p : δ ≡ M.ε) (σ : M.Sub γ δ)
      → Path (Σ (Σ M.Con (λ η → η ≡ M.ε)) (λ η → M.Sub γ (fst η)))
          ((δ , p) , σ) ((M.ε , refl) , M.eps {γ})
    terminal-package γ δ p σ = ΣPathP
      (ΣPathP (p , isProp→PathP (λ i → M.con-isSet (p i) M.ε) p refl) ,
        toPathP (M.eps-unique {γ} (subst (M.Sub γ) p σ)))
