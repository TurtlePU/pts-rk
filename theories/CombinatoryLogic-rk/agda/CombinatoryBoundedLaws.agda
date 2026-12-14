{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryBoundedLaws where

-- Formed equation endpoints are constructed by the actual algebra, then
-- joined by the independently checked interpreted-data equations.
open import PTSPrelude
import CombinatoryExpansionTyping as E
import CombinatoryRawExpansionData as Raw
import CombinatoryRawAnnotatedData as A
import CombinatoryRawDelayedData as L
import CombinatoryBoundedContexts as B
import CombinatoryBoundedAlgebra as M
import CombinatoryBoundedDataLaws as Data
open M using (Form; Has; Sub; TypeEq; TermEq; SubEq; id; weak; compose; singleton)

form-refl : ∀ {c r A} → Form c r A → TypeEq c r A r A
form-refl p = p , p , λ Γ ν v → E.reflexivity
form-sym : ∀ {c a A b C} → TypeEq c a A b C → TypeEq c b C a A
form-sym p = fst (snd p) , fst p , λ Γ ν v → E.symmetry (snd (snd p) Γ ν v)
form-trans : ∀ {c a A b C d F} → TypeEq c a A b C → TypeEq c b C d F → TypeEq c a A d F
form-trans p q = fst p , fst (snd q) , λ Γ ν v → E.transitivity (snd (snd p) Γ ν v) (snd (snd q) Γ ν v)
term-refl : ∀ {c t r A} → Has c t r A → TermEq c t r A t r A
term-refl p = p , p , λ Γ ν v → E.reflexivity
term-sym : ∀ {c t a A u b C} → TermEq c t a A u b C → TermEq c u b C t a A
term-sym p = fst (snd p) , fst p , λ Γ ν v → E.symmetry (snd (snd p) Γ ν v)
term-trans : ∀ {c t a A u b C v d F} → TermEq c t a A u b C → TermEq c u b C v d F → TermEq c t a A v d F
term-trans p q = fst p , fst (snd q) , λ Γ ν v → E.transitivity (snd (snd p) Γ ν v) (snd (snd q) Γ ν v)
sub-refl : ∀ {c d σ} → Sub c d σ → SubEq c d σ σ
sub-refl p = p , p , λ Γ ν v i → E.reflexivity
sub-sym : ∀ {c d σ τ} → SubEq c d σ τ → SubEq c d τ σ
sub-sym p = fst (snd p) , fst p , λ Γ ν v i → E.symmetry (snd (snd p) Γ ν v i)
sub-trans : ∀ {c d σ τ υ} → SubEq c d σ τ → SubEq c d τ υ → SubEq c d σ υ
sub-trans p q = fst p , fst (snd q) , λ Γ ν v i → E.transitivity (snd (snd p) Γ ν v i) (snd (snd q) Γ ν v i)

identity-left : ∀ {c d σ} → Sub c d σ → SubEq c d (compose σ (id d)) σ
identity-left {c} {d} {σ} h =
  M.composition {c = c} {d = d} {e = d} {σ = σ} {τ = id d} h (M.identity d (fst (snd h))) , h ,
  Data.sub-equal {c = c} {σ = compose σ (id d)} {τ = σ} (Data.identity-left c d σ (snd (snd h)))
identity-right : ∀ {c d σ} → Sub c d σ → SubEq c d (compose (id c) σ) σ
identity-right {c} {d} {σ} h =
  M.composition {c = c} {d = c} {e = d} {σ = id c} {τ = σ} (M.identity c (fst h)) h , h ,
  Data.sub-equal {c = c} {σ = compose (id c) σ} {τ = σ} (Data.identity-right c σ)
associativity : ∀ {c d e f σ τ υ} → Sub c d σ → Sub d e τ → Sub e f υ
  → SubEq c f (compose (compose σ τ) υ) (compose σ (compose τ υ))
associativity {c} {d} {e} {f} {σ} {τ} {υ} h k l =
  M.composition {c = c} {d = e} {e = f} {σ = compose σ τ} {τ = υ}
    (M.composition {c = c} {d = d} {e = e} {σ = σ} {τ = τ} h k) l ,
  M.composition {c = c} {d = d} {e = f} {σ = σ} {τ = compose τ υ} h
    (M.composition {c = d} {d = e} {e = f} {σ = τ} {τ = υ} k l) ,
  Data.sub-equal {c = c} {σ = compose (compose σ τ) υ} {τ = compose σ (compose τ υ)} (Data.associativity c σ τ υ)
empty-unique : ∀ {c σ} → Sub c B.empty σ → SubEq c B.empty σ A.nil
empty-unique {c} {σ} h = h , M.empty c (fst h) , Data.sub-equal {c = c} {σ = σ} {τ = A.nil} (Data.empty-unique c σ (snd (snd h)))

type-identity : ∀ {c r A} → Form c r A → TypeEq c r (Raw.replace (L.at (id c)) A) r A
type-identity {c} {r} {A} p = M.type-action {c = c} {d = c} {r = r} {A = A} {σ = id c} p (M.identity c (fst p)) , p ,
  Data.term-equal {c = c} {t = Raw.replace (L.at (id c)) A} {u = A} (Data.action-identity c A)
type-composition : ∀ {c d e r A σ τ} → Form e r A → Sub c d σ → Sub d e τ
  → TypeEq c r (Raw.replace (L.at σ) (Raw.replace (L.at τ) A)) r (Raw.replace (L.at (compose σ τ)) A)
type-composition {c} {d} {e} {r} {A} {σ} {τ} p h k =
  M.type-action {c = c} {d = d} {r = r} {A = Raw.replace (L.at τ) A} {σ = σ}
    (M.type-action {c = d} {d = e} {r = r} {A = A} {σ = τ} p k) h ,
  M.type-action {c = c} {d = e} {r = r} {A = A} {σ = compose σ τ} p (M.composition {c = c} {d = d} {e = e} {σ = σ} {τ = τ} h k) ,
  Data.term-equal {c = c} {t = Raw.replace (L.at σ) (Raw.replace (L.at τ) A)} {u = Raw.replace (L.at (compose σ τ)) A} (Data.action-compose c σ τ A)
term-identity : ∀ {c t r A} → Has c t r A
  → TermEq c (Raw.replace (L.at (id c)) t) r (Raw.replace (L.at (id c)) A) t r A
term-identity {c} {t} {r} {A} p = M.term-action {c = c} {d = c} {r = r} {t = t} {A = A} {σ = id c} p (M.identity c (fst (fst p))) , p ,
  Data.term-equal {c = c} {t = Raw.replace (L.at (id c)) t} {u = t} (Data.action-identity c t)
term-composition : ∀ {c d e t r A σ τ} → Has e t r A → Sub c d σ → Sub d e τ
  → TermEq c (Raw.replace (L.at σ) (Raw.replace (L.at τ) t)) r (Raw.replace (L.at σ) (Raw.replace (L.at τ) A))
      (Raw.replace (L.at (compose σ τ)) t) r (Raw.replace (L.at (compose σ τ)) A)
term-composition {c} {d} {e} {t} {r} {A} {σ} {τ} p h k =
  M.term-action {c = c} {d = d} {r = r} {t = Raw.replace (L.at τ) t} {A = Raw.replace (L.at τ) A} {σ = σ}
    (M.term-action {c = d} {d = e} {r = r} {t = t} {A = A} {σ = τ} p k) h ,
  M.term-action {c = c} {d = e} {r = r} {t = t} {A = A} {σ = compose σ τ} p (M.composition {c = c} {d = d} {e = e} {σ = σ} {τ = τ} h k) ,
  Data.term-equal {c = c} {t = Raw.replace (L.at σ) (Raw.replace (L.at τ) t)} {u = Raw.replace (L.at (compose σ τ)) t} (Data.action-compose c σ τ t)

lift-sub : ∀ {c d a A σ} → Form d a A → Sub c d σ
  → Sub (B.extend c a (Raw.replace (L.at σ) A)) (B.extend d a A) (Data.lift-images c σ)
lift-sub {c} {d} {a} {A} {σ} p h =
  let p′ = M.type-action {c = c} {d = d} {r = a} {A = A} {σ = σ} p h
      wk = M.weakening {c = c} {r = a} {A = Raw.replace (L.at σ) A} p′
      comp = M.composition {c = B.extend c a (Raw.replace (L.at σ) A)} {d = c} {e = d} {σ = weak c} {τ = σ} wk h
      q = M.newest {c = c} {r = a} {A = Raw.replace (L.at σ) A} p′
      e = type-composition {c = B.extend c a (Raw.replace (L.at σ) A)} {d = c} {e = d} {r = a} {A = A} {σ = weak c} {τ = σ} p wk h
  in M.pair {c = B.extend c a (Raw.replace (L.at σ) A)} {d = d} {r = a} {A = A} {σ = compose (weak c) σ} {t = Raw.free zero} comp p
    (M.convert {c = B.extend c a (Raw.replace (L.at σ) A)} {t = Raw.free zero} {a = a} {A = Raw.replace (L.at (weak c)) (Raw.replace (L.at σ) A)} {b = a} {C = Raw.replace (L.at (compose (weak c) σ)) A} q e)

product-action : ∀ {c d a b A C σ} → Form d a A → Form (B.extend d a A) b C → Sub c d σ
  → TypeEq c (max (suc a) b) (Raw.replace (L.at σ) (Raw.product A C)) (max (suc a) b)
      (Raw.product (Raw.replace (L.at σ) A) (Raw.replace (L.at (Data.lift-images c σ)) C))
product-action {c} {d} {a} {b} {A} {C} {σ} p q h =
  M.type-action {c = c} {d = d} {r = max (suc a) b} {A = Raw.product A C} {σ = σ}
    (M.product {c = d} {a = a} {b = b} {A = A} {C = C} p q) h ,
  M.product {c = c} {a = a} {b = b} {A = Raw.replace (L.at σ) A} {C = Raw.replace (L.at (Data.lift-images c σ)) C}
    (M.type-action {c = c} {d = d} {r = a} {A = A} {σ = σ} p h)
    (M.type-action {c = B.extend c a (Raw.replace (L.at σ) A)} {d = B.extend d a A} {r = b} {A = C} {σ = Data.lift-images c σ} q (lift-sub {c = c} {d = d} {a = a} {A = A} {σ = σ} p h)) ,
  Data.term-equal {c = c} {t = Raw.replace (L.at σ) (Raw.product A C)}
    {u = Raw.product (Raw.replace (L.at σ) A) (Raw.replace (L.at (Data.lift-images c σ)) C)} (Data.product-action c a A C σ)

universe-action : ∀ {c d σ} → Sub c d σ → (i : Nat)
  → TypeEq c zero (Raw.replace (L.at σ) (Raw.universe i)) zero (Raw.universe i)
universe-action {c} h i = form-refl {c = c} {r = zero} {A = Raw.universe i} (M.universe c (fst h) i)
universe-term-action : ∀ {c d σ} → Sub c d σ → (i : Nat)
  → TermEq c (Raw.replace (L.at σ) (Raw.universe i)) zero (Raw.replace (L.at σ) (Raw.universe zero)) (Raw.universe i) zero (Raw.universe zero)
universe-term-action {c} h i = term-refl {c = c} {t = Raw.universe i} {r = zero} {A = Raw.universe zero} (M.term-universe c (fst h) i)
decode-universe : (c : B.Context) → B.Good c → (i : Nat) → TypeEq c zero (Raw.universe i) zero (Raw.universe i)
decode-universe c g i = form-refl {c = c} {r = zero} {A = Raw.universe i} (M.universe c g i)
decode-action : ∀ {c d r t σ} → Has d t zero (Raw.universe r) → Sub c d σ
  → TypeEq c r (Raw.replace (L.at σ) t) r (Raw.replace (L.at σ) t)
decode-action {c} {d} {r} {t} {σ} p h = form-refl {c = c} {r = r} {A = Raw.replace (L.at σ) t}
  (M.type-action {c = c} {d = d} {r = r} {A = t} {σ = σ} (M.decode {c = d} {r = r} {t = t} p) h)

application-action : ∀ {c d a b A C f x σ} → Form d a A → Form (B.extend d a A) b C
  → Has d f (max (suc a) b) (Raw.product A C) → Has d x a A → Sub c d σ
  → TermEq c (Raw.replace (L.at σ) (Raw.application f x)) b (Raw.replace (L.at σ) (Raw.replace (L.at (singleton d x)) C))
      (Raw.application (Raw.replace (L.at σ) f) (Raw.replace (L.at σ) x)) b
      (Raw.replace (L.at (singleton c (Raw.replace (L.at σ) x))) (Raw.replace (L.at (Data.lift-images c σ)) C))
application-action {c} {d} {a} {b} {A} {C} {f} {x} {σ} p q hf hx h =
  let p′ = M.type-action {c = c} {d = d} {r = a} {A = A} {σ = σ} p h
      q′ = M.type-action {c = B.extend c a (Raw.replace (L.at σ) A)} {d = B.extend d a A} {r = b} {A = C} {σ = Data.lift-images c σ}
        q (lift-sub {c = c} {d = d} {a = a} {A = A} {σ = σ} p h)
      hf′ = M.convert {c = c} {t = Raw.replace (L.at σ) f} {a = max (suc a) b} {A = Raw.replace (L.at σ) (Raw.product A C)} {b = max (suc a) b}
        {C = Raw.product (Raw.replace (L.at σ) A) (Raw.replace (L.at (Data.lift-images c σ)) C)}
        (M.term-action {c = c} {d = d} {r = max (suc a) b} {t = f} {A = Raw.product A C} {σ = σ} hf h)
        (product-action {c = c} {d = d} {a = a} {b = b} {A = A} {C = C} {σ = σ} p q h)
      hx′ = M.term-action {c = c} {d = d} {r = a} {t = x} {A = A} {σ = σ} hx h
  in M.term-action {c = c} {d = d} {r = b} {t = Raw.application f x} {A = Raw.replace (L.at (singleton d x)) C} {σ = σ}
       (M.application {c = d} {a = a} {b = b} {A = A} {C = C} {f = f} {x = x} p q hf hx) h ,
     M.application {c = c} {a = a} {b = b} {A = Raw.replace (L.at σ) A} {C = Raw.replace (L.at (Data.lift-images c σ)) C}
       {f = Raw.replace (L.at σ) f} {x = Raw.replace (L.at σ) x} p′ q′ hf′ hx′ ,
     λ Γ ν v → E.reflexivity

weakening-pair : ∀ {c d a A σ t} → Sub c d σ → Form d a A → Has c t a (Raw.replace (L.at σ) A)
  → SubEq c d (compose (A.cons t σ) (weak d)) σ
weakening-pair {c} {d} {a} {A} {σ} {t} h p q =
  let paired = M.pair {c = c} {d = d} {r = a} {A = A} {σ = σ} {t = t} h p q
  in M.composition {c = c} {d = B.extend d a A} {e = d} {σ = A.cons t σ} {τ = weak d} paired (M.weakening {c = d} {r = a} {A = A} p) , h ,
    Data.sub-equal {c = c} {σ = compose (A.cons t σ) (weak d)} {τ = σ} (Data.weakening-pair c d a A t σ (snd (snd paired)))
newest-pair : ∀ {c d a A σ t} → Sub c d σ → Form d a A → Has c t a (Raw.replace (L.at σ) A)
  → TermEq c (Raw.replace (L.at (A.cons t σ)) (Raw.free zero)) a (Raw.replace (L.at (A.cons t σ)) (Raw.replace (L.at (weak d)) A)) t a (Raw.replace (L.at σ) A)
newest-pair {c} {d} {a} {A} {σ} {t} h p q =
  M.term-action {c = c} {d = B.extend d a A} {r = a} {t = Raw.free zero} {A = Raw.replace (L.at (weak d)) A} {σ = A.cons t σ}
    (M.newest {c = d} {r = a} {A = A} p) (M.pair {c = c} {d = d} {r = a} {A = A} {σ = σ} {t = t} h p q) , q , λ Γ ν v → E.reflexivity
pair-eta : ∀ {c d a A σ} → Form d a A → Sub c (B.extend d a A) σ
  → SubEq c (B.extend d a A) (A.cons (Raw.replace (L.at σ) (Raw.free zero)) (compose σ (weak d))) σ
pair-eta {c} {d} {a} {A} {σ} p h =
  let wk = M.weakening {c = d} {r = a} {A = A} p
      comp = M.composition {c = c} {d = B.extend d a A} {e = d} {σ = σ} {τ = weak d} h wk
      q = M.term-action {c = c} {d = B.extend d a A} {r = a} {t = Raw.free zero} {A = Raw.replace (L.at (weak d)) A} {σ = σ} (M.newest {c = d} {r = a} {A = A} p) h
      q′ = M.convert {c = c} {t = Raw.replace (L.at σ) (Raw.free zero)} {a = a} {A = Raw.replace (L.at σ) (Raw.replace (L.at (weak d)) A)} {b = a} {C = Raw.replace (L.at (compose σ (weak d))) A} q
        (type-composition {c = c} {d = B.extend d a A} {e = d} {r = a} {A = A} {σ = σ} {τ = weak d} p h wk)
  in M.pair {c = c} {d = d} {r = a} {A = A} {σ = compose σ (weak d)} {t = Raw.replace (L.at σ) (Raw.free zero)} comp p q′ , h ,
    Data.sub-equal {c = c} {σ = A.cons (Raw.replace (L.at σ) (Raw.free zero)) (compose σ (weak d))} {τ = σ} (Data.pair-eta c d a A σ (snd (snd h)))
pair-composition : ∀ {c d e a A σ τ t} → Sub c d σ → Sub d e τ → Form e a A → Has d t a (Raw.replace (L.at τ) A)
  → SubEq c (B.extend e a A) (compose σ (A.cons t τ)) (A.cons (Raw.replace (L.at σ) t) (compose σ τ))
pair-composition {c} {d} {e} {a} {A} {σ} {τ} {t} h k p q =
  let comp = M.composition {c = c} {d = d} {e = e} {σ = σ} {τ = τ} h k
      q′ = M.convert {c = c} {t = Raw.replace (L.at σ) t} {a = a} {A = Raw.replace (L.at σ) (Raw.replace (L.at τ) A)} {b = a} {C = Raw.replace (L.at (compose σ τ)) A}
        (M.term-action {c = c} {d = d} {r = a} {t = t} {A = Raw.replace (L.at τ) A} {σ = σ} q h)
        (type-composition {c = c} {d = d} {e = e} {r = a} {A = A} {σ = σ} {τ = τ} p h k)
  in M.composition {c = c} {d = d} {e = B.extend e a A} {σ = σ} {τ = A.cons t τ} h
       (M.pair {c = d} {d = e} {r = a} {A = A} {σ = τ} {t = t} k p q) ,
     M.pair {c = c} {d = e} {r = a} {A = A} {σ = compose σ τ} {t = Raw.replace (L.at σ) t} comp p q′ ,
     Data.sub-equal {c = c} {σ = compose σ (A.cons t τ)} {τ = A.cons (Raw.replace (L.at σ) t) (compose σ τ)} (Data.pair-compose c σ τ t)
