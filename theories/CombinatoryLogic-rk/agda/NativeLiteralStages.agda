{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralStages where

-- Exact finite replacement of all full/sort-ended stages by literal66 atoms.
-- Universe parameters and every annotated binder remain unchanged.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueBasis as B
import CatalogueStages as S
import NativeCatalogueTelescope as T
import NativeTyping as N
import BoundedReduction as R
import NativeLiteralCatalogue as L
private module H = L.Theory

record Exact (s : S.Scheme) : Set where
  constructor exact
  field
    code : H.Code
    expanded : H.expand code ≡ T.subject s

  typed : N.Typ N.empty (H.expand code) (T.declared-type s)
  typed = subst (λ t → N.Typ N.empty t (T.declared-type s))
    (sym expanded) (T.scheme-typed N.empty s)

  forward : R.Steps (H.expand code) (T.subject s)
  forward = subst (R.Steps _) expanded R.done

full-certificate : (h : B.Atom) (e : Fin (suc (S.arity h))) → Exact (S.full h e)
full-certificate (B.K a b) e =
  S.fin-cases (λ i → Exact (S.full (B.K a b) i)) e
    (exact (H.atom (L.K2 a b)) refl) (λ j0 →
    S.fin-cases (λ i → Exact (S.full (B.K a b) (fsuc i))) j0
      (exact (H.atom (L.K3 a b)) refl) (λ j1 →
      S.fin-cases (λ i → Exact (S.full (B.K a b) (fsuc (fsuc i)))) j1
        (exact (H.atom (L.K4 a b)) refl) (λ j2 →
        S.fin-cases (λ i → Exact (S.full (B.K a b) (fsuc (fsuc (fsuc i))))) j2
          (exact (H.atom (L.K5 a b)) refl) (λ j3 →
          S.fin-cases (λ i → Exact (S.full (B.K a b) (fsuc (fsuc (fsuc (fsuc i)))))) j3
            (exact (H.atom (L.K6 a b)) refl) (λ ())))))
full-certificate (B.P a b) e =
  S.fin-cases (λ i → Exact (S.full (B.P a b) i)) e
    (exact (H.atom (L.P2 a b (max (suc a) b))) refl) (λ j0 →
    S.fin-cases (λ i → Exact (S.full (B.P a b) (fsuc i))) j0
      (exact (H.atom (L.P3 a b (max (suc a) b))) refl) (λ j1 →
      S.fin-cases (λ i → Exact (S.full (B.P a b) (fsuc (fsuc i)))) j1
        (exact (H.atom (L.P8 a b (max (suc a) b))) refl) (λ ())))
full-certificate (B.S a b c) e =
  S.fin-cases (λ i → Exact (S.full (B.S a b c) i)) e
    (exact (H.atom (L.S2 a b c 0)) refl) (λ j0 →
    S.fin-cases (λ i → Exact (S.full (B.S a b c) (fsuc i))) j0
      (exact (H.atom (L.S3 a b c 0)) refl) (λ j1 →
      S.fin-cases (λ i → Exact (S.full (B.S a b c) (fsuc (fsuc i)))) j1
        (exact (H.atom (L.S4 a b c 0)) refl) (λ j2 →
        S.fin-cases (λ i → Exact (S.full (B.S a b c) (fsuc (fsuc (fsuc i))))) j2
          (exact (H.atom (L.S5 a b c 0)) refl) (λ j3 →
          S.fin-cases (λ i → Exact (S.full (B.S a b c) (fsuc (fsuc (fsuc (fsuc i)))))) j3
            (exact (H.atom (L.S6 a b c 0)) refl) (λ j4 →
            S.fin-cases (λ i → Exact (S.full (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc i))))))) j4
              (exact (H.atom (L.S7 a b c 0)) refl) (λ j5 →
              S.fin-cases (λ i → Exact (S.full (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc i)))))))) j5
                (exact (H.atom (L.S8 a b c 0)) refl) (λ ())))))))
full-certificate (B.I1 a) e =
  S.fin-cases (λ i → Exact (S.full (B.I1 a) i)) e
    (exact (H.atom (L.I2 a)) refl) (λ j0 →
    S.fin-cases (λ i → Exact (S.full (B.I1 a) (fsuc i))) j0
      (exact (H.atom (L.I3 a)) refl) (λ j1 →
      S.fin-cases (λ i → Exact (S.full (B.I1 a) (fsuc (fsuc i)))) j1
        (exact (H.atom (L.I4 a)) refl) (λ ())))
full-certificate (B.I6 a b) e =
  S.fin-cases (λ i → Exact (S.full (B.I6 a b) i)) e
    (exact (H.atom (L.P5 a (suc a))) refl) (λ j0 →
    S.fin-cases (λ i → Exact (S.full (B.I6 a b) (fsuc i))) j0
      (exact (H.atom (L.P4 a (suc a))) refl) (λ ()))
full-certificate (B.I7 a b) e =
  S.fin-cases (λ i → Exact (S.full (B.I7 a b) i)) e
    (exact (H.atom (L.I5 a 0)) refl) (λ j0 →
    S.fin-cases (λ i → Exact (S.full (B.I7 a b) (fsuc i))) j0
      (exact (H.atom (L.I6 a 0)) refl) (λ j1 →
      S.fin-cases (λ i → Exact (S.full (B.I7 a b) (fsuc (fsuc i)))) j1
        (exact (H.atom (L.I7 a 0)) refl) (λ ())))
full-certificate (B.P3 a b c) e =
  S.fin-cases (λ i → Exact (S.full (B.P3 a b c) i)) e
    (exact (H.atom (L.P5 a (suc (suc a)))) refl) (λ j0 →
    S.fin-cases (λ i → Exact (S.full (B.P3 a b c) (fsuc i))) j0
      (exact (H.atom (L.P4 a (suc (suc a)))) refl) (λ ()))

sort-certificate : (h : B.Atom) (k : Fin (suc (S.arity h)))
  (e : Fin (suc (S.index k))) (d : Nat) → Exact (S.sort-tail h k e d)
sort-certificate (B.K a b) k =
  S.fin-cases (λ i → (e : Fin (suc (S.index i))) (d : Nat) → Exact (S.sort-tail (B.K a b) i e d)) k
    (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.K a b) fzero i d)) e
        (exact (H.universe d) refl) (λ ())) (λ j0 →
    S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc i)))) (d : Nat) → Exact (S.sort-tail (B.K a b) (fsuc i) e d)) j0
      (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.K a b) (fsuc fzero) i d)) e
        (exact (H.atom (L.P5 a d)) refl) (λ j0 →
        S.fin-cases (λ i → Exact (S.sort-tail (B.K a b) (fsuc fzero) (fsuc i) d)) j0
          (exact (H.atom (L.P4 a d)) refl) (λ ()))) (λ j1 →
      S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc (fsuc i))))) (d : Nat) → Exact (S.sort-tail (B.K a b) (fsuc (fsuc i)) e d)) j1
        (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.K a b) (fsuc (fsuc fzero)) i d)) e
        (exact (H.atom (L.K12 a b d)) refl) (λ j0 →
        S.fin-cases (λ i → Exact (S.sort-tail (B.K a b) (fsuc (fsuc fzero)) (fsuc i) d)) j0
          (exact (H.atom (L.K13 a b d)) refl) (λ j1 →
          S.fin-cases (λ i → Exact (S.sort-tail (B.K a b) (fsuc (fsuc fzero)) (fsuc (fsuc i)) d)) j1
            (exact (H.atom (L.K14 a b d)) refl) (λ ())))) (λ j2 →
        S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc (fsuc (fsuc i)))))) (d : Nat) → Exact (S.sort-tail (B.K a b) (fsuc (fsuc (fsuc i))) e d)) j2
          (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.K a b) (fsuc (fsuc (fsuc fzero))) i d)) e
        (exact (H.atom (L.K15 a b d)) refl) (λ j0 →
        S.fin-cases (λ i → Exact (S.sort-tail (B.K a b) (fsuc (fsuc (fsuc fzero))) (fsuc i) d)) j0
          (exact (H.atom (L.K16 a b d)) refl) (λ j1 →
          S.fin-cases (λ i → Exact (S.sort-tail (B.K a b) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc i)) d)) j1
            (exact (H.atom (L.K17 a b d)) refl) (λ j2 →
            S.fin-cases (λ i → Exact (S.sort-tail (B.K a b) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc i))) d)) j2
              (exact (H.atom (L.K18 a b d)) refl) (λ ()))))) (λ j3 →
          S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc (fsuc (fsuc (fsuc i))))))) (d : Nat) → Exact (S.sort-tail (B.K a b) (fsuc (fsuc (fsuc (fsuc i)))) e d)) j3
            (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.K a b) (fsuc (fsuc (fsuc (fsuc fzero)))) i d)) e
        (exact (H.atom (L.K7 a b d)) refl) (λ j0 →
        S.fin-cases (λ i → Exact (S.sort-tail (B.K a b) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc i) d)) j0
          (exact (H.atom (L.K8 a b d)) refl) (λ j1 →
          S.fin-cases (λ i → Exact (S.sort-tail (B.K a b) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc i)) d)) j1
            (exact (H.atom (L.K9 a b d)) refl) (λ j2 →
            S.fin-cases (λ i → Exact (S.sort-tail (B.K a b) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc i))) d)) j2
              (exact (H.atom (L.K10 a b d)) refl) (λ j3 →
              S.fin-cases (λ i → Exact (S.sort-tail (B.K a b) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc i)))) d)) j3
                (exact (H.atom (L.K11 a b d)) refl) (λ ())))))) (λ ())))))
sort-certificate (B.P a b) k =
  S.fin-cases (λ i → (e : Fin (suc (S.index i))) (d : Nat) → Exact (S.sort-tail (B.P a b) i e d)) k
    (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.P a b) fzero i d)) e
        (exact (H.universe d) refl) (λ ())) (λ j0 →
    S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc i)))) (d : Nat) → Exact (S.sort-tail (B.P a b) (fsuc i) e d)) j0
      (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.P a b) (fsuc fzero) i d)) e
        (exact (H.atom (L.P5 a d)) refl) (λ j0 →
        S.fin-cases (λ i → Exact (S.sort-tail (B.P a b) (fsuc fzero) (fsuc i) d)) j0
          (exact (H.atom (L.P4 a d)) refl) (λ ()))) (λ j1 →
      S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc (fsuc i))))) (d : Nat) → Exact (S.sort-tail (B.P a b) (fsuc (fsuc i)) e d)) j1
        (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.P a b) (fsuc (fsuc fzero)) i d)) e
        (exact (H.atom (L.P2 a b d)) refl) (λ j0 →
        S.fin-cases (λ i → Exact (S.sort-tail (B.P a b) (fsuc (fsuc fzero)) (fsuc i) d)) j0
          (exact (H.atom (L.P3 a b d)) refl) (λ j1 →
          S.fin-cases (λ i → Exact (S.sort-tail (B.P a b) (fsuc (fsuc fzero)) (fsuc (fsuc i)) d)) j1
            (exact (H.atom (L.P8 a b d)) refl) (λ ())))) (λ ())))
sort-certificate (B.S a b c) k =
  S.fin-cases (λ i → (e : Fin (suc (S.index i))) (d : Nat) → Exact (S.sort-tail (B.S a b c) i e d)) k
    (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) fzero i d)) e
        (exact (H.universe d) refl) (λ ())) (λ j0 →
    S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc i)))) (d : Nat) → Exact (S.sort-tail (B.S a b c) (fsuc i) e d)) j0
      (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc fzero) i d)) e
        (exact (H.atom (L.P5 a d)) refl) (λ j0 →
        S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc fzero) (fsuc i) d)) j0
          (exact (H.atom (L.P4 a d)) refl) (λ ()))) (λ j1 →
      S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc (fsuc i))))) (d : Nat) → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc i)) e d)) j1
        (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc fzero)) i d)) e
        (exact (H.atom (L.P2 a b d)) refl) (λ j0 →
        S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc fzero)) (fsuc i) d)) j0
          (exact (H.atom (L.P3 a b d)) refl) (λ j1 →
          S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc fzero)) (fsuc (fsuc i)) d)) j1
            (exact (H.atom (L.P8 a b d)) refl) (λ ())))) (λ j2 →
        S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc (fsuc (fsuc i)))))) (d : Nat) → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc i))) e d)) j2
          (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc fzero))) i d)) e
        (exact (H.atom (L.S9 a b c d)) refl) (λ j0 →
        S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc fzero))) (fsuc i) d)) j0
          (exact (H.atom (L.S10 a b c d)) refl) (λ j1 →
          S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc i)) d)) j1
            (exact (H.atom (L.S11 a b c d)) refl) (λ j2 →
            S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc i))) d)) j2
              (exact (H.atom (L.S12 a b c d)) refl) (λ ()))))) (λ j3 →
          S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc (fsuc (fsuc (fsuc i))))))) (d : Nat) → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc i)))) e d)) j3
            (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) i d)) e
        (exact (H.atom (L.S13 a b c d)) refl) (λ j0 →
        S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc i) d)) j0
          (exact (H.atom (L.S14 a b c d)) refl) (λ j1 →
          S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc i)) d)) j1
            (exact (H.atom (L.S15 a b c d)) refl) (λ j2 →
            S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc i))) d)) j2
              (exact (H.atom (L.S16 a b c d)) refl) (λ j3 →
              S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc i)))) d)) j3
                (exact (H.atom (L.S17 a b c d)) refl) (λ ())))))) (λ j4 →
            S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc (fsuc (fsuc (fsuc (fsuc i)))))))) (d : Nat) → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc i))))) e d)) j4
              (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) i d)) e
        (exact (H.atom (L.S18 a b c d)) refl) (λ j0 →
        S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc i) d)) j0
          (exact (H.atom (L.S19 a b c d)) refl) (λ j1 →
          S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc i)) d)) j1
            (exact (H.atom (L.S20 a b c d)) refl) (λ j2 →
            S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc i))) d)) j2
              (exact (H.atom (L.S21 a b c d)) refl) (λ j3 →
              S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc i)))) d)) j3
                (exact (H.atom (L.S22 a b c d)) refl) (λ j4 →
                S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc i))))) d)) j4
                  (exact (H.atom (L.S23 a b c d)) refl) (λ ()))))))) (λ j5 →
              S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc i))))))))) (d : Nat) → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc i)))))) e d)) j5
                (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) i d)) e
        (exact (H.atom (L.S24 a b c d)) refl) (λ j0 →
        S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc i) d)) j0
          (exact (H.atom (L.S25 a b c d)) refl) (λ j1 →
          S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc i)) d)) j1
            (exact (H.atom (L.S26 a b c d)) refl) (λ j2 →
            S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc i))) d)) j2
              (exact (H.atom (L.S27 a b c d)) refl) (λ j3 →
              S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc i)))) d)) j3
                (exact (H.atom (L.S28 a b c d)) refl) (λ j4 →
                S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc i))))) d)) j4
                  (exact (H.atom (L.S29 a b c d)) refl) (λ j5 →
                  S.fin-cases (λ i → Exact (S.sort-tail (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc i)))))) d)) j5
                    (exact (H.atom (L.S30 a b c d)) refl) (λ ())))))))) (λ ())))))))
sort-certificate (B.I1 a) k =
  S.fin-cases (λ i → (e : Fin (suc (S.index i))) (d : Nat) → Exact (S.sort-tail (B.I1 a) i e d)) k
    (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.I1 a) fzero i d)) e
        (exact (H.universe d) refl) (λ ())) (λ j0 →
    S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc i)))) (d : Nat) → Exact (S.sort-tail (B.I1 a) (fsuc i) e d)) j0
      (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.I1 a) (fsuc fzero) i d)) e
        (exact (H.atom (L.P5 a d)) refl) (λ j0 →
        S.fin-cases (λ i → Exact (S.sort-tail (B.I1 a) (fsuc fzero) (fsuc i) d)) j0
          (exact (H.atom (L.P4 a d)) refl) (λ ()))) (λ j1 →
      S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc (fsuc i))))) (d : Nat) → Exact (S.sort-tail (B.I1 a) (fsuc (fsuc i)) e d)) j1
        (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.I1 a) (fsuc (fsuc fzero)) i d)) e
        (exact (H.atom (L.I5 a d)) refl) (λ j0 →
        S.fin-cases (λ i → Exact (S.sort-tail (B.I1 a) (fsuc (fsuc fzero)) (fsuc i) d)) j0
          (exact (H.atom (L.I6 a d)) refl) (λ j1 →
          S.fin-cases (λ i → Exact (S.sort-tail (B.I1 a) (fsuc (fsuc fzero)) (fsuc (fsuc i)) d)) j1
            (exact (H.atom (L.I7 a d)) refl) (λ ())))) (λ ())))
sort-certificate (B.I6 a b) k =
  S.fin-cases (λ i → (e : Fin (suc (S.index i))) (d : Nat) → Exact (S.sort-tail (B.I6 a b) i e d)) k
    (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.I6 a b) fzero i d)) e
        (exact (H.universe d) refl) (λ ())) (λ j0 →
    S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc i)))) (d : Nat) → Exact (S.sort-tail (B.I6 a b) (fsuc i) e d)) j0
      (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.I6 a b) (fsuc fzero) i d)) e
        (exact (H.atom (L.P5 a d)) refl) (λ j0 →
        S.fin-cases (λ i → Exact (S.sort-tail (B.I6 a b) (fsuc fzero) (fsuc i) d)) j0
          (exact (H.atom (L.P4 a d)) refl) (λ ()))) (λ ()))
sort-certificate (B.I7 a b) k =
  S.fin-cases (λ i → (e : Fin (suc (S.index i))) (d : Nat) → Exact (S.sort-tail (B.I7 a b) i e d)) k
    (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.I7 a b) fzero i d)) e
        (exact (H.universe d) refl) (λ ())) (λ j0 →
    S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc i)))) (d : Nat) → Exact (S.sort-tail (B.I7 a b) (fsuc i) e d)) j0
      (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.I7 a b) (fsuc fzero) i d)) e
        (exact (H.atom (L.P5 a d)) refl) (λ j0 →
        S.fin-cases (λ i → Exact (S.sort-tail (B.I7 a b) (fsuc fzero) (fsuc i) d)) j0
          (exact (H.atom (L.P4 a d)) refl) (λ ()))) (λ j1 →
      S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc (fsuc i))))) (d : Nat) → Exact (S.sort-tail (B.I7 a b) (fsuc (fsuc i)) e d)) j1
        (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.I7 a b) (fsuc (fsuc fzero)) i d)) e
        (exact (H.atom (L.I5 a d)) refl) (λ j0 →
        S.fin-cases (λ i → Exact (S.sort-tail (B.I7 a b) (fsuc (fsuc fzero)) (fsuc i) d)) j0
          (exact (H.atom (L.I6 a d)) refl) (λ j1 →
          S.fin-cases (λ i → Exact (S.sort-tail (B.I7 a b) (fsuc (fsuc fzero)) (fsuc (fsuc i)) d)) j1
            (exact (H.atom (L.I7 a d)) refl) (λ ())))) (λ ())))
sort-certificate (B.P3 a b c) k =
  S.fin-cases (λ i → (e : Fin (suc (S.index i))) (d : Nat) → Exact (S.sort-tail (B.P3 a b c) i e d)) k
    (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.P3 a b c) fzero i d)) e
        (exact (H.universe d) refl) (λ ())) (λ j0 →
    S.fin-cases (λ i → (e : Fin (suc (S.index (fsuc i)))) (d : Nat) → Exact (S.sort-tail (B.P3 a b c) (fsuc i) e d)) j0
      (λ e d →
      S.fin-cases (λ i → Exact (S.sort-tail (B.P3 a b c) (fsuc fzero) i d)) e
        (exact (H.atom (L.P5 a d)) refl) (λ j0 →
        S.fin-cases (λ i → Exact (S.sort-tail (B.P3 a b c) (fsuc fzero) (fsuc i) d)) j0
          (exact (H.atom (L.P4 a d)) refl) (λ ()))) (λ ()))

-- Public code, equality, typing and forward law are projections of one table.
full : (h : B.Atom) → Fin (suc (S.arity h)) → H.Code
full h e = Exact.code (full-certificate h e)
full-exact : (h : B.Atom) (e : Fin (suc (S.arity h)))
  → H.expand (full h e) ≡ T.subject (S.full h e)
full-exact h e = Exact.expanded (full-certificate h e)
full-typed : (h : B.Atom) (e : Fin (suc (S.arity h)))
  → N.Typ N.empty (H.expand (full h e)) (T.declared-type (S.full h e))
full-typed h e = Exact.typed (full-certificate h e)
full-forward : (h : B.Atom) (e : Fin (suc (S.arity h)))
  → R.Steps (H.expand (full h e)) (T.subject (S.full h e))
full-forward h e = Exact.forward (full-certificate h e)

sort-tail : (h : B.Atom) (k : Fin (suc (S.arity h)))
  → Fin (suc (S.index k)) → Nat → H.Code
sort-tail h k e d = Exact.code (sort-certificate h k e d)
sort-exact : (h : B.Atom) (k : Fin (suc (S.arity h)))
  (e : Fin (suc (S.index k))) (d : Nat)
  → H.expand (sort-tail h k e d) ≡ T.subject (S.sort-tail h k e d)
sort-exact h k e d = Exact.expanded (sort-certificate h k e d)
sort-typed : (h : B.Atom) (k : Fin (suc (S.arity h)))
  (e : Fin (suc (S.index k))) (d : Nat)
  → N.Typ N.empty (H.expand (sort-tail h k e d)) (T.declared-type (S.sort-tail h k e d))
sort-typed h k e d = Exact.typed (sort-certificate h k e d)
sort-forward : (h : B.Atom) (k : Fin (suc (S.arity h)))
  (e : Fin (suc (S.index k))) (d : Nat)
  → R.Steps (H.expand (sort-tail h k e d)) (T.subject (S.sort-tail h k e d))
sort-forward h k e d = Exact.forward (sort-certificate h k e d)
