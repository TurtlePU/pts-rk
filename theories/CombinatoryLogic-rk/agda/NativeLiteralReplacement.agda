{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralReplacement where

-- A replacement carries actual original typing of its applicative program,
-- together with forward reduction to the fixed, annotated catalogue scheme.
open import PTSPrelude
import CatalogueStages as S
import NativeCatalogueTelescope as T
import NativeTyping as N
import BoundedReduction as R
import NativeLiteralCatalogue as L
import NativeLiteralStages as Exact
import NativeLiteralPrograms as P
private module H = L.Theory

record Program (s : S.Scheme) : Set where
  constructor program
  field
    code : H.Code
    typed : N.Typ N.empty (H.expand code) (T.declared-type s)
    forward : R.Steps (H.expand code) (T.subject s)

from-exact : ∀ {s} → Exact.Exact s → Program s
from-exact p = program (Exact.Exact.code p) (Exact.Exact.typed p) (Exact.Exact.forward p)

-- Native subject reduction is used only to compare classifiers. The typing
-- of the unreduced program is supplied independently, before this conversion.
from-open : (s : S.Scheme) (p : P.Code zero) → P.Typed N.empty p
  → R.Steps (P.expand p) (T.subject s) → Program s
from-open s p typed forward = program (P.closed p)
  (subst (λ t → N.Typ N.empty t (T.declared-type s)) (sym (P.closed-agrees p))
    (P.retype-forward {t = p} N.wf-empty typed (T.scheme-typed N.empty s) forward))
  (subst (λ t → R.Steps t (T.subject s)) (sym (P.closed-agrees p)) forward)
