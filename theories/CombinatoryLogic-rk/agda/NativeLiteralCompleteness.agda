{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralCompleteness where

-- Closed original PTS typing implies literal finite-catalogue Hilbert
-- derivability. Both subject and classifier are compiled by the actual
-- forward compiler; every required finite atom replacement is constructed.
-- Native typing is not a constructor of either Hilbert deduction system.
open import PTSPrelude
import Cubical.HITs.PropositionalTruncation as PT
import NativeTyping as N
import NativeLiteralCatalogue as Literal
import NativeCompactCatalogue as Compact
import NativeCompactEquivalence as Economy
import NativeLiteralAtomicReplacement as Atomic
import NativeLiteralDomains as Domains
import CombinatoryOriginalForwardTyping as Forward

literal-derivation : ∀ {t A} → Forward.Judgment t A → Literal.Theory.Derivation t A
literal-derivation = Atomic.WithDomains.Compiler.derivation Domains.domain

literal-complete : ∀ {t A} → N.Typ N.empty t A → Literal.Theory.Derives t A
literal-complete = Atomic.WithDomains.Compiler.complete Domains.domain

compact-complete : ∀ {t A} → N.Typ N.empty t A → Compact.Theory.Derives t A
compact-complete h = Economy.complete (literal-complete h)

literal-sound : ∀ {t A} → Literal.Theory.Derivation t A → N.Typ N.empty t A
literal-sound = Literal.Theory.sound

compact-sound : ∀ {t A} → Compact.Theory.Derivation t A → N.Typ N.empty t A
compact-sound = Compact.Theory.sound

-- At the propositional existence level, soundness and completeness have
-- identical original closed subject/classifier endpoints.
literal-existence : ∀ {t A} → PT.∥ N.Typ N.empty t A ∥₁ → Literal.Theory.Derives t A
literal-existence = PT.rec PT.squash₁ literal-complete

compact-existence : ∀ {t A} → PT.∥ N.Typ N.empty t A ∥₁ → Compact.Theory.Derives t A
compact-existence = PT.rec PT.squash₁ compact-complete

literal-original : ∀ {t A} → Literal.Theory.Derives t A → PT.∥ N.Typ N.empty t A ∥₁
literal-original = PT.map literal-sound

compact-original : ∀ {t A} → Compact.Theory.Derives t A → PT.∥ N.Typ N.empty t A ∥₁
compact-original = PT.map compact-sound
